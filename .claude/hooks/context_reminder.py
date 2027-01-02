"""PostToolUse / Stop hook: send chosen sessions a reminder once their context is large.

Fires once per compaction cycle for each session in `TARGET_SESSIONS`. The token count is the
usage of the latest main-chain assistant message in the session transcript.
Any error exits 0, so the session is never blocked.
"""

import datetime
import fcntl
import json
import os
import sys

TARGET_SESSIONS = {
    "0ecd9197-5f5f-41a8-a6e3-14e08aaaaf26",
    "abc4cf4c-efe3-4439-ac8a-dea04d7e247e",
    "26b2fde1-21b4-4ab7-a003-3e04807d6690",
}
FIRE_AT = 320_000
REARM_BELOW = 200_000
CHUNK = 1 << 20

PROMPT_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "context_reminder_prompt.md")
STATE_DIR = os.environ.get("CONTEXT_REMINDER_STATE_DIR") or os.path.expanduser("~/.claude/context-reminder")


def lines_from_end(path):
    """Yield the lines of `path`, last first, reading one chunk at a time."""
    with open(path, "rb") as f:
        pos = f.seek(0, os.SEEK_END)
        parts = []  # pieces of the line still being assembled, last piece first
        while pos > 0:
            step = min(CHUNK, pos)
            pos -= step
            f.seek(pos)
            pieces = f.read(step).split(b"\n")
            if len(pieces) == 1:
                parts.append(pieces[0])
                continue
            parts.append(pieces[-1])
            yield b"".join(reversed(parts))
            yield from reversed(pieces[1:-1])
            parts = [pieces[0]]
        yield b"".join(reversed(parts))


def context_tokens(path):
    """Current context size, 0 just after a compaction, None if unknown."""
    for line in lines_from_end(path):
        if b"compact_boundary" not in line and b'"usage"' not in line:
            continue
        try:
            entry = json.loads(line)
        except ValueError:  # e.g. a line that is still being written
            continue
        if entry.get("isSidechain"):
            continue
        if entry.get("type") == "system" and entry.get("subtype") == "compact_boundary":
            return 0
        if entry.get("type") != "assistant":
            continue
        message = entry.get("message") or {}
        usage = message.get("usage")
        if not usage or message.get("model") == "<synthetic>":
            continue
        keys = ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")
        return sum(usage.get(k) or 0 for k in keys)
    return None


def main():
    hook = json.load(sys.stdin)
    session = hook.get("session_id")
    if session not in TARGET_SESSIONS or hook.get("agent_id"):
        return
    event = hook.get("hook_event_name")
    if event not in ("PostToolUse", "Stop"):
        return

    os.makedirs(STATE_DIR, exist_ok=True)
    base = os.path.join(STATE_DIR, session)
    with open(base + ".lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)  # tool calls run in parallel
        tokens = context_tokens(hook["transcript_path"])
        if tokens is None:
            return
        try:
            with open(base + ".json") as f:
                armed = json.load(f)["armed"]
        except (OSError, ValueError, KeyError):
            armed = True

        fire = armed and tokens >= FIRE_AT
        if fire:
            with open(PROMPT_FILE, encoding="utf-8") as f:
                prompt = f.read()
            armed = False
        elif tokens < REARM_BELOW:
            armed = True

        with open(base + ".json", "w") as f:
            json.dump({"armed": armed}, f)
        if not fire:
            return
        with open(base + ".log", "a") as f:
            now = datetime.datetime.now().astimezone().isoformat(timespec="seconds")
            f.write("{} {} {}\n".format(now, event, tokens))

    if event == "PostToolUse":
        output = {"hookSpecificOutput": {"hookEventName": event, "additionalContext": prompt}}
    else:
        output = {"decision": "block", "reason": prompt}
    print(json.dumps(output))


if __name__ == "__main__":
    try:
        main()
    except Exception:
        pass
    sys.exit(0)
