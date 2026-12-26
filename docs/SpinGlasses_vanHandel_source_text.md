\author{
Ramon van Handel
}

\title{
Probability in High Dimension
}

APC 550 Lecture Notes
Princeton University

This version: December 21, 2016

\section*{Preface}

These notes were written for the course APC 550: Probability in High Dimension that I taught at Princeton in the Spring 2014 and Fall 2016 semesters. The aim was to introduce in as cohesive a manner as I could manage a set of ideas at the intersection of probability, analysis, and geometry that arise across a broad range of contemporary problems in different areas.

The notes are necessarily incomplete: the ambitious syllabus for the course is laughably beyond the scope of Princeton's 12-week semester. As a result, there are regrettable omissions, as well as many fascinating topics that I would have liked to but could not cover in the available time. Particularly glaring omissions at present are Bernstein's inequality and Bernstein-type concentration inequalities; empirical process methods such as chaining with brackets and Talagrand's concentration inequalities for empirical processes; Boolean Fourier analysis and Hermite polynomials; and a serious discussion of isoperimetry. Moreover, some parts of these notes, such as the development of the majorizing measure theory, should be rewritten in light of recent developments. Hopefully the opportunity will arise in the future to fill in some of these gaps, in which case I will post an updated version of these notes on my website. For now, as always, these notes are made available as-is. ${ }^{1}$

Please note that these are lecture notes, not a monograph. Many important ideas that I did not have the time to cover are included as problems at the end of each section. Doing the problems is the best way to learn the material. To avoid distraction I have on occasion ignored some minor technical issues (such as measurability issues of empirical processes or domain issues of Markov generators), but I have tried to give the reader a fair warning when this is the case. The notes at the end of each chapter do not claim to give a comprehensive historical account, but rather to indicate the immediate origin of the material that I used and to serve as a starting point for further reading.

\footnotetext{
${ }^{1}$ I highly recommend the book in progress (as of 2016) by Roman Vershynin [147] for a wonderful introduction to high-dimensional probability and its applications from a very different perspective than the one taken in these notes.
}

Many thanks are due to the students and postdocs who participated in the course. These lecture notes are loosely based on notes scribed by the students during the lectures. While they have been entirely rewritten, the scribe notes served as a crucial motivation to keep writing. I am particularly grateful to Maria Avdeeva, Mark Cerenzia, Xinyi Chen, Matthew de Courcy-Ireland, Jacob Funk, Pierre Yves Gaudreau Lamarre, Danny Gitelman, Max Goer, Jiequn Han, Daniel Jiang, Mitchell Johnston, Haruko Kato, George Kerchev, Dan Lacker, Che-Yu Liu, Yuan Liu, Huanran Lu, Junwei Lu, Tengyu Ma, Matey Neykov, Efe Onaran, Zhaonan Qu, Patrick Rebeschini, Yair Shenfeld, Max Simchowitz, Kiran Vodrahalli, Weichen Wang, Igor Zabukovec, Cyril Zhang, Tianqi Zhao, and Ziwei Zhu for serving as scribes. Many thanks are also due to the participants of a reading group organized by Philippe Rigollet at MIT-consisting of Thao Do, Sam Elder, James Hirst, Jan-Christian Hütter, Asad Lodhia, Cheng Mao, Yaroslav Mukhin, Vira Semenova, and Jonathan Weed-who helped me correct many minor issues in the first version of these notes. Of course, I am entirely to blame for the errors that undoubtedly remain (or have been subsequently introduced).

Princeton, June 2014
Revised December 2016

\section*{Contents}
1 Introduction ..... 1
1.1 What is this course about? ..... 1
1.2 Some general principles ..... 2
1.3 Organization of this course ..... 10
Part I Concentration
2 Variance bounds and Poincaré inequalities ..... 13
2.1 Tensorization and bounded differences ..... 13
2.2 Markov semigroups ..... 21
2.3 Poincaré inequalities ..... 26
2.4 Variance identities and exponential ergodicity ..... 36
3 Subgaussian concentration and log-Sobolev inequalities ..... 45
3.1 Subgaussian variables and Chernoff bounds ..... 46
3.2 The martingale method ..... 50
3.3 The entropy method ..... 55
3.4 Modified log-Sobolev inequalities ..... 63
4 Lipschitz concentration and transportation inequalities ..... 73
4.1 Concentration in metric spaces ..... 73
4.2 Transportation inequalities and tensorization ..... 80
4.3 Talagrand's concentration inequality ..... 90
4.4 Dimension-free concentration and the $T_{2}$-inequality ..... 99
Part II Suprema
5 Maxima, approximation, and chaining ..... 113
5.1 Finite maxima ..... 113
5.2 Covering, packing, and approximation ..... 119
5.3 The chaining method ..... 131
5.4 Penalization and the slicing method ..... 140
6 Gaussian processes ..... 151
6.1 Comparison inequalities ..... 152
6.2 Chaining in reverse and stationary processes ..... 162
6.3 The majorizing measure theorem ..... 170
6.4 The generic chaining, admissible nets, and trees ..... 181
7 Empirical processes and combinatorics ..... 197
7.1 The symmetrization method ..... 198
7.2 Vapnik-Chervonenkis combinatorics ..... 208
7.3 Combinatorial dimension and uniform covering ..... 224
7.4 The iteration method ..... 237
Part III Further Topics
8 Sharp transitions and hypercontractivity ..... 253
8.1 From sharp transitions to concentration ..... 254
8.2 Hypercontractivity and log-Sobolev inequalities ..... 260
8.3 Talagrand's $L^{1}-L^{2}$ inequality ..... 269
9 Universality ..... 283
9.1 The Lindeberg method ..... 284
9.2 Stein's method ..... 294
9.3 A second-order Poincaré inequality ..... 305
References ..... 313

\section*{Introduction}

\subsection*{1.1 What is this course about?}

What is probability in high dimension? There is no good answer to this question. High-dimensional probabilistic problems arise in numerous areas of science, engineering, and mathematics. A (very incomplete) list might include:
\begin{itemize}
\item[-] Large random structures: random matrices, random graphs, ...
\item[-] Statistics and machine learning: estimation, prediction and model selection for high-dimensional data.
\item[-] Randomized algorithms in computer science.
\item[-] Random codes in information theory.
\item[-] Statistical physics: Gibbs measures, percolation, spin glasses, ...
\item[-] Random combinatorial structures: longest increasing subsequence, spanning trees, travelling salesman problem, . . .
\item[-] Probability in Banach spaces: probabilistic limit theorems for Banachvalued random variables, empirical processes, local theory of Banach spaces, geometric functional analysis, convex geometry.
\item[-] Mixing times and other phenomena in high-dimensional Markov chains.
\end{itemize}
At first sight, these different topics appear to have limited relation to one another. Each of these areas is a field in its own right, with its own unique ideas, mathematical methods, etc. In fact, even the high-dimensional nature of the problems involved can be quite distinct: in some of these problems, "high dimension" refers to the presence of many distinct but interacting random variables; in others, the problems arise in high-dimensional spaces and probabilistic methods enter the picture indirectly. It would be out of the question to cover all of these topics in a single course.

Despite this wide array of quite distinct areas, there are some basic probabilistic principles and techniques that arise repeatedly across a broad range of high-dimensional problems. These ideas, some of which will be described at a very informal level below, typically take the form of nonasymptotic probabilistic inequalities. Here nonasymptotic means that we are not concerned
with limit theorems (as in many classical probabilistic results), but rather with explicit estimates that are either dimension-free, or that capture precisely the dependence of the problem on the relevant dimensional parameters. There are at least two reasons for the importance of such methods. First, in many high-dimensional problems there may be several different parameters of interest; in asymptotic results one must take all these parameters to the limit in a fixed relation to one another, while the nonasymptotic viewpoint allows to express the interrelation between the different parameters in a much more precise way. More importantly, high-dimensional problems typically involve interactions between a large number of degrees of freedom whose aggregate contributions to the phenomenon of interest must be accounted for in the mathematical analysis; the explicit nature of nonasymptotic estimates makes them particularly well suited to be used as basic ingredients of the analysis, even if the ultimate result of interest is asymptotic in nature.

The goal of this course is to develop a set of ideas that arise repeatedly in the investigation of high-dimensional random structures across different fields. Our aim will not only be to build up a common toolbox in a systematic way, but we will also attempt to show how these tools fit together to yield a surprisingly cohesive probabilistic theory. Of course, one should not expect that any genuinely interesting problem that arises in one of the various fascinating areas listed above can be resolved by an immediate application of a tool in our toolbox; the solution of such problems typically requires insights that are specific to each area. However, the common set of ideas that we will develop provides key ingredients for the investigation of many high-dimensional phenomena, and forms an essential basis for work in this area.

\subsection*{1.2 Some general principles}

The toolbox that we will develop is equipped to address a number of different phenomena that arise in high dimension. To give a broad overview of some of the ideas to be developed, and to set the stage for coming attractions, we will organize our theory around four informal "principles" to be described presently. None of these principles corresponds to one particular theorem or admits a precise mathematical description; rather, each principle encompasses a family of conceptually related results that appear in different guises in different settings. The bulk of this course is aimed at making these ideas precise.

\subsection*{1.2.1 Concentration}

If $X_{1}, X_{2}, \ldots$ are i.i.d. random variables, then
$$
\frac{1}{n} \sum_{k=1}^{n} X_{k}-\mathbf{E}\left[\frac{1}{n} \sum_{k=1}^{n} X_{k}\right] \rightarrow 0 \quad \text { as } \quad n \rightarrow \infty
$$
by the law of large numbers. Another way of stating this is as follows: if we define the function $f\left(x_{1}, \ldots, x_{n}\right)=\frac{1}{n} \sum_{k=1}^{n} x_{k}$, then for large $n$ the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is close to its mean (that is, its fluctuations are small).

It turns out that this phenomenon is not restricted to linear functions $f$ : it is a manifestation of a general principle, the concentration phenomenon, by virtue of which it is very common for functions of many independent variables to have small fluctuations. Let us informally state this principle as follows.

If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) random variables, then the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is "close" to its mean $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ provided that the function $f\left(x_{1}, \ldots, x_{n}\right)$ is not too "sensitive" to any of the coordinates $x_{i}$.
Of course, to make such a statement precise, we have to specify:
\begin{itemize}
\item[-] What do we mean by "sensitive"?
\item[-] What do we mean by "close"?
\end{itemize}
We will develop a collection of results, and some general methods to prove such results in different settings, in which these concepts are given a precise meaning. In each case, such a result takes the form of an explicit bound on a quantity that measures the size of the fluctuations $f\left(X_{1}, \ldots, X_{n}\right)-$ $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ (such as the variance or tail probabilities) in terms of "dimension" $n$ and properties of the distribution of the random variables $X_{i}$.

The concentration phenomenon is in many ways omnipresent in our everyday experience. For example, it suggests why the world around us behaves in a predictable manner, despite being composed of a humongous number of microscopic particles which, as we are told by the laws of physics, behave very randomly indeed. On the other hand, it is perhaps far from clear at this point why a principle of the above type might be expected to hold. We will develop a number of general tools to prove such results that provide insight into the nature of concentration, as well as its connection with other topics.

One theme that will arise repeatedly in the sequel is the relation between concentration and the rate of convergence to equilibrium of Markov processes. At first sight, these appear to be entirely different questions: the concentration problem is concerned with the fluctuations of $f(X)$ for a given (vector-valued) random variable $X$ and (possibly very nonlinear) function $f$, with no Markov process in sight. Nonetheless, it turns out that one can prove concentration properties by investigating Markov processes that have the law of $X$ as their stationary distribution. Conversely, functional inequalities closely connected to concentration can be used to investigate the convergence of Markov processes to the stationary distribution (which is of interest in its own right in many areas, for example, in non-equilibrium statistical mechanics or Markov chain Monte Carlo algorithms). Once this connection has been understood, it will also become clear in what manner such results can be systematically improved. This will lead us to the notion of hypercontractivity of Markov
semigroups, which is in turn of great interest in various other problems. Several other connections that yield significant insight into the concentration phenomenon, including to isoperimetric problems and problems in optimal transportation and information theory, will be developed along the way.

\subsection*{1.2.2 Suprema}

The concentration principle is concerned with the deviation of a random function $f\left(X_{1}, \ldots, X_{n}\right)$ from its mean $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$. However, it does not provide any information on the value of $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ itself. In fact, the two problems of estimating the magnitude and the fluctuations of $f\left(X_{1}, \ldots, X_{n}\right)$ prove to be quite distinct, and must be treated by different methods.

A remarkable feature of the concentration principle is that it provides information on the fluctuations for very general functions $f$ : even in cases where the function $f$ is very complicated to compute (for example, when it is defined in terms of a combinatorial optimization problem), it is often possible to estimate its sensitivity to the coordinates by elementary methods. When it comes to estimating the magnitude of the corresponding random variable, there is no hope to develop a principle that holds at this level of generality: the functions $f$ that arise in the different areas described in the previous section are very different in nature, and we cannot hope to develop general tools to address such problems without assuming some additional structure.

A structure that proves to be of central importance in many high-dimensional problems is that of random variables $F$ defined as the supremum
$$
F=\sup _{t \in T} X_{t}
$$
of a random process $\left\{X_{t}\right\}_{t \in T}$ (that is, a family of random variables indexed by a set $T$ that is frequently high- or infinite-dimensional). The reason that such quantities play an important role in high-dimensional problems is twofold. On the one hand, problems in high dimension typically involve a large number of interdependent degrees of freedom; the need to obtain simultaneous control over many random variables thus arises frequently as an ingredient of the mathematical analysis. On the other hand, there are many problems in which various quantities of interest can be naturally expressed in terms of suprema. Let us consider a few simple examples for sake of illustration.

Example 1.1 (Random matrices). Let $M=\left(M_{i j}\right)_{1 \leq i, j \leq n}$ be a random matrix whose entries $M_{i j}$ are independent (let us assume they are Gaussian for sake of illustration). One question of interest in this setting is to estimate the magnitude of the matrix norm $\|M\|$ (the largest singular value of $M$ ), which is a nontrivial function of matrix entries. But recall from linear algebra that
$$
\|M\|=\sup _{v, w \in B_{2}}\langle v, M w\rangle,
$$
where $B_{2}$ is the (Euclidean) unit ball and $\langle\cdot, \cdot\rangle$ denotes the usual inner product in $\mathbb{R}^{n}$. We can therefore treat the matrix norm $\|M\|$ as the supremum of the Gaussian process $\left\{X_{v, w}=\langle v, M w\rangle\right\}_{v, w \in B_{2}}$ indexed by $B_{2} \times B_{2}$.

Example 1.2 (Norms of random vectors). Let $X$ be a random vector in $\mathbb{R}^{n}$, and let $\|\cdot\|_{B}$ be any norm on $\mathbb{R}^{n}$ (where $B$ denotes the unit ball of $\|\cdot\|_{B}$ ). The duality theory of Banach spaces implies that we can write
$$
\|X\|_{B}=\sup _{t \in B^{\circ}}\langle t, X\rangle,
$$
where $B^{\circ}$ denotes the dual ball. In this manner, the supremum of the random process $\left\{X_{t}=\langle t, X\rangle\right\}_{t \in B^{\circ}}$ arises naturally in probability in Banach spaces.

Example 1.3 (Empirical risk minimization). Many problems in statistics and machine learning may be formulated as the problem of computing
$$
\underset{\theta \in \Theta}{\operatorname{argmin}} \mathbf{E}[l(\theta, X)]
$$
given only observed "data" consisting of i.i.d. samples $X_{1}, \ldots, X_{n} \sim X$ (that is, without knowledge of the law of $X$ ). Here $l$ is a given loss function and $\Theta$ is a given parameter space, which depend on the problem at hand.

Perhaps the simplest general way to address this problem is to reason as follows. By the law of large numbers, we can approximate the risk for a fixed parameter $\theta$ by the empirical risk which depends only on the data:
$$
\mathbf{E}[l(\theta, X)] \approx \frac{1}{n} \sum_{k=1}^{n} l\left(\theta, X_{k}\right) .
$$
On might therefore naturally expect that
$$
\underset{\theta \in \Theta}{\operatorname{argmin}} \mathbf{E}[l(\theta, X)] \approx \underset{\theta \in \Theta}{\operatorname{argmin}} \frac{1}{n} \sum_{k=1}^{n} l\left(\theta, X_{k}\right) .
$$
This approach to estimating the optimal parameter $\theta$ from data is called empirical risk minimization. The problem is now to estimate how close the empirical risk minimizer is to the optimal parameter as a function of the number of samples $n$, the dimension of the parameter space $\Theta$, the dimension of the state space of $X$, etcetera. The resolution of this question leads naturally to the investigation of quantities such as the uniform deviation
$$
\sup _{\theta \in \Theta} \frac{1}{n} \sum_{k=1}^{n}\left\{l\left(\theta, X_{k}\right)-\mathbf{E}[l(\theta, X)]\right\},
$$
which is the supremum of a random process. Estimating the magnitude of suprema arises in a similar manner in a wide array of statistical problems.

Example 1.4 (Convex functions). In principle, we can formulate the problem of estimating $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ as a supremum problem whenever $f$ is convex. Indeed, by convex duality, we can express any convex function $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ as
$$
f(x)=\sup _{y \in \mathbb{R}^{n}}\left\{\langle y, x\rangle-f^{*}(y)\right\},
$$
where $f^{*}$ denotes the convex conjugate of $f$. The function $f\left(X_{1}, \ldots, X_{n}\right)$ can therefore be expressed as the supremum of the random process $\left\{X_{y}=\right.$ $\langle y, X\rangle\}_{y \in \mathbb{R}^{n}}$ after subtracting the "penalty" $f^{*}(y)$ (alternatively, $f^{*}$ can be absorbed in the definition of $X_{y}$ ). This shows that the investigation of suprema is in fact surprisingly general; this general point of view is very useful in some applications, while more direct methods might be more suitable in other cases.

In all these cases, the process $X_{t}$ itself admits a simple description, and the difficulty lies in obtaining good estimates on the magnitude of the supremum (for example, to estimate the mean or the tail probabilities). In this setting, a second general principle appears that provides a key tool in many high-dimensional problems. We informally state this principle as follows.

> If the random process $\left\{X_{t}\right\}_{t \in T}$ is "sufficiently continuous," then the magnitude of the supremum $\sup _{t \in T} X_{t}$ is controlled (in the sense that we have estimates from above, and in some cases also from below) by the "complexity" of the index set $T$.
Of course, to make this precise, we have to specify:
\begin{itemize}
\item[-] What do we mean by "sufficiently continuous"?
\item[-] What do we mean by "complexity"?
\end{itemize}
These concepts will be given a precise meaning in the sequel. In particular, let us note that while the supremum of a random process is a probabilistic object, complexity is not: we will in fact consider different geometric (packing and covering numbers and trees) and combinatorial (shattering and combinatorial dimension) notions of complexity. We will develop a collection of powerful tools, such as chaining and slicing methods, that make the connection between these probabilistic, geometric, and combinatorial notions in a general setting. A number of other useful tools will be developed along the way, such as basic methods for bounding Gaussian and Rademacher processes.

\subsection*{1.2.3 Universality}

Let $X_{1}, X_{2}, \ldots$ be i.i.d. random variables with finite variance. As in our discussion of concentration, let us recall once more the law of large numbers
$$
\frac{1}{n} \sum_{k=1}^{n}\left\{X_{k}-\mathbf{E} X_{k}\right\} \rightarrow 0 \quad \text { as } \quad n \rightarrow \infty .
$$

In this setting, however, we do not only know that the fluctuations are of order $n^{-1 / 2}$ (as is captured by the concentration phenomenon), but we have much more precise information as well: by the central limit theorem, we have a precise description of the distribution of the fluctuations, as
$$
\frac{1}{\sqrt{n}} \sum_{k=1}^{n}\left\{X_{k}-\mathbf{E} X_{k}\right\} \approx \text { Gaussian }
$$
when $n$ is large. A different way of phrasing this property is that
$$
\frac{1}{\sqrt{n}} \sum_{k=1}^{n}\left\{X_{k}-\mathbf{E} X_{k}\right\} \approx \frac{1}{\sqrt{n}} \sum_{k=1}^{n}\left\{G_{k}-\mathbf{E} G_{k}\right\},
$$
where $G_{k}$ are independent Gaussian random variables with the same mean and variance of $X_{k}$ (here $\approx$ denotes closeness of the distributions). Beside the fact that this gives precise distributional information, what is remarkable about such results is that they become insensitive to the distribution of the original random variables $X_{k}$ as $n \rightarrow \infty$. The phenomenon that the detailed features of the distribution of the individual components of a problem become irrelevant in high dimension is often referred to a universality.

As in the case of concentration, it turns out that this phenomenon is not restricted to linear functions of independent random variables, but is in fact a manifestation of a more general principle. We state it informally as follows.

If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) random variables, then the expectation $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ is "insensitive" to the distribution of $X_{1}, \ldots, X_{n}$ when the function $f$ is "sufficiently smooth."
Of course, to make this precise, we have to specify:
\begin{itemize}
\item[-] What do we mean by "insensitive"?
\item[-] What do we mean by "sufficiently smooth"?
\end{itemize}
We will develop some basic quantitative methods to prove universality in which these concepts are given a precise meaning.

The interest of the universality phenomenon is twofold. First, the presence of the universality property suggests that the high-dimensional phenomenon under investigation is in a sense robust to the precise details of the model ingredients, a conclusion of significant interest in its own right (of course, there are also many high-dimensional phenomena that are not universal!) Second, there are often situations in which the quantities of interest can be evaluated by explicit computation when the underlying random variables have a special distribution, but where such explicit analysis would be impossible in a general setting. For example, in random matrix theory, many explicit computations are possible for appropriately defined Gaussian random matrices due to the invariance of the distribution under orthogonal transformations, while such computations would be completely intractable for other distributions of the
entries. In such cases, universality properties provide a crucial tool to reduce the proofs of general results to those in a tractable special case.

Let us note that the universality phenomenon is not necessarily related to the Gaussian distribution: universality simply states that certain probabilistic quantities do not depend strongly on the distribution of the individual components. However, Gaussian distributions do appear frequently in many high-dimensional problems that involve the aggregate effect of many independent degrees of freedom, as do several other distributions (such as Poisson distributions in discrete problems and extreme value distributions for maxima of independent random variables; a much less well understood phenomenon is the appearance of the Tracy-Widom distribution in many complex systems that are said to belong to the "KPZ universality class," a topic of intense recent activity in probability theory.) Thus the related but more precise question of when the distribution a random variable $F$ is close to Gaussian or to some other distribution also arises naturally in this setting. Explicit nonasymptotic estimates in terms of dimensional parameters of the problem can be obtained using a set of tools (collectively known as Stein's method) that have proved to be very useful in a number of high-dimensional problems.

\subsection*{1.2.4 Sharp transitions}

The last phenomenon that we will discuss lends itself least well to formalization in terms of a general principle, even by the informal standard of our discussion so far. Nonetheless, the ubiquity of this phenomenon in high-dimensional systems prompts us to discuss it as a separate principle.

Most probabilistic models are defined in terms of some natural problem parameters. One might generally expect that the behavior of the model changes in a smooth manner as one varies the underlying parameters. It is a remarkable feature of high-dimensional systems that this is often not the case: their behavior tends to undergo abrupt changes when the model parameters cross some threshold value, a phenomenon commonly known as a phase transition. The classical example from our everyday experience is that water abruptly turns from liquid to gas when its temperature reaches boiling point: the abrupt nature of this transition is not due to a conspiracy between the water molecules, but is rather a general feature of high-dimensional systems. Indeed, the vast majority of the models that arise in the different subjects described at the beginning of this chapter exhibit some form of phase transition. Unfortunately, the methods needed to obtain a precise understanding of these transitions depend rather strongly on the context in which they arise, and a general theory of phase transitions is too much to hope for. We will nonetheless exhibit a basic mechanism that provides some common understanding of why sharp transitions occur in a variety of interesting situations.

It is easiest once again to illustrate this phenomenon in a toy setting using the law of large numbers. Let $X_{1}, X_{2} \ldots$ be i.i.d. Bernoulli random variables, that is, $\mathbf{P}\left[X_{k}=1\right]=p$ and $\mathbf{P}\left[X_{k}=0\right]=1-p$. The probability $p$ of the
individual variables is the natural parameter of this model. Let
$$
Z=\mathbf{1}_{\frac{1}{n} \sum_{k=1}^{n} X_{k} \geq \frac{1}{2}}
$$
be the majority function, that is, $Z=1$ if the majority of $X_{1}, \ldots, X_{n}$ are one (including a tie), and $Z=0$ if the majority of $X_{1}, \ldots, X_{n}$ are zero. Then
$$
\mathbf{E}[Z] \rightarrow\left\{\begin{array}{ll}
0 & \text { if } p<\frac{1}{2}, \\
1 & \text { if } p>\frac{1}{2}
\end{array} \quad \text { as } n \rightarrow \infty\right.
$$
by the law of large numbers. That is, as $n \rightarrow \infty$, the behavior of $Z$ undergoes an abrupt transition as the parameter $p$ crosses the threshold value $p^{*}=\frac{1}{2}$. In fact, as the fluctuations of $\frac{1}{n} \sum_{k=1}^{n} X_{k}$ are of order $\sim \frac{1}{\sqrt{n}}$ by the central limit theorem, we clearly obtain the following picture for finite $n$ :
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-015.jpg?height=303&width=481&top_left_y=819&top_left_x=509)
In particular, while the behavior of $\mathbf{E}[Z]$ depends rather smoothly on the parameter $p$ when the dimension $n$ is small, we observe that this transition becomes increasingly sharp in high dimension.

In this simple example, it is evident that the appearance of a sharp transition is nothing other than a consequence of the concentration phenomenon. One can indeed broadly view some form of concentration (in a general sense) as the reason for the appearance of sharp transitions in high-dimensional models. However, unlike in the above example, more complicated quantities that undergo sharp transitions are often not formulated in a manner that admits a direct application of the concentration principle of section 1.2.1. It nonetheless turns out that the above example is a manifestation of a more general principle that explains why sharp transitions arise in a variety of interesting and nontrivial situations. We informally state this principle as follows.

If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) events with probability $p$, then the probability of an event $f\left(X_{1}, \ldots, X_{n}\right)$ undergoes a "sharp transition" in $p$ if $f\left(x_{1}, \ldots, x_{n}\right)$ is monotone and depends in a "sufficiently symmetric" manner on the coordinates $x_{i}$.
Of course, to make this precise, we have to specify:
\begin{itemize}
\item[-] What do we mean by "sharp transition"?
\item[-] What do we mean by "sufficiently symmetric"?
\end{itemize}

We will develop a method to establish sharp transitions that gives a precise meaning to these concepts. In particular, we will see that an analogue of the above picture appears in many situations, and we will obtain quantitative information of the width of the transition region in this picture.

It should should be emphasized that the principle that we have formulated can only explain why a sharp (as opposed to smooth) transition occurs. It cannot in itself, however, provide any information on the location of the critical value $p^{*}$ at which the transition occurs. This situation is analogous to the situation in the setting of the concentration phenomenon, which controls the fluctuations of a random variable without providing any information on its magnitude. The location of the phase transition is of course of major interest in many problems, and must be addressed in a problem-specific manner.

As compared to the first three principles that we discussed, the general principle outlined in this section arises in a somewhat more restricted setting: it explains the emergence of phase transitions of monotone events, rather than of very general functions of independent random variables. It is therefore not as broadly applicable, in the precise form that we will develop, as many of the other ideas in this course. Unfortunately, there are few general principles for establishing sharp transitions, and it is not even clear how a significantly more general principle might be meaningfully formulated. Nonetheless, the principle formulated in this section is able to give a common explanation for the appearance of sharp transitions in a range of interesting problems, particularly those that appear in the study of random graphs, statistical mechanics, and theoretical computer science. In other situations, where the study of phase transitions must generally be addressed in a problem-specific manner, the insight that arises from this general perspective can nonetheless provide valuable intuition and guidance on how such questions can be approached.

\subsection*{1.3 Organization of this course}

We have introduced above four "principles" to motivate some of the general probabilistic mechanisms that arise in high-dimensional problems. These principles should not be taken too seriously, but rather as an informal guide to place into perspective the topics that we will cover in the sequel. In the following lectures, we will proceed to develop these ideas in a precise manner, and to exhibit the many interconnections between these topics.

\section*{Part I}

\section*{Concentration}

\section*{Variance bounds and Poincaré inequalities}

Recall the informal statement of the concentration phenomenon from Ch. 1:
If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) random variables, then the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is "close" to its mean $\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)$ provided that the function $f\left(x_{1}, \ldots, x_{n}\right)$ is not too "sensitive" to any of the coordinates $x_{i}$.
In this chapter, we will make a modest start towards making this principle precise by investigating bounds on the variance
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]:=\mathbf{E}\left[\left(f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)\right)^{2}\right]
$$
in terms of the "sensitivity" of the function $f$ to its coordinates. Various fundamental ideas and a rich theory already arise in this setting, and this is therefore our natural starting point. In the following chapters we will show how to go beyond the variance to obtain bounds on the distribution of the fluctuations of $f\left(X_{1}, \ldots, X_{n}\right)$ that are useful in many settings.

\subsection*{2.1 Tensorization and bounded differences}

At first sight, it might seem that the concentration principle is rather trivial when stated in terms of variance. Indeed, the variance of a constant function is zero, and it is easy to show that the variance of a function that is almost constant is almost zero. For example, we have the following simple lemma:

Lemma 2.1. Let $X$ be any (possibly vector-valued) random variable. Then
$$
\operatorname{Var}[f(X)] \leq \frac{1}{4}(\sup f-\inf f)^{2} \quad \text { and } \quad \operatorname{Var}[f(X)] \leq \mathbf{E}\left[(f(X)-\inf f)^{2}\right] .
$$

Proof. Note that
$$
\operatorname{Var}[f(X)]=\operatorname{Var}[f(X)-a] \leq \mathbf{E}\left[(f(X)-a)^{2}\right] \quad \text { for any } a \in \mathbb{R} .
$$
For the first inequality, let $a=(\sup f+\inf f) / 2$ and note that $|f(X)-a| \leq$ $(\sup f-\inf f) / 2$. For the second inequality, let $a=\inf f$. \(\square\)

The problem with this trivial result is that it does not capture at all the high-dimensional phenomenon that we set out to investigate. For example, it gives a terrible bound for the law of large numbers.

Example 2.2. Let $X_{1}, \ldots, X_{n}$ be independent random variables with values in [-1, 1], and let $f\left(x_{1}, \ldots, x_{n}\right)=\frac{1}{n} \sum_{k=1}^{n} x_{k}$. Then a direct computation gives
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]=\frac{1}{n^{2}} \sum_{k=1}^{n} \operatorname{Var}\left[X_{k}\right] \leq \frac{1}{n} .
$$
That is, the average of i.i.d. random variables concentrates increasingly well around its mean as the dimension is increased. On the other hand, both bounds of Lemma 2.1 give $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \lesssim 1$ : for example,
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \frac{1}{4}(\sup f-\inf f)^{2}=1 .
$$
Thus Lemma 2.1 provides a reasonable bound on the variance in one dimension, but is grossly inadequate in high dimension.

Of course, this should not be surprising: no independence was assumed in Lemma 2.1, and so there is no reason which we should obtain a sharper concentration phenomenon at this level of generality. For example, if $X_{1}, \ldots, X_{n}$ are random variables that are totally dependent $X_{1}=X_{2}=\ldots=X_{n}$, then the variance of $\frac{1}{n} \sum_{k=1}^{n} X_{k}$ is indeed of order one regardless of the "dimension" $n$, and Lemma 2.1 captures this situation accurately. The idea that concentration should improve in high dimension arises when there are many independent degrees of freedom. To capture this high-dimensional phenomenon, we must develop a method to exploit independence in our inequalities.

To this end, we presently introduce an idea that appears frequently in high-dimensional problems: we will deduce a bound for functions of independent random variables $X_{1}, \ldots, X_{n}$ (i.e., in high dimension) from bounds for functions of each individual random variable $X_{i}$ (i.e., in a single dimension). It is not at all obvious that this is possible: in general, one cannot expect to deduce high-dimensional inequalities from low-dimensional ones without introducing additional dimension-dependent factors. Those quantities for which this is in fact possible are said to tensorize. ${ }^{1}$ Quantities that tensorize behave well in high dimension, and are therefore particularly important in high-dimensional problems. We will presently prove that the variance is such a quantity. With the tensorization inequality for the variance in hand, we will have reduced the proof of concentration inequalities for functions of many independent random variables to obtaining such bounds for a single random variable.

\footnotetext{
${ }^{1}$ The joint law $\mu_{1} \otimes \cdots \otimes \mu_{n}$ of independent random variables $X_{1}, \ldots, X_{n}$ is the tensor product of the marginal laws $X_{i} \sim \mu_{i}$ : the terminology "tensorization" indicates that a quantity is well behaved under the formation of tensor products.
}

To formulate the tensorization inequality, let $X_{1}, \ldots, X_{n}$ be independent random variables. For each function $f\left(x_{1}, \ldots, x_{n}\right)$, we define the function
$$
\operatorname{Var}_{i} f\left(x_{1}, \ldots, x_{n}\right):=\operatorname{Var}\left[f\left(x_{1}, \ldots, x_{i-1}, X_{i}, x_{i+1}, \ldots, x_{n}\right)\right] .
$$
That is, $\operatorname{Var}_{i} f(x)$ is the variance of $f\left(X_{1}, \ldots, X_{n}\right)$ with respect to the variable $X_{i}$ only, the remaining variables being kept fixed.

Theorem 2.3 (Tensorization of variance). We have
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\sum_{i=1}^{n} \operatorname{Var}_{i} f\left(X_{1}, \ldots, X_{n}\right)\right]
$$
whenever $X_{1}, \ldots, X_{n}$ are independent.
Note that when $f$ is a linear function, it is readily checked that the inequality of Theorem 2.3 holds with equality: in this sense, the result is sharp.

The proof of Theorem 2.3 is a first example of the martingale method, which will prove useful for obtaining more general inequalities later on.

Proof. The idea of the proof is to mimic the trivial fact that the variance of the sum of independent random varaibles is the sum of the variances. At first sight, the general function $f\left(x_{1}, \ldots, x_{n}\right)$ need not look anything like a sum. We can nonetheless write it as a sum of random variables that, while not independent, still behave well when we compute the variance.

Define
$$
\Delta_{k}=\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k}\right]-\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right] .
$$
Then
$$
f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)=\sum_{k=1}^{n} \Delta_{k},
$$
and $\mathbf{E}\left[\Delta_{k} \mid X_{1}, \ldots, X_{k-1}\right]=0$, that is, $\Delta_{1}, \ldots, \Delta_{k}$ are martingale increments. In particular, as $\mathbf{E}\left[\Delta_{k} \Delta_{l}\right]=\mathbf{E}\left[\mathbf{E}\left[\Delta_{k} \mid X_{1}, \ldots, X_{k-1}\right] \Delta_{l}\right]=0$ for $l<k$, we have
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]=\mathbf{E}\left[\left(\sum_{k=1}^{n} \Delta_{k}\right)^{2}\right]=\sum_{k=1}^{n} \mathbf{E}\left[\Delta_{k}^{2}\right] .
$$
It remains to show that $\mathbf{E}\left[\Delta_{k}^{2}\right] \leq \mathbf{E}\left[\operatorname{Var}_{k} f\left(X_{1}, \ldots, X_{n}\right)\right]$ for every $k$.
To this end, note that
$$
\begin{aligned}
& \mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right] \\
& =\mathbf{E}\left[\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] \mid X_{1}, \ldots, X_{k-1}\right] \\
& =\mathbf{E}\left[\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] \mid X_{1}, \ldots, X_{k}\right],
\end{aligned}
$$
where we have used the tower property of the conditional expectation in the first equality, and that $X_{k}$ is independent of $X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}$ in the second equality. In particular, we can write $\Delta_{k}=\mathbf{E}\left[\tilde{\Delta}_{k} \mid X_{1}, \ldots, X_{k}\right]$ with
$$
\tilde{\Delta}_{k}=f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] .
$$
But as $X_{k}$ and $X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}$ are independent, we have
$$
\operatorname{Var}_{k} f\left(X_{1}, \ldots, X_{n}\right)=\mathbf{E}\left[\tilde{\Delta}_{k}^{2} \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] .
$$
We can therefore estimate using Jensen's inequality
$$
\mathbf{E}\left[\Delta_{k}^{2}\right]=\mathbf{E}\left[\mathbf{E}\left[\tilde{\Delta}_{k} \mid X_{1}, \ldots, X_{k}\right]^{2}\right] \leq \mathbf{E}\left[\tilde{\Delta}_{k}^{2}\right]=\mathbf{E}\left[\operatorname{Var}_{k} f\left(X_{1}, \ldots, X_{n}\right)\right],
$$
which completes the proof. \(\square\)

One can view tensorization of the variance in itself as an expression of the concentration phenomenon: $\operatorname{Var}_{i} f(x)$ quantifies the sensitivity of the function $f(x)$ to the coordinate $x_{i}$ in a distribution-dependent manner. Thus Theorem 2.3 already expresses the idea that if the sensitivity of $f$ to each coordinate is small, then $f\left(X_{1}, \ldots, X_{n}\right)$ is close to its mean. Unlike Lemma 2.1, however, Theorem 2.3 holds with equality for linear functions and thus captures precisely the behavior of the variance in the law of large numbers. The tensorization inequality generalizes this idea to arbitrary nonlinear functions, and constitutes our first nontrivial concentration result.

However, it may not be straightforward to compute $\operatorname{Var}_{i} f$ : this quantity depends not only on the function $f$, but also on the distribution of $X_{i}$. In many cases, Theorem 2.3 is the most useful in combination with a suitable bound on the variances $\operatorname{Var}_{i} f$ in each dimension. Even the trivial bounds of Lemma 2.1 already suffice to obtain a variance bound that is extremely useful in many cases. To this end, let us define the quantities
$$
\begin{aligned}
& D_{i} f(x):= \\
& \quad \sup _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right)-\inf _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right)
\end{aligned}
$$
and
$$
D_{i}^{-} f(x):=f\left(x_{1}, \ldots, x_{n}\right)-\inf _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right) .
$$
Then $D_{i} f(x)$ and $D_{i}^{-} f(x)$ quantify the sensitivity of the function $f(x)$ to the coordinate $x_{i}$ in a distribution-independent manner. The following bounds now follow immediately from Theorem 2.3 and Lemma 2.1.

Corollary 2.4 (Bounded difference inequalities). We have
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \frac{1}{4} \mathbf{E}\left[\sum_{i=1}^{n}\left(D_{i} f\left(X_{1}, \ldots, X_{n}\right)\right)^{2}\right]
$$
and
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\sum_{i=1}^{n}\left(D_{i}^{-} f\left(X_{1}, \ldots, X_{n}\right)\right)^{2}\right]
$$
whenever $X_{1}, \ldots, X_{n}$ are independent.
Let us illustrate the utility of these inequalities in a nontrivial example.
Example 2.5 (Random matrices). Let $M$ be an $n \times n$ symmetric matrix where $\left\{M_{i j}: i \geq j\right\}$ are i.i.d. symmetric Bernoulli random variables $\mathbf{P}\left[M_{i j}= \pm 1\right]=$ $\frac{1}{2}$. We are interested in $\lambda_{\text {max }}(M)$, the largest eigenvalue of $M$. This is a highly nonlinear function of the entries: it is not immediately obvious what is the order of magnitude of either the mean or the variance of $\lambda_{\text {max }}(M)$.

Recall from linear algebra that
$$
\lambda_{\max }(M)=\sup _{v \in B_{2}}\langle v, M v\rangle=\left\langle v_{\max }(M), M v_{\max }(M)\right\rangle,
$$
where $B_{2}=\left\{v \in \mathbb{R}^{n}:\|v\|_{2} \leq 1\right\}$ is the Euclidean unit ball in $\mathbb{R}^{n}$ and $v_{\text {max }}(M)$ is any eigenvector of $M$ with eigenvalue $\lambda_{\text {max }}(M)$. Since $\lambda_{\text {max }}(M)$ is the supremum of a random process, we will be able to use tools from the second part of this course to estimate its mean: it will turn out that $\mathbf{E}\left[\lambda_{\text {max }}(M)\right] \sim$ $\sqrt{n}$. Let us now use Corollary 2.4 to estimate the variance.

Let us consider for the time being a fixed matrix $M$ and indices $i \geq j$. Choose a symmetric matrix $M^{-}$such that
$$
\lambda_{\max }\left(M^{-}\right)=\inf _{M_{i j} \in\{-1,1\}} \lambda_{\max }(M),
$$
that is, $M_{i j}^{-}=M_{j i}^{-}$is chosen to minimize $\lambda_{\text {max }}\left(M^{-}\right)$while the remaining entries $M_{k l}^{-}=M_{k l}$ with $\{k, l\} \neq\{i, j\}$ are kept fixed. Then we can estimate
$$
\begin{aligned}
D_{i j}^{-} \lambda_{\max }(M) & =\lambda_{\max }(M)-\lambda_{\max }\left(M^{-}\right) \\
& =\left\langle v_{\max }(M), M v_{\max }(M)\right\rangle-\sup _{v \in B_{2}}\left\langle v, M^{-} v\right\rangle \\
& \leq\left\langle v_{\max }(M),\left(M-M^{-}\right) v_{\max }(M)\right\rangle \\
& =2 v_{\max }(M)_{i} v_{\max }(M)_{j}\left(M_{i j}-M_{i j}^{-}\right) \\
& \leq 4\left|v_{\max }(M)_{i}\right|\left|v_{\max }(M)_{j}\right|,
\end{aligned}
$$
where the penultimate line holds as $M_{k l}=M_{k l}^{-}$unless $k=i, l=j$ or $k=$ $j, l=i$, and the last line holds as $M_{i j}, M_{i j}^{-}$only take the values $\pm 1$. As this inequality holds for every matrix $M$ and indices $i, j$, Corollary 2.4 yields
$$
\operatorname{Var}\left[\lambda_{\max }(M)\right] \leq \mathbf{E}\left[\sum_{i \geq j} 16\left|v_{\max }(M)_{i}\right|^{2}\left|v_{\max }(M)_{j}\right|^{2}\right] \leq 16,
$$
where we have used that $\sum_{i=1}^{n} v_{\text {max }}(M)_{i}^{2}=1$. Thus the variance of the maximal eigenvalue of an $n \times n$ symmetric random matrix with Bernoulli entries is bounded uniformly in the dimension $n$ (in contrast to the mean $\sim \sqrt{n}$ ).

Remark 2.6. It is natural to ask whether the result of Example 2.5 is sharp: is $\operatorname{Var}\left[\lambda_{\text {max }}(M)\right]$ in fact of constant order as $n \rightarrow \infty$ ? It turns out that this is not the case: using specialized computations from random matrix theory, it can be shown that in fact $\operatorname{Var}\left[\lambda_{\text {max }}(M)\right] \sim n^{-1 / 3}$, that is, the fluctuations of the maximal eigenvalue in high dimension are even smaller than is predicted by Corollary 2.4. In this example, the suboptimal bound already arises at the level of Theorem 2.3: it is necessary to go beyond tensorization to beat the dimension-free rate obtained in Example 2.5.

This example highlights the fact that one cannot always expect to obtain an optimal bound by the application of a general theorem. However, this in no way diminishes the utility of these inequalities, whose aim is to provide general principles for obtaining concentration properties in high dimension. Indeed, even in the present example, we already obtained a genuinely nontrivial result-a dimension-free bound on the variance-using a remarkably simple analysis that did not use any special structure of random matrix problems. In many applications such dimension-free bounds suffice, or provide essential ingredients for a more refined problem-specific analysis. It should also be noted that there are many problems in which results such as Corollary 2.4 do give bounds of the optimal order. Whether there exist general principles that can capture the improved order of the fluctuations in settings such as Example 2.5-the superconcentration problem-remains a largely open question, though we will encounter some results along these lines in Chapter 8.

The bounded difference inequalities of Corollary 2.4, and the tensorization inequality of Theorem 2.3, are very useful in many settings. On the other hand, these inequalities can often be restrictive due to various drawbacks:
\begin{itemize}
\item[-] Due to the supremum and infimum in the definition of $D_{i} f$ or $D_{i}^{-} f$, bounds using bounded difference inequalities are typically restricted to situations where the random variables $X_{i}$ and/or the function $f$ are bounded. For example, the computation in Example 2.5 is useless for random matrices with Gaussian entries. On the other hand, the tensorization inequality itself does not require boundedness, but in nontrivial problems such as Example 2.5 it is typically far from clear how to bound $\operatorname{Var}_{i} f$.
\item[-] Bounded difference inequalities do not capture any information on the distribution of $X_{i}$. For example, suppose $X_{1}, \ldots, X_{n}$ are i.i.d., and consider $f(x)=\frac{1}{\sqrt{n}} \sum_{k=1}^{n} x_{k}$. Then $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]=\operatorname{Var}\left[X_{1}\right]$, but the bounded difference inequality only gives $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq\left\|X_{1}\right\|_{\infty}^{2}$. The latter will be very pessimistic when $\operatorname{Var}\left[X_{1}\right] \ll\left\|X_{1}\right\|_{\infty}^{2}$. On the other hand, the tensorization inequality is too distribution-dependent in that it is often unclear how to bound $\operatorname{Var}_{i} f$ directly for a given distribution.
\item[-] The tensorization method depends fundamentally on the independence of $X_{1}, \ldots, X_{n}$ : it is not clear how this method can be extended beyond independence to treat more general classes of high-dimensional distributions.
\end{itemize}

To address these issues, we must develop a more general framework for understanding and proving variance inequalities.

Let us note that the inequalities obtained in this section can be viewed as special cases of a general family of inequalities that are informally described as follows. We can interpret $D_{i} f$ as a type of "discrete derivative of the function $f(x)$ with respect to the variable $x_{i}$." Similarly, $D_{i}^{-} f$ can be viewed as a one-sided version of the discrete derivative. More vaguely, one could also view $\operatorname{Var}_{i} f$ as a type of squared discrete derivative. Thus the inequalities of this section are, roughly speaking, of the following form:
$$
\text { " } \operatorname{variance}(f) \lesssim \mathbf{E}\left[\|\operatorname{gradient}(f)\|^{2}\right] \text {. " }
$$
Inequalities of this type are called Poincaré inequalities (after H. Poincaré who first published such an inequality for the uniform distribution on a bounded domain in $\mathbb{R}^{n}$ and for the classical notion of gradient, ca. 1890). It turns out that the validity of a Poincaré inequality for a given distribution is intimately connected the convergence rate of a Markov process that admits that distribution as a stationary measure. This fundamental connection between two probabilistic problems provides a powerful framework to understand and prove a broad range of Poincaré inequalities for different distributions and with various different notions of "gradient" (and, conversely, a powerful method to bound the convergence rate of Markov processes in high dimension-an important problem in its own right with applications in areas ranging from statistical mechanics to Markov Chain Monte Carlo algorithms in computer science and in computational statistics). We therefore set out in the sequel to develop this connection in some detail. Before we can do that, however, we must first recall some basic elements of the theory of Markov processes.

\section*{Problems}
2.1 (Banach-valued sums). Let $X_{1}, \ldots, X_{n}$ be independent random variables with values in a Banach space $\left(B,\|\cdot\|_{B}\right)$. Suppose these random variables are bounded in the sense that $\left\|X_{i}\right\|_{B} \leq C$ a.s. for every $i$. Show that
$$
\operatorname{Var}\left(\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\|_{B}\right) \leq \frac{C^{2}}{n} .
$$
This is a simple vector-valued variant of the elementary fact that the variance of $\frac{1}{n} \sum_{k=1}^{n} X_{k}$ for real-valued random variables $X_{k}$ is of order $\frac{1}{n}$.
2.2 (Rademacher processes). Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be independent symmetric Bernoulli random variables $\mathbf{P}\left[\varepsilon_{i}= \pm 1\right]=\frac{1}{2}$ (also called Rademacher variables), let $T \subseteq \mathbb{R}^{n}$. The following identity is completely trivial:
$$
\sup _{t \in T} \operatorname{Var}\left[\sum_{k=1}^{n} \varepsilon_{k} t_{k}\right]=\sup _{t \in T} \sum_{k=1}^{n} t_{k}^{2} .
$$

Prove the following nontrivial fact:
$$
\operatorname{Var}\left[\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k}\right] \leq 4 \sup _{t \in T} \sum_{k=1}^{n} t_{k}^{2} .
$$
Thus taking the supremum inside the variance costs at most a constant factor.
2.3 (Bin packing). This is a classical application of bounded difference inequalities. Let $X_{1}, \ldots, X_{n}$ be i.i.d. random variables with values in [0,1]. Each $X_{i}$ represents the size of a package to be shipped. The shipping containers are bins of size 1 (so each bin can hold a set packages whose sizes sum to at most 1). Let $B_{n}=f\left(X_{1}, \ldots, X_{n}\right)$ be the minimal number of bins needed to store the packages. Note that computing $B_{n}$ is a hard combinatorial optimization problem, but we can bound its mean and variance by easy arguments.
\begin{itemize}
\item[a.] Show that $\operatorname{Var}\left[B_{n}\right] \leq n / 4$.
\item[b.] Show that $\mathbf{E}\left[B_{n}\right] \geq n \mathbf{E}\left[X_{1}\right]$.
\end{itemize}
Thus the fluctuations $\sim \sqrt{n}$ of $B_{n}$ are much smaller than its magnitude $\sim n$.
2.4 (Order statistics and spacings). Let $X_{1}, \ldots, X_{n}$ be independent random variables, and denote by $X_{(1)} \geq \ldots \geq X_{(n)}$ their decreasing rearrangement (so $X_{(1)}=\max _{i} X_{i}, X_{(n)}=\min _{i} X_{i}$, etc.) Show that
$$
\operatorname{Var}\left[X_{(k)}\right] \leq k \mathbf{E}\left[\left(X_{(k)}-X_{(k+1)}\right)^{2}\right] \quad \text { for } 1 \leq k \leq n / 2,
$$
and that
$$
\operatorname{Var}\left[X_{(k)}\right] \leq(n-k+1) \mathbf{E}\left[\left(X_{(k-1)}-X_{(k)}\right)^{2}\right] \text { for } n / 2<k \leq n .
$$
2.5 (Convex Poincaré inequality). Let $X_{1}, \ldots, X_{n}$ be independent random variables taking values in $[a, b]$. The bounded difference inequalities of Corollary 2.4 estimate the variance $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ in terms of discrete derivatives $D_{i} f$ or $D_{i}^{-} f$ of the function $f$. The goal of this problem is to show that if the function $f$ is convex, then one can obtain a similar bound in terms of the ordinary notion of derivative $\nabla_{i} f(x)=\partial f(x) / \partial x_{i}$ in $\mathbb{R}^{n}$.
\begin{itemize}
\item[a.] Show that if $g: \mathbb{R} \rightarrow \mathbb{R}$ is convex, then
$$
g(y)-g(x) \geq g^{\prime}(x)(y-x) \quad \text { for all } x, y \in \mathbb{R} .
$$
\item[b.] Show using part a. and Corollary 2.4 that if $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ is convex, then
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq(b-a)^{2} \mathbf{E}\left[\left\|\nabla f\left(X_{1}, \ldots, X_{n}\right)\right\|^{2}\right] .
$$
\item[c.] Conclude that if $f$ is convex and $L$-Lipschitz, i.e., $|f(x)-f(y)| \leq L\|x-y\|$ for all $x, y \in[a, b]^{n}$, then $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq L^{2}(b-a)^{2}$.
\end{itemize}

\subsection*{2.2 Markov semigroups}

A (homogeneous) Markov process $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$is a random process that satisfies the Markov property: for every bounded measurable function $f$ and $s, t \in \mathbb{R}_{+}$, there is a bounded measurable function $P_{s} f$ such that
$$
\mathbf{E}\left[f\left(X_{t+s}\right) \mid\left\{X_{r}\right\}_{r \leq t}\right]=\left(P_{s} f\right)\left(X_{t}\right) .
$$
[We do not put any restrictions on the state space: $X_{t}$ can take values in any measurable space $E$, and the functions above are of the form $f: E \rightarrow \mathbb{R}$.] The interpretation, of course, is classical: the behavior of the process in the future $X_{t+s}$ depends on the history to date $\left\{X_{r}\right\}_{r \leq t}$ only through the current state $X_{t}$, and is independent of the prior history; that is, the dynamics of the Markov processes are memoryless. The assumption that $P_{s} f$ does not also depend on $t$ in the above expression (the homogeneity property) indicates that the same dynamical mechanism is used at each time.

A probability measure $\mu$ is called stationary or invariant if
$$
\mu\left(P_{t} f\right)=\mu(f) \quad \text { for all } t \in \mathbb{R}_{+}, \text {bounded measurable } f .
$$
To interpret this notion, suppose that $X_{0} \sim \mu$. Then
$$
\mathbf{E}\left[f\left(X_{t}\right)\right]=\mathbf{E}\left[\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}\right]\right]=\mathbf{E}\left[P_{t} f\left(X_{0}\right)\right]=\mu\left(P_{t} f\right) .
$$
Thus if $\mu$ is stationary, then $\mathbf{E}\left[f\left(X_{t}\right)\right]=\mu(f)$ for every $t \in \mathbb{R}_{+}$and $f$ : in particular, if the process is initially distributed according to the stationary measure $X_{0} \sim \mu$, then the process remains distributed according to the stationary measure $X_{t} \sim \mu$ for every time $t$. In other words, stationary measures describe the "steady-state" or "equilibrium" behavior of a Markov process.

Let us describe a few basic facts about the functions $P_{t} f$.
Lemma 2.7. Let $\mu$ be a stationary measure. Then the following hold for all $p \geq 1, t, s \in \mathbb{R}_{+}, \alpha, \beta \in \mathbb{R}$, bounded measurable functions $f, g$ :
\begin{itemize}
\item[1.] $\left\|P_{t} f\right\|_{L^{p}(\mu)} \leq\|f\|_{L^{p}(\mu)}:=\mu\left(f^{p}\right)^{1 / p}$ (contraction).
\item[2.] $P_{t}(\alpha f+\beta g)=\alpha P_{t} f+\beta P_{t} g \mu$-a.s. (linearity).
\item[3.] $P_{t+s} f=P_{t} P_{s} f \mu-a . s$. (semigroup property).
\item[4.] $P_{t} 1=1 \mu$-a.s. (conservativeness).
\end{itemize}
In particular, $\left\{P_{t}\right\}_{t \in \mathbb{R}_{+}}$defines a semigroup of linear operators on $L^{p}(\mu)$.
Proof. Assume that $X_{0} \sim \mu$. To prove contraction, note that
$$
\left\|P_{t} f\right\|_{L^{p}(\mu)}^{p}=\mathbf{E}\left[\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}\right]^{p}\right] \leq \mathbf{E}\left[\mathbf{E}\left[f\left(X_{t}\right)^{p} \mid X_{0}\right]\right]=\|f\|_{L^{p}(\mu)}^{p},
$$
where we have used Jensen's inequality. Linearity follows similarly as
$$
\mathbf{E}\left[\alpha f\left(X_{t}\right)+\beta g\left(X_{t}\right) \mid X_{0}\right]=\alpha \mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}\right]+\beta \mathbf{E}\left[g\left(X_{t}\right) \mid X_{0}\right] .
$$

To prove the semigroup property, note that
$$
\mathbf{E}\left[f\left(X_{t+s}\right) \mid X_{0}\right]=\mathbf{E}\left[\mathbf{E}\left[f\left(X_{t+s}\right) \mid\left\{X_{r}\right\}_{r \leq t}\right] \mid X_{0}\right]=\mathbf{E}\left[P_{s} f\left(X_{t}\right) \mid X_{0}\right] .
$$
The last property is trivial. \(\square\)

Remark 2.8. Let $\mu$ be a stationary measure. In view of Lemma 2.7, it is easily seen that the definition and basic properties of $P_{t} f$ make sense not only for bounded measurable functions $f$, but also for every $f \in L^{1}(\mu)$. From now on, we will assume the $P_{t} f$ is defined in this manner for every $f \in L^{1}(\mu)$.

As an illustration of these basic properties, let us prove the following elementary observation. In the sequel, we will write $\operatorname{Var}_{\mu}(f):=\mu\left(f^{2}\right)-\mu(f)^{2}$.

Lemma 2.9. Let $\mu$ be a stationary measure. Then $t \mapsto \operatorname{Var}_{\mu}\left(P_{t} f\right)$ is a decreasing function of time for every function $f \in L^{2}(\mu)$.

Proof. Note that
$$
\begin{aligned}
\operatorname{Var}_{\mu}\left(P_{t} f\right) & =\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)}^{2}=\left\|P_{t}(f-\mu f)\right\|_{L^{2}(\mu)}^{2}=\left\|P_{t-s} P_{s}(f-\mu f)\right\|_{L^{2}(\mu)}^{2} \\
& \leq\left\|P_{s}(f-\mu f)\right\|_{L^{2}(\mu)}^{2}=\left\|P_{s} f-\mu f\right\|_{L^{2}(\mu)}^{2}=\operatorname{Var}_{\mu}\left(P_{s} f\right)
\end{aligned}
$$
for every $0 \leq s \leq t$. \(\square\)

We now turn to an important notion for Markov processes in continuous time. If you are familiar with Markov chains in discrete time with a finite state space, you will be used to the idea that the dynamics of the chain is defined in terms of a matrix of transition probabilities. This matrix describes with what probability the chain moves from one state to another in one time step, and forms the basic ingredient in the analysis of the behavior of Markov chains. This idea does not make sense in continuous time, as a Markov process evolves continuously and not in individual steps. Nonetheless, there is an object that plays the analogous role in continuous time, called the generator of a Markov process. We will first describe the general notion, and then investigate the finite state space case as an example (in which case the generator can be interpreted as a matrix of transition rates rather than probabilities).

From now on, we will fix a Markov process with stationary measure $\mu$ and consider $\left\{P_{t}\right\}_{t \in \mathbb{R}_{+}}$as a semigroup of linear operators on $L^{2}(\mu)$.

Definition 2.10 (Generator). The generator $\mathscr{L}$ is defined as
$$
\mathscr{L} f:=\lim _{t \downarrow 0} \frac{P_{t} f-f}{t}
$$
for every $f \in L^{2}(\mu)$ for which the above limit exists in $L^{2}(\mu)$. The set of $f$ for which $\mathscr{L} f$ is defined is called the domain $\operatorname{Dom}(\mathscr{L})$ of the generator, and $\mathscr{L}$ defines a linear operator from $\operatorname{Dom}(\mathscr{L}) \subseteq L^{2}(\mu)$ to $L^{2}(\mu)$.

Remark 2.11 (Warning). For Markov processes whose sample paths are of pure jump type (i.e., piecewise constant as a function of time) it is often the case that $\operatorname{Dom}(\mathscr{L})=L^{2}(\mu)$. This is the simplest setting for the theory of Markov processes in continuous time, and here many computations can be done without any technicalities. On the other hand, for Markov processes with continuous sample paths (such as Brownian motion, for example), it is an unfortunate fact of life that $\operatorname{Dom}(\mathscr{L}) \subsetneq L^{2}(\mu)$. In this setting, a rigorous treatment of semigroups, generators, and domains requires functional analytic machinery that is not assumed as a prerequisite for this course. While we should therefore ideally restrict attention to the pure jump case, many important applications (for example, the proof of the Poincaré inequality for Gaussian variables) will require the use of continuous Markov processes.

Fortunately, it turns out that domain problems prove to be of a purely technical nature in all the applications that we will encounter: results that we will derive for the case $\operatorname{Dom}(\mathscr{L})=L^{2}(\mu)$ will be directly applicable even when this condition fails. While a rigorous proof would require to check carefully that no domain issues arise, addressing such issues would take significant time and does not provide much insight into the high-dimensional phenomena that are of interest in this course. As a compromise, we will therefore generally ignore domain problems and assume implicitly that $\operatorname{Dom}(\mathscr{L})=L^{2}(\mu)$ when deriving general results, while we will still apply these results in more general cases. The interested reader should be aware when a shortcut is being taken, and refer to the literature for a careful treatment of such technical issues.

How can one use the generator $\mathscr{L}$ ? We have defined the generator in terms of the semigroup; however, it is in fact possible to define the semigroup in terms of the generator, in analogy to the definition of a discrete Markov chain in terms of its transition probability matrix. To see this, note that
$$
\frac{d}{d t} P_{t} f=\lim _{\delta \downarrow 0} \frac{P_{t+\delta} f-P_{t} f}{\delta}=\lim _{\delta \downarrow 0} P_{t}\left(\frac{P_{\delta} f-f}{\delta}\right)=P_{t} \mathscr{L} f .
$$
Thus $P_{t}$ can be recovered as the solution of the Kolmogorov equation
$$
\frac{d}{d t} P_{t} f=P_{t} \mathscr{L} f, \quad P_{0} f=f .
$$
This computation could also have been performed in a different order:
$$
\frac{d}{d t} P_{t} f=\lim _{\delta \downarrow 0} \frac{P_{t+\delta} f-P_{t} f}{\delta}=\lim _{\delta \downarrow 0} \frac{P_{\delta} P_{t} f-P_{t} f}{\delta}=\mathscr{L} P_{t} f .
$$
Thus we have demonstrated a basic property: the generator and the semigroup commute, that is, $\mathscr{L} P_{t}=P_{t} \mathscr{L}$. [These statements are entirely clear when $\operatorname{Dom}(\mathscr{L})=L^{2}(\mu)$, and must be given a careful interpretation otherwise.]

Example 2.12 (Finite state space). Let $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$be a Markov process with values in a finite state space $X_{t} \in\{1, \ldots, d\}$. Such processes are typically described in terms of their transition rates $\lambda_{i j} \geq 0$ for $i \neq j$ :
$$
\mathbf{P}\left[X_{t+\delta}=j \mid X_{t}=i\right]=\lambda_{i j} \delta+o(\delta) \quad \text { for } i \neq j .
$$
Evidently, the transition rates $\lambda_{i j}$ describe the infinitesimal rate of growth of the probability of jumping from state $i$ to state $j$ (informally, if $X_{t}=i$, then the probability that $X_{t+d t}=j$ is $\lambda_{i j} d t$ ).

Let us organize the transition probabilities $q_{t, i j}=\mathbf{P}\left[X_{t}=j \mid X_{0}=i\right]$ and rates $\lambda_{i j}$ into matrices $Q_{t}=\left(q_{t, i j}\right)_{1 \leq i, j \leq d}$ and $\Lambda=\left(\lambda_{i j}\right)_{1 \leq i, j \leq d}$, respectively, where we define the diagonal entries of $\Lambda$ as $\lambda_{i i}=-\sum_{j \neq i} \lambda_{i j} \leq 0$. Then
$$
\lim _{t \downarrow 0} \frac{q_{t, i j}-q_{0, i j}}{t}=\lambda_{i j}
$$
for every $1 \leq i, j \leq d$ (the diagonal entries $\lambda_{i i}$ were chosen precisely to enforce the law of total probability $\sum_{j} q_{t, i j}=1$ ). In particular, we have
$$
\mathscr{L} f(i)=\lim _{t \downarrow 0} \sum_{j=1}^{d} f(j) \frac{q_{t, i j}-q_{0, i j}}{t}=\sum_{j=1}^{d} \lambda_{i j} f(j)=(\Lambda f)_{i},
$$
where we identify the function $f$ with the vector $(f(1), \ldots, f(d)) \in \mathbb{R}^{d}$. We therefore conclude that the generator of a Markov process in a finite state space corresponds precisely to the matrix of transition rates. The Kolmogorov equation now reduces to the matrix differential equation
$$
\frac{d}{d t} Q_{t}=Q_{t} \Lambda, \quad Q_{0}=I .
$$
This differential equation is the basic tool for computing probabilities of finite state space Markov processes. The solution is in fact easily obtained as
$$
Q_{t}=e^{t \Lambda},
$$
from which we readily see why $P_{t}$ and $\mathscr{L}$ must commute.
The above example provides some intuition for the notion of a generator. Further examples of Markov semigroups will be given in the next section.

Remark 2.13. In analogy with the above example, we can formally express the relation between the semigroup and generator of a Markov process as $P_{t}=$ $e^{t \mathscr{L}}$. This expression is readily made precise in the case $\operatorname{Dom}(\mathscr{L})=L^{2}(\mu)$ by interpreting $e^{t \mathscr{L}}$ as a power series. While this does not work in the case $\operatorname{Dom}(\mathscr{L}) \subsetneq L^{2}(\mu)$, the intuition extends also to this setting; however, in this case the meaning of the exponential function must be carefully defined.

We conclude this section by introducing one more fundamental idea in the theory of Markov processes. Recall that we have defined semigroup $P_{t}$ as a family of linear operators on $L^{2}(\mu)$. The latter is a Hilbert space, and we denote its inner product as $\langle f, g\rangle_{\mu}:=\mu(f g)$ (so that $\|f\|_{L^{2}(\mu)}^{2}=\langle f, f\rangle_{\mu}$ ).

Definition 2.14 (Reversibility). The Markov semigroup $P_{t}$ with stationary measure $\mu$ is called reversible if $\left\langle f, P_{t} g\right\rangle_{\mu}=\left\langle P_{t} f, g\right\rangle_{\mu}$ for every $f, g \in L^{2}(\mu)$.

Thus the Markov process is reversible if the operators $P_{t}$ are self-adjoint on $L^{2}(\mu)$. Equivalently, as $P_{t}=e^{t \mathscr{L}}$, the Markov process is reversible if its generator $\mathscr{L}$ is self-adjoint. The reversibility property has a probabilistic interpretation: if the Markov property is reversible, then (assuming $X_{0} \sim \mu$ )
$$
\begin{aligned}
\left\langle P_{t} f, g\right\rangle_{\mu} & =\left\langle f, P_{t} g\right\rangle_{\mu}=\mathbf{E}\left[f\left(X_{0}\right) \mathbf{E}\left[g\left(X_{t}\right) \mid X_{0}\right]\right] \\
& =\mathbf{E}\left[f\left(X_{0}\right) g\left(X_{t}\right)\right]=\mathbf{E}\left[\mathbf{E}\left[f\left(X_{0}\right) \mid X_{t}\right] g\left(X_{t}\right)\right]
\end{aligned}
$$
for every $f, g \in L^{2}(\mu)$, so that in particular
$$
P_{t} f(x):=\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}=x\right]=\mathbf{E}\left[f\left(X_{0}\right) \mid X_{t}=x\right] .
$$
This implies that when the Markov process $\left(X_{t}\right)_{t \in[0, a]}$ is viewed backwards in time $\left(X_{a-t}\right)_{t \in[0, a]}$, it has the same law: that is, the law of the Markov process is invariant under time reversal; hence the name reversibility.

We will see in the following section that reversible Markov processes are the most natural objects connected to Poincaré inequalities (and to other functional inequalities that we will encounter in later chapters). However, the notion of time reversal will not play any role in our proofs. Rather, for reasons that will become evident in the sequel, the self-adjointness of the generator $\mathscr{L}$ will allow us to obtain a very complete characterization of exponential convergence of the Markov semigroup to the stationary measure.

Example 2.15 (Finite state space continued). In the setting of Example 2.12, it is evident that the Markov process is reversible if and only if
$$
\sum_{i, j=1}^{d} \mu_{i} f_{i} \Lambda_{i j} g_{j}=\sum_{i, j=1}^{d} \mu_{j} g_{j} \Lambda_{j i} f_{i}
$$
for all $f, g \in \mathbb{R}^{d}$, or equivalently
$$
\mu_{i} \Lambda_{i j}=\mu_{j} \Lambda_{j i} \quad \text { for all } i, j \in\{1, \ldots, d\},
$$
where $\mu$ denotes the stationary measure of the Markov process. The latter condition is often called "detailed balance" in the physics literature.

\section*{Problems}
2.6 (Some elementary identities). Let $P_{t}$ be a Markov semigroup with generator $\mathscr{L}$ and stationary measure $\mu$. Prove the following elementary facts:
\begin{itemize}
\item[a.] Show that $\mu(\mathscr{L} f)=0$ for every $f \in \operatorname{Dom}(\mathscr{L})$.
\item[b.] If $\phi: \mathbb{R} \rightarrow \mathbb{R}$ is convex, then $P_{t} \phi(f) \geq \phi\left(P_{t} f\right)$ when $f, \phi(f) \in L^{2}(\mu)$.
\item[c.] If $\phi: \mathbb{R} \rightarrow \mathbb{R}$ is convex, then $\mathscr{L} \phi(f) \geq \phi^{\prime}(f) \mathscr{L} f$ when $f, \phi(f) \in \operatorname{Dom}(\mathscr{L})$.
\item[d.] Let $f \in \operatorname{Dom}(\mathscr{L})$. Show that the following process is a martingale:
\end{itemize}
$$
M_{t}^{f}:=f\left(X_{t}\right)-\int_{0}^{t} \mathscr{L} f\left(X_{s}\right) d s
$$

\subsection*{2.3 Poincaré inequalities}

Throughout this section, we fix a Markov semigroup $P_{t}$ with generator $\mathscr{L}$ and stationary measure $\mu$. As was discussed in the previous section, the stationary measure describes the "steady-state" behavior of the Markov process: that is, if $X_{0} \sim \mu$, then $X_{t} \sim \mu$ for all times $t$. It is natural to ask whether the Markov process will in fact eventually end up in its steady state even if it is not started there, but rather at some fixed initial condition $X_{0}=x$ : that is, is it true that
$$
\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}=x\right] \rightarrow \mu f \quad \text { as } t \rightarrow \infty ?
$$
If this is the case, the Markov process is said to be ergodic. There are various different notions of ergodicity in the theory of Markov processes; as we are working in $L^{2}(\mu)$, the following will be natural for our purposes.

Definition 2.16 (Ergodicity). The Markov semigroup is called ergodic if $P_{t} f \rightarrow \mu f$ in $L^{2}(\mu)$ as $t \rightarrow \infty$ for every $f \in L^{2}(\mu)$.

Recall that a Poincaré inequality for $\mu$ is, informally, of the form
$$
\text { " variance }(f) \lesssim \mathbf{E}\left[\|\operatorname{gradient}(f)\|^{2}\right] \text {. " }
$$
At first sight, such an inequality has nothing to do with Markov processes. Remarkably, however, the validity of a Poincaré inequality for $\mu$ turns out to be intimately related to the rate of convergence of an ergodic Markov process for which $\mu$ is the stationary distribution. Still informally, we have the following:

> A measure $\mu$ satisfies a Poincaré inequality for a certain notion of "gradient" if and only if an ergodic Markov semigroup associated to this "gradient" converges exponentially fast to $\mu$.

The following definition and result makes this principle precise.
Definition 2.17 (Dirichlet form). Given a Markov process with generator $\mathscr{L}$ and stationary measure $\mu$, the corresponding Dirichlet form is defined as
$$
\mathcal{E}(f, g)=-\langle f, \mathscr{L} g\rangle_{\mu} .
$$

Theorem 2.18 (Poincaré inequality). Let $P_{t}$ be reversible ergodic Markov semigroup with stationary measure $\mu$. The following are equivalent given $c \geq 0$ :
\begin{itemize}
\item[1.] $\operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f)$ for all $f$ (Poincaré inequality).
\item[2.] $\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)} \leq e^{-t / c}\|f-\mu f\|_{L^{2}(\mu)}$ for all $f, t$.
\item[3.] $\mathcal{E}\left(P_{t} f, P_{t} f\right) \leq e^{-2 t / c} \mathcal{E}(f, f)$ for all $f, t$.
\item[4.] For every $f$ there exists $\kappa(f)$ such that $\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)} \leq \kappa(f) e^{-t / c}$.
\item[5.] For every $f$ there exists $\kappa(f)$ such that $\mathcal{E}\left(P_{t} f, P_{t} f\right) \leq \kappa(f) e^{-2 t / c}$.
\end{itemize}

Remark 2.19. As will be seen in the proof of this Theorem, the implications $5 \Leftarrow 3 \Rightarrow 1 \Leftrightarrow 2 \Rightarrow 4$ remain valid even when $P_{t}$ is not reversible. The remaining implications $5 \Rightarrow 3,4 \Rightarrow 2$ and 2 ⇒ 3 require reversibility.

At this point, the interpretation of Theorem 2.18 is probably far from clear. There are several questions we must address:
\begin{itemize}
\item[-] Why do we call $\operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f)$ a Poincaré inequality? In what sense can $\mathcal{E}(f, f)$ be interpreted as an "expected square gradient" of $f$ ?
\item[-] Is there any relation between Theorem 2.18 and the discrete Poincaré inequalities that we already derived in section 2.1?
\item[-] Why should we expect any connection between Poincaré inequalities and Markov processes in the first place?
\end{itemize}
The quickest way to get a feeling for the first two questions is to consider some illuminating examples. To this end, we will devote the remainder of this section to developing two applications of Theorem 2.18. First, we will prove one of the most important examples of a Poincaré inequality, the Gaussian Poincaré inequality, using the machinery of Theorem 2.18. Along the way, we will introduce an important Markov process, the Ornstein-Uhlenbeck process, that will appear again in later chapters. Second, we will show that the tensorization inequality that we already proved in Theorem 2.3 is itself a special case of Theorem 2.18; this again requires the introduction of a suitable Markov process. Of course, this is not the easiest proof of the tensorization inequality, and it is not suggested that Theorem 2.18 should be used when an easier proof is available. Rather, this example highlights that Theorem 2.18 is not distinct from the inequalities that we developed in section 2.1, but rather provides a unified framework for all the Poincaré inequalities that we encounter.

The proof of Theorem 2.18 will be postponed to the next section. When we begin developing the proof, it will quickly become apparent why Poincaré inequalities are connected to Markov processes, and why $\operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f)$ is the "right" notion of a Poincaré inequality. The ideas used in the proof are of interest in their own right and can be used to prove other interesting results.

Remark 2.20. The properties 2-5 of Theorem 2.18 should all be viewed as different notions of exponential convergence of the Markov semigroup $P_{t}$ to the stationary measure $\mu$. Properties 2 and 4 measure directly the rate of convergence of $P_{t} f$ to $\mu f$ in $L^{2}(\mu)$ (cf. Definition 2.16). On the other hand, properties 3 and 5 measure the rate of convergence of the "gradient" of $P_{t} f$ to zero. As ergodicity implies that $P_{t} f(x)$ becomes insensitive to $x$ as $t \rightarrow \infty$ (that is, the Markov process "forgets" its initial condition), the latter is also a natural formulation of the ergodicity property. The properties 4 and 5 are often easier to prove than properties 2 and 3, as they only require control of the rate of convergence and not of the constant in the inequality.

Remark 2.21. Let $\mu$ be a measure for which we would like to prove a Poincaré inequality. In order to apply Theorem 2.18, we must construct a suitable Markov process for which $\mu$ is the stationary measure. There is not a unique way to do this: there are many different Markov processes that admit the same stationary measure $\mu$. However, each Markov process gives rise to a different Dirichlet form $\mathcal{E}(f, f)$, and thus to a Poincaré inequality for $\mu$ with respect to a
different notion of gradient! By choosing different Markov processes, Theorem 2.18 therefore provides us with a flexible mechanism to prove a whole family of different Poincaré inequalities for the same distribution $\mu$.

Conversely, Theorem 2.18 can be used in the opposite direction. Suppose that we are interested in ergodicity of a given Markov process with stationary measure $\mu$. If we can prove, by some means, that $\mu$ satisfies a Poincaré inequality with respect to the Dirichlet form induced by the given Markov process, then we have immediately established exponential convergence of the Markov process to its stationary measure. This is important in many applications, including nonequilibrium statistical mechanics and in the analysis of Markov Chain Monte Carlo algorithms for sampling from the stationary measure $\mu$.

We now turn to the examples announced above. We begin with an important inequality that has many applications: the Gaussian Poincaré inequality.

\subsection*{2.3.1 The Gaussian Poincaré inequality}

Our aim is to obtain a Poincaré inequality for the standard Gaussian measure $\mu=N(0,1)$ in one dimension (we can use tensorization to extend to higher dimensions). Of course, there is no unique Poincaré inequality: for example, the trivial Lemma 2.1 applies to the Gaussian distribution as it does to any other. However, we will see that for the Gaussian, we can obtain a nontrivial Poincaré inequality with respect to the classical calculus notion of gradient. This inequality is usually referred to as the Gaussian Poincaré inequality.

By Theorem 2.18, the key to obtaining a Poincaré inequality for $\mu$ with a specific notion of gradient is to construct a Markov process whose Dirichlet form corresponds to the desired notion of gradient and for which $\mu$ is the stationary distribution. For the Gaussian distribution, the appropriate Markov process is the Ornstein-Uhlenbeck process, which is one of the most important tools in the study of Gaussian distributions and which we will encounter again in later chapters. Given a standard Brownian motion $\left(W_{t}\right)_{t \in \mathbb{R}_{+}}$, the Ornstein-Uhlenbeck process can be defined as
$$
X_{t}=e^{-t} X_{0}+e^{-t} W_{e^{2 t}-1}, \quad X_{0} \Perp W .
$$
It is evident that if $X_{0} \sim N(0,1)$, then $X_{t} \sim N(0,1)$ for all $t \in \mathbb{R}_{+}$. Let us collect some basic properties of the Ornstein-Uhlenbeck process.

Lemma 2.22 (Ornstein-Uhlenbeck process). The process $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$defined above is a Markov process with semigroup
$$
P_{t} f(x)=\mathbf{E}\left[f\left(e^{-t} x+\sqrt{1-e^{-2 t}} \xi\right)\right], \quad \xi \sim N(0,1) .
$$
The process admits $\mu=N(0,1)$ as its stationary measure and is ergodic. Moreover, its generator and Dirichlet form are given by
$$
\mathscr{L} f(x)=-x f^{\prime}(x)+f^{\prime \prime}(x), \quad \mathcal{E}(f, g)=\left\langle f^{\prime}, g^{\prime}\right\rangle_{\mu} .
$$
In particular, the Ornstein-Uhlenbeck process is reversible.

Before we can prove this result, we need an elementary property of the Gaussian distribution: the Gaussian integration by parts formula.

Lemma 2.23 (Gaussian integration by parts). If $\xi \sim N(0,1)$, then
$$
\mathbf{E}[\xi f(\xi)]=\mathbf{E}\left[f^{\prime}(\xi)\right] .
$$
Proof. If $f$ is smooth with compact support, then we have
$$
\int_{-\infty}^{\infty} f^{\prime}(x) \frac{e^{-x^{2} / 2}}{\sqrt{2 \pi}} d x=-\int_{-\infty}^{\infty} f(x)\left(\frac{d}{d x} \frac{e^{-x^{2} / 2}}{\sqrt{2 \pi}}\right) d x
$$
by integration by parts, and the result follows readily. We can now extend to any $f$ with $\xi f(\xi), f^{\prime}(\xi) \in L^{1}(\mu)$ by a routine approximation argument. \(\square\)

Proof (Lemma 2.22). Let $s \leq t$. By the definition of $X_{t}$, we have
$$
\begin{aligned}
X_{t} & =e^{-(t-s)} X_{s}+e^{-t}\left(W_{e^{2 t}-1}-W_{e^{2 s}-1}\right) \\
& =e^{-(t-s)} X_{s}+\sqrt{1-e^{-2(t-s)}} \xi,
\end{aligned}
$$
where $\xi=\left(W_{e^{2 t}-1}-W_{e^{2 s}-1}\right) / \sqrt{e^{2 t}-e^{2 s}} \sim N(0,1)$ is independent of $\left\{X_{r}\right\}_{r \leq s}$. It follows immedately that we can write
$$
\mathbf{E}\left[f\left(X_{t}\right) \mid\left\{X_{r}\right\}_{r \leq s}\right]=P_{t-s} f\left(X_{s}\right),
$$
with $P_{t} f$ as defined in the statement of the Lemma. In particular, $\left(X_{t}\right)_{t \geq 0}$ satisfies the Markov property. Moreover, it is evident by inspection that $\mu=$ $N(0,1)$ is stationary and that the semigroup is ergodic.

With the semigroup in hand, we can now compute the generator and the Dirichlet form. To compute the generator, note that
$$
\begin{aligned}
\frac{d}{d t} P_{t} f(x) & =\mathbf{E}\left[f^{\prime}\left(e^{-t} x+\sqrt{1-e^{-2 t}} \xi\right)\left\{\frac{e^{-2 t}}{\sqrt{1-e^{-2 t}}} \xi-e^{-t} x\right\}\right] \\
& =\mathbf{E}\left[-e^{-t} x f^{\prime}\left(e^{-t} x+\sqrt{1-e^{-2 t}} \xi\right)+e^{-2 t} f^{\prime \prime}\left(e^{-t} x+\sqrt{1-e^{-2 t}} \xi\right)\right]
\end{aligned}
$$
where we have used Lemma 2.23 in the second line. We therefore have
$$
\frac{d}{d t} P_{t} f(x)=\left\{-x \frac{d}{d x}+\frac{d^{2}}{d x^{2}}\right\} P_{t} f(x) .
$$
Letting $t \downarrow 0$ yields the expression for $\mathscr{L}$ given in the statement of the Lemma. To compute the Dirichlet form, it suffices to note that
$$
\mathcal{E}(f, g)=-\langle f, \mathscr{L} g\rangle_{\mu}=\mathbf{E}\left[f(\xi)\left\{\xi g^{\prime}(\xi)-g^{\prime \prime}(\xi)\right\}\right]=\mathbf{E}\left[f^{\prime}(\xi) g^{\prime}(\xi)\right],
$$
where we have used Lemma 2.23 once more. Finally, $\langle f, \mathscr{L} g\rangle_{\mu}=\langle\mathscr{L} f, g\rangle_{\mu}$ as $\mathcal{E}(f, g)$ is symmetric, so the Ornstein-Uhlenbeck process is reversible. \(\square\)

Remark 2.24. Our definition of the Ornstein-Uhlenbeck process may seem a little mysterious. Perhaps a more intuitive definition of the Ornstein-Uhlenbeck process is as the solution of the stochastic differential equation
$$
d X_{t}=-X_{t} d t+\sqrt{2} d B_{t},
$$
where $\left(B_{t}\right)_{t \in \mathbb{R}_{+}}$is standard Brownian motion: that is, the Ornstein-Uhlenbeck process is obtained by subjecting a Brownian motion to linear forcing that keeps it from going off to infinity. While this approach is more insightful and is more readily generalized to other distributions, our elementary approach has the advantage that it avoids the use of stochastic calculus.

From Lemma 2.22, it follows immediately that
$$
\mathcal{E}(f, f)=\left\|f^{\prime}\right\|_{L^{2}(\mu)}^{2}=\mathbf{E}\left[\left\{f^{\prime}(\xi)\right\}^{2}\right], \quad \xi \sim N(0,1) .
$$
Thus the Dirichlet form for the Ornstein-Uhlenbeck process is precisely the expected square gradient for the classical calculus notion of gradient! Thus an inequality of the form $\operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f)$ is indeed a Poincaré inequality in the most classical sense. By Theorem 2.18, proving such an inequality is equivalent to proving exponential ergodicity of the Ornstein-Uhlenbeck process. With Lemma 2.22 in hand, this is a remarkably easy exercise.

Theorem 2.25. Let $\mu=N(0,1)$. Then $\operatorname{Var}_{\mu}[f] \leq\left\|f^{\prime}\right\|_{L^{2}(\mu)}^{2}$.
This is the Gaussian Poincaré inequality in one dimension.
Proof. It follows immediately from the expression for $P_{t} f$ in Lemma 2.22 that
$$
\frac{d}{d x} P_{t} f(x)=e^{-t} P_{t} f^{\prime}(x) .
$$
Thus
$$
\begin{aligned}
\mathcal{E}\left(P_{t} f, P_{t} f\right) & =\left\|\left(P_{t} f\right)^{\prime}\right\|_{L^{2}(\mu)}^{2}=e^{-2 t}\left\|P_{t} f^{\prime}\right\|_{L^{2}(\mu)}^{2} \\
& \leq e^{-2 t}\left\|f^{\prime}\right\|_{L^{2}(\mu)}^{2}=e^{-2 t} \mathcal{E}(f, f) .
\end{aligned}
$$
The result follows by the implication $3 \Rightarrow 1$ of Theorem 2.18. \(\square\)

Remark 2.26. Let us emphasize once more that there is nothing special about the Ornstein-Uhlenbeck process per se in the context of Theorem 2.18: there are many Markov processes for which $\mu=N(0,1)$ is stationary. Different Markov processes could be used to prove different Poincaré inequalities for the Gaussian distribution for different notions of gradient. What singles out the Ornstein-Uhlenbeck process is that its Dirichlet form $\mathcal{E}(f, f)=\left\|f^{\prime}\right\|_{L^{2}(\mu)}^{2}$ is precisely given in terms of the classical calculus notion of gradient, which provides a particularly useful tool in many applications.

Having proved the Gaussian Poincaré inequality in one dimension, we immediately obtain an $n$-dimensional inequality by tensorization. As this is a very useful inequality in applications, let us state it as a theorem. [We could also have proved this directly without tensorization using an $n$-dimensional Ornstein-Uhlenbeck process, but this does not add much additional insight.]

Corollary 2.27 (Gaussian Poincaré inequality). Let $X_{1}, \ldots, X_{n}$ be independent Gaussian random variables with zero mean and unit variance. Then
$$
\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\left\|\nabla f\left(X_{1}, \ldots, X_{n}\right)\right\|^{2}\right] .
$$

We now turn to our second example: we will show that the tensorization inequality of Theorem 2.3 is a special case of Theorem 2.18. Thus the connection between Poincaré inequalities and Markov semigroups captures in a unified framework all of the inequalities that we have seen so far.

\subsection*{2.3.2 Tensorization revisited}

Let $\mu=\mu_{1} \otimes \cdots \otimes \mu_{n}$ be any product measure. We aim to investigate the tensorization inequality of Theorem 2.3 from the viewpoint of Theorem 2.18. To this end, we begin by constructing a Markov process for which $\mu$ is the stationary measure and whose Dirichlet form corresponds to the right-hand side of the tensorization inequality.

Let $X_{t}=\left(X_{t}^{1}, \ldots, X_{t}^{n}\right)_{t \in \mathbb{R}_{+}}$be a random process constructed as follows. To each coordinate $i=1, \ldots, n$, we attach an independent Poisson process $N_{t}^{i}$ with unit rate. The Poisson process should be viewed as a random clock attached to each coordinate that "ticks" whenever $N_{t}^{i}$ jumps. The process $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$is now constructed by the following mechanism:
\begin{itemize}
\item[-] Draw $X_{0} \sim \mu$ independently from the Poisson process $N=\left(N^{1}, \ldots, N^{n}\right)$.
\item[-] Each time $N_{t}^{i}$ jumps for some $i$, replace the current value of $X_{t}^{i}$ by an independent sample from $\mu_{i}$ while keeping the remaining coordinates fixed.
\end{itemize}
As the Poisson process has independent increments, it is easily verified that $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$satisfies the Markov property and that $\mu$ is stationary.

Let us now compute the semigroup of $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$. By construction,
$$
\begin{aligned}
& P_{t} f(x)=\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}=x\right]= \\
& \quad \sum_{I \subseteq\{1, \ldots, n\}} \mathbf{P}\left[N_{t}^{i}>0 \text { for } i \in I, N_{t}^{i}=0 \text { for } i \notin I\right] \int f\left(x_{1}, \ldots, x_{n}\right) \prod_{i \in I} \mu_{i}\left(d x_{i}\right)= \\
& \sum_{I \subseteq\{1, \ldots, n\}}\left(1-e^{-t}\right)^{|I|} e^{-t(n-|I|)} \int f\left(x_{1}, \ldots, x_{n}\right) \prod_{i \in I} \mu_{i}\left(d x_{i}\right) .
\end{aligned}
$$
In particular, we can compute the generator as
$$
\mathscr{L} f=\lim _{t \downarrow 0} \frac{P_{t} f-f}{t}=-\sum_{i=1}^{n} \delta_{i} f,
$$
where we have introduced the notation
$$
\delta_{i} f(x):=f(x)-\int f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right) \mu_{i}(d z) .
$$
Finally, let us compute the Dirichlet form
$$
\mathcal{E}(f, g)=\sum_{i=1}^{n} \int f \delta_{i} g d \mu=\sum_{i=1}^{n} \int \delta_{i} f \delta_{i} g d \mu
$$
where we have used that $\int h \delta_{i} g d \mu=0$ if $h(x)$ does not depend on $x_{i}$. As $\mathcal{E}(f, g)$ is symmetric, it follows that our Markov process is reversible.

Now note that
$$
\mathcal{E}(f, f)=\sum_{i=1}^{n} \int\left(\delta_{i} f\right)^{2} d \mu=\sum_{i=1}^{n} \int \operatorname{Var}_{i} f d \mu
$$
Thus the tensorization inequality of Theorem 2.3 can be expressed as
$$
\operatorname{Var}_{\mu}[f] \leq \mathcal{E}(f, f),
$$
and we therefore conclude that tensorization is nothing but a special case of Theorem 2.18. In fact, given that we already proved the tensorization inequality, we could now invoke Theorem 2.18 to conclude immediately that our Markov process is exponentially ergodic in the sense that
$$
\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)} \leq e^{-t}\|f-\mu f\|_{L^{2}(\mu)} .
$$
Conversely, if we can give a direct proof of exponential ergodicity of our Markov process, then we obtain by Theorem 2.18 an alternative proof of the tensorization inequality. Let us provide such a proof for sake of illustration. From the explicit formula for $P_{t} f$ above, it follows that
$$
\delta_{i} P_{t} f=e^{-t} \sum_{I \nexists i}\left(1-e^{-t}\right)^{|I|} e^{-t(n-1-|I|)} \int \delta_{i} f\left(x_{1}, \ldots, x_{n}\right) \prod_{i \in I} \mu_{i}\left(d x_{i}\right) .
$$
Evidently each term in the sum has $L^{2}(\mu)$-norm at most $\left\|\delta_{i} f\right\|_{L^{2}(\mu)}$, so
$$
\mathcal{E}\left(P_{t} f, P_{t} f\right)=\sum_{i=1}^{n}\left\|\delta_{i} P_{t} f\right\|_{L^{2}(\mu)}^{2} \leq \kappa(f) e^{-2 t}
$$
for some $\kappa(f)<\infty$ for every $f \in L^{2}(\mu)$. The tensorization inequality of Theorem 2.3 therefore follows from the implication $5 \Rightarrow 1$ of Theorem 2.18.

Problems
2.7 (Carré du champ). We have interpreted the Dirichlet form $\mathcal{E}(f, f)$ as a general notion of "expected square gradient" that arises in the study of Poincaré inequalities. There is an analogous quantity $\Gamma(f, f)$ that plays the role of "square gradient" in this setting (without the expectation). In good probabilistic tradition, it is universally known by its French name carré du champ (literally, "square of the field"). The carré du champ is defined as
$$
\Gamma(f, g):=\frac{1}{2}\{\mathscr{L}(f g)-f \mathscr{L} g-g \mathscr{L} f\}
$$
in terms of the generator $\mathscr{L}$ of a Markov process with stationary measure $\mu$.
\begin{itemize}
\item[a.] Show that $\mathcal{E}(f, f)=\int \Gamma(f, f) d \mu$, and that $\mathcal{E}(f, g)=\int \Gamma(f, g) d \mu$ if the Markov process is in addition reversible.
\item[b.] Show that $\Gamma(f, f) \geq 0$, so it can indeed be interpreted as a square.
Hint: use $P_{t}\left(f^{2}\right) \geq\left(P_{t} f\right)^{2}$ and the definition of $\mathscr{L}$.
\item[c.] Prove the Cauchy-Schwarz inequality $\Gamma(f, g)^{2} \leq \Gamma(f, f) \Gamma(g, g)$.
Hint: use that $\Gamma(f+t g, f+t g) \geq 0$ for all $t \in \mathbb{R}$.
\item[d.] Compute the carré du champ in the various examples of Poincaré inequalities encountered in this chapter, and convince yourself that it should indeed be interpreted as the appropriate notion of "square gradient" in each case.
\end{itemize}
2.8 (Gaussian Poincaré inequality). The goal of this problem is to develop some simple consequences and insights for the Gaussian Poincaré inequality.
\begin{itemize}
\item[a.] Let $X_{1}, \ldots, X_{n}$ be i.i.d. standard Gaussians. Show that if $f$ is $L$-Lipschitz, that is, $|f(x)-f(y)| \leq L\|x-y\|$, then $\operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq L^{2}$.
\end{itemize}
Remark. The power of the above inequality is its dimension-free nature: it depends only on the degree of smoothness of $f$ and not on the dimension $n$.
\begin{itemize}
\item[b.] Let $X \sim N(0, \Sigma)$ be an $n$-dimensional centered Gaussian vector with arbitrary covariance matrix $\Sigma$. Prove the following useful identity:
$$
\operatorname{Var}\left[\max _{i=1, \ldots, n} X_{i}\right] \leq \max _{i=1, \ldots, n} \operatorname{Var}\left[X_{i}\right] .
$$
Hint: write $X=\Sigma^{1 / 2} Y$ where $Y_{1}, \ldots, Y_{n}$ are i.i.d. standard Gaussians.
\item[c.] By a miracle, it is possible to derive the Gaussian Poincaré inequality from the bounded difference inequality of Corollary 2.4. To this end, let $\varepsilon_{j i}$ be i.i.d. symmetric Bernoulli variables. By the central limit theorem,
$$
f\left(\frac{1}{\sqrt{k}} \sum_{i=1}^{k} \varepsilon_{1 i}, \ldots, \frac{1}{\sqrt{k}} \sum_{i=1}^{k} \varepsilon_{n i}\right) \Longrightarrow f\left(X_{1}, \ldots, X_{n}\right)
$$
in distribution as $k \rightarrow \infty$ when $f$ is a bounded continuous function and $X_{1}, \ldots, X_{n}$ are i.i.d. standard Gaussians. Apply the bounded difference inequality to the left-hand side and use Taylor expansion to provide an alternative proof the Gaussian Poincaré inequality of Corollary 2.27.
\end{itemize}

Remark. The central limit theorem proof of the Gaussian Poincaré inequality is very specific to the Gaussian distribution. While it works in this particular case, the proof we have given above using the Ornstein-Uhlenbeck semigroup is much more insightful and can be extended to other distributions (for example, to log-concave distributions as in Problem 2.13 below).
2.9 (Exponential distribution). Let $\mu(d x)=\mathbf{1}_{x \geq 0} e^{-x} d x$ be the one-sided exponential distribution. In this problem, we will derive two different (and not directly comparable) Poincaré inequalities for the distribution $\mu$.
\begin{itemize}
\item[a.] Show that
$$
\begin{gathered}
\operatorname{Var}_{\mu}[f] \leq 2 \mathbf{E}\left[\xi\left|f^{\prime}(\xi)\right|^{2}\right], \quad \xi \sim \mu . \\
\text { Hint: show that } \xi \sim\left(X^{2}+Y^{2}\right) / 2 \text { where } X, Y \text { are i.i.d. } N(0,1) .
\end{gathered}
$$
\item[b.] Show that
$$
\begin{gathered}
\operatorname{Var}_{\mu}[f] \leq 4 \mathbf{E}\left[\left|f^{\prime}(\xi)\right|^{2}\right], \quad \xi \sim \mu . \\
\text { Hint: use } \int_{0}^{\infty} g(x) e^{-x} d x=g(0)+\int_{0}^{\infty} g^{\prime}(x) e^{-x} d x \text { with } g=(f-f(0))^{2} .
\end{gathered}
$$
\end{itemize}
These two distinct Poincaré inequalities correspond to two distinct Markov processes. For the two Markov processes defined below, show that their Dirichlet forms do indeed yield the two distinct Poincaré inequalities above:
\begin{itemize}
\item[c.] The solution of the Cox-Ingersoll-Ross stochastic differential equation
$$
\begin{aligned}
& \qquad d X_{t}=2\left(1-X_{t}\right) d t+2 \sqrt{X_{t}} d B_{t}, \\
& \text { which is a Markov process on } \mathbb{R}_{+} \text {with generator } \\
& \qquad \mathscr{L} f(x)=2(1-x) f^{\prime}(x)+2 x f^{\prime \prime}(x) .
\end{aligned}
$$
\item[d.] The solution of the stochastic differential equation
$$
d X_{t}=-\operatorname{sign}\left(X_{t}\right) d t+\sqrt{2} d B_{t},
$$
which is a Markov process on $\mathbb{R}$ with generator
$$
\mathscr{L} f(x)=-\operatorname{sign}(x) f^{\prime}(x)+f^{\prime \prime}(x) .
$$
This process has the two-sided exponential measure $\mu(d x)=\frac{1}{2} e^{-|x|} d x$ as its stationary distribution, but the one-sided Poincaré inequality is easily deduced from it. Alternatively, one can obtain the one-sided inequality directly by considering the above stochastic differential equation with reflection at 0 (i.e., a Brownian motion with negative drift reflected at 0).
\end{itemize}

Remark. In Problem 2.12 below, we will encounter yet another distinct Poincaré inequality for the exponential distribution.
2.10 (Dependent random signs). Let $X_{1}, \ldots, X_{n}$ be random variables with values in \{-1, 1\} whose joint distribution is denoted by $\mu$. In this problem, we do not assume that $X_{1}, \ldots, X_{n}$ are independent. Thus we cannot use tensorization. Nonetheless, we expect that if $X_{1}, \ldots, X_{n}$ are "weakly dependent" then the concentration phenomenon should still arise. We are going to use Theorem 2.18 to develop a precise statement along these lines.

Define the influence coefficient of variable $j$ on variable $i$ as
$$
\begin{array}{r}
C_{i j}:=\max _{x \in\{-1,1\}^{n-2}} \mid \mathbf{P}\left[X_{i}=1 \mid X_{j}=1,\left\{X_{k}\right\}_{k \neq i, j}=x\right]- \\
\mathbf{P}\left[X_{i}=1 \mid X_{j}=-1,\left\{X_{k}\right\}_{k \neq i, j}=x\right] \mid
\end{array}
$$
for $i \neq j$, and let $C_{i i}=0$. If the random variables $X_{1}, \ldots, X_{n}$ are weakly dependent, then all the influences $C_{i j}$ should be small. The goal of this problem is to prove the following Poincaré inequality:
$$
\left(1-\|C\|_{\mathrm{sp}}\right) \operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\sum_{i=1}^{n} \operatorname{Var}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid\left\{X_{k}\right\}_{k \neq i}\right]\right],
$$
where $\|C\|_{\mathrm{sp}}$ denotes the spectral radius of the matrix $C$. If $X_{1}, \ldots, X_{n}$ are independent, then $C \equiv 0$ and this dependent Poincaré inequality reduces to the tensorization inequality for independent random variables.

The basic idea is to mimic the Markov process construction that we introduced above to prove tensorization. To this end, we attach to every coordinate $i=1, \ldots, n$ an independent Poisson process $N_{t}^{i}$ with unit rate. The random process $Z_{t}=\left(Z_{t}^{1}, \ldots, Z_{t}^{n}\right)_{t \in \mathbb{R}_{+}}$is now constructed as follows:
\begin{itemize}
\item[-] Draw $Z_{0} \sim \mu$ independently from the Poisson processes $N_{t}^{1}, \ldots, N_{t}^{n}$.
\item[-] Each time $N_{t}^{i}$ jumps for some $i$, replace the current value of $Z_{t}^{i}$ by an independent sample from $\mu_{i}\left(d x_{i} \mid Z_{t}\right)$ while keeping the remaining coordinates fixed, where $\mu_{i}\left(d x_{i} \mid x\right):=\mathbf{P}\left[X_{i} \in \cdot \mid\left\{X_{k}\right\}_{k \neq i}=\left\{x_{k}\right\}_{k \neq i}\right]$.
\end{itemize}
The process $Z_{t}$ is called a Gibbs sampler or Glauber dynamics for $\mu$.
\begin{itemize}
\item[a.] Show that $\left(Z_{t}\right)_{t \in \mathbb{R}_{+}}$is Markov and that $\mu$ is stationary.
\item[b.] Show that the generator of $Z_{t}$ is given by
$$
\mathscr{L} f=-\sum_{i=1}^{n} \delta_{i} f, \quad \delta_{i} f(x):=f(x)-\int f(x) \mu_{i}\left(d x_{i} \mid x\right),
$$
and that the Dirichlet form is given by
$$
\mathcal{E}(f, g)=\sum_{i=1}^{n} \int \delta_{i} f \delta_{i} g d \mu
$$
In particular, conclude that $\left(Z_{t}\right)_{t \in \mathbb{R}_{+}}$is reversible.
\end{itemize}

We are now going to show that the Markov semigroup is exponentially ergodic.
\begin{itemize}
\item[c.] Define the local oscillation
$$
\begin{array}{r}
\Delta_{i} f:=\max _{x \in\{-1,1\}^{n}} \mid f\left(x_{1}, \ldots, x_{i-1}, 1, x_{i+1}, \ldots, x_{n}\right)- \\
f\left(x_{1}, \ldots, x_{i-1},-1, x_{i+1}, \ldots, x_{n}\right) \mid .
\end{array}
$$
Show that for $i \neq j$
$$
\Delta_{j} \int f d \mu_{i} \leq \Delta_{j} f+\Delta_{i} f C_{i j}
$$
\item[d.] Deduce from the above inequality that for $m$ sufficiently large
$$
\Delta_{j}\left(f+\frac{t}{m} \mathscr{L} f\right) \leq\left(1-\frac{t}{m}\right) \Delta_{j} f+\frac{t}{m} \sum_{i=1}^{n} \Delta_{i} f C_{i j},
$$
or, in terms of the vector $\Delta f:=\left(\Delta_{1} f, \ldots, \Delta_{n} f\right)$ of local oscillations,
$$
\Delta(f+t \mathscr{L} f / m) \leq \Delta f\{I-t(I-C) / m\} .
$$
\item[e.] Show using the power series identity $e^{t \mathscr{L}}=\lim _{m \rightarrow \infty}(I+t \mathscr{L} / m)^{m}$ that
$$
\Delta P_{t} f \leq \Delta f e^{-t(I-C)} .
$$
\item[f.] Complete the proof of the Poincaré inequality (use Theorem 2.18, 5 ⇒ 1).
\end{itemize}

Remark. The dependent Poincaré inequality extends readily to non-binary random variables (i.e., not in $\{-1,1\}$ ), provided $C_{i j}$ are suitably redefined.

\subsection*{2.4 Variance identities and exponential ergodicity}

The goal of this section is to prove Theorem 2.18, which connects the Poincaré inequality to the exponential ergodicity of a Markov semigroup. At first sight, it is far from clear why Markov semigroups should even enter the picture: what is the relation between $\operatorname{Var}_{\mu}[f]$ and $\mathcal{E}(f, f)$ ? In fact, the connection between these quantities is almost trivial, as is shown in the following lemma. Once this connection has been realized, Theorem 2.18 loses most of its mystery.

Lemma 2.28. The following identity holds:
$$
\frac{d}{d t} \operatorname{Var}_{\mu}\left[P_{t} f\right]=-2 \mathcal{E}\left(P_{t} f, P_{t} f\right) .
$$

Proof. Since $\mu\left(P_{t} f\right)=\mu(f)$,
$$
\begin{aligned}
\frac{d}{d t} \operatorname{Var}_{\mu}\left[P_{t} f\right] & =\frac{d}{d t}\left\{\mu\left(\left(P_{t} f\right)^{2}\right)-\left(\mu P_{t} f\right)^{2}\right\} \\
& =\frac{d}{d t} \mu\left(\left(P_{t} f\right)^{2}\right) \\
& =\mu\left(2 P_{t} f \frac{d}{d t} P_{t} f\right) \\
& =\mu\left(2 P_{t} f \mathscr{L} P_{t} f\right),
\end{aligned}
$$
and the result follows from the definition of the Dirichlet form. \(\square\)

Simple as this result is, it yields many important consequences. Let us record two immediate observations for future reference.

Corollary 2.29. $\mathcal{E}(f, f) \geq 0$ for every $f$.
Proof. Immediate from Lemmas 2.9 and 2.28. \(\square\)

Corollary 2.30 (Integral representation of variance). Suppose that the Markov semigroup is ergodic. Then we have for every $f$
$$
\operatorname{Var}_{\mu}[f]=2 \int_{0}^{\infty} \mathcal{E}\left(P_{t} f, P_{t} f\right) d t
$$
Proof. Note that $P_{t} f \rightarrow \mu f$ implies $\operatorname{Var}_{\mu}\left[P_{t} f\right] \rightarrow \operatorname{Var}_{\mu}[\mu f]=0$. Thus
$$
\operatorname{Var}_{\mu}[f]=\operatorname{Var}_{\mu}\left[P_{0} f\right]-\lim _{t \rightarrow \infty} \operatorname{Var}_{\mu}\left[P_{t} f\right]=-\int_{0}^{\infty} \frac{d}{d t} \operatorname{Var}_{\mu}\left[P_{t} f\right] d t
$$
by the fundamental theorem of calculus. Now use Lemma 2.28. \(\square\)

Remark 2.31. Integral representations of the variance such as the expression in Corollary 2.30 can be very useful in different settings. We will encounter some alternative integral representations in the problems below.

We are now ready to prove the implications $5 \Leftarrow 3 \Rightarrow 1 \Leftrightarrow 2 \Rightarrow 4$ of Theorem 2.18 that do not require reversibility. In fact, given the observations made above, these implications are entirely elementary.

Proof (Theorem 2.18, Part I). The implications $2 \Rightarrow 4$ and $3 \Rightarrow 5$ are trivial. We proceed to consider the remaining implications.
\begin{itemize}
\item[-] 3 ⇒ 1: Assuming 3, we have by Corollary 2.30
$$
\operatorname{Var}_{\mu}[f] \leq 2 \mathcal{E}(f, f) \int_{0}^{\infty} e^{-2 t / c} d t=c \mathcal{E}(f, f)
$$
\end{itemize}
\begin{itemize}
\item[-] 1 ⇒ 2: Assuming 1, we have by Lemma 2.28
$$
\frac{d}{d t} \operatorname{Var}_{\mu}\left[P_{t} f\right] \leq-\frac{2}{c} \operatorname{Var}_{\mu}\left[P_{t} f\right],
$$
from which we obtain
$$
\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)}^{2}=\operatorname{Var}_{\mu}\left[P_{t} f\right] \leq e^{-2 t / c} \operatorname{Var}_{\mu}[f]=e^{-2 t / c}\|f-\mu f\|_{L^{2}(\mu)}^{2} .
$$
\item[-] 2 ⇒ 1: Assuming 2, we obtain using Lemma 2.28
$$
2 \mathcal{E}(f, f)=\lim _{t \downarrow 0} \frac{\operatorname{Var}_{\mu}[f]-\operatorname{Var}_{\mu}\left[P_{t} f\right]}{t} \geq \lim _{t \downarrow 0} \frac{1-e^{-2 t / c}}{t} \operatorname{Var}_{\mu}[f]=\frac{2}{c} \operatorname{Var}_{\mu}[f] .
$$
This completes the proof of the implications $5 \Leftarrow 3 \Rightarrow 1 \Leftrightarrow 2 \Rightarrow 4$. \(\square\)
It remains to prove the implications $2 \Rightarrow 3,5 \Rightarrow 3$, and $4 \Rightarrow 2$ of Theorem 2.18. These implications require reversibility, which we have not yet exploited. It turns out that reversibility implies a much finer property of the variance as a function of time than was obtained in Lemma 2.28. The appropriate property is contained in the following useful lemma.
Lemma 2.32. If the Markov semigroup $P_{t}$ is reversible, then the functions $t \mapsto \log \operatorname{Var}_{\mu}\left[P_{t} f\right]$ and $t \mapsto \log \mathcal{E}\left(P_{t} f, P_{t} f\right)$ are convex.
Proof. Since $\mathscr{L}$ is self-adjoint, we have
$$
\begin{aligned}
\frac{d}{d t} \mathcal{E}\left(P_{t} f, P_{t} f\right) & =-\frac{d}{d t}\left\langle P_{t} f, \mathscr{L} P_{t} f\right\rangle_{\mu} \\
& =-\left\langle\mathscr{L} P_{t} f, \mathscr{L} P_{t} f\right\rangle_{\mu}-\left\langle P_{t} f, \mathscr{L}^{2} P_{t} f\right\rangle_{\mu} \\
& =-2\left\|\mathscr{L} P_{t} f\right\|_{L^{2}(\mu)}^{2}
\end{aligned}
$$
A straightforward computation yields
$$
\begin{aligned}
\frac{d^{2}}{d t^{2}} \log \operatorname{Var}_{\mu}\left[P_{t} f\right] & =\frac{4\left\|\mathscr{L} P_{t} f\right\|_{L^{2}(\mu)}^{2}}{\operatorname{Var}_{\mu}\left[P_{t} f\right]}-\frac{4 \mathcal{E}\left(P_{t} f, P_{t} f\right)^{2}}{\operatorname{Var}_{\mu}\left[P_{t} f\right]^{2}} \\
& =\frac{4}{\operatorname{Var}_{\mu}\left[P_{t} f\right]^{2}}\left\{\operatorname{Var}_{\mu}\left[P_{t} f\right]\left\|\mathscr{L} P_{t} f\right\|_{L^{2}(\mu)}^{2}-\left\langle P_{t} f, \mathscr{L} P_{t} f\right\rangle_{\mu}^{2}\right\} .
\end{aligned}
$$
But note that as $P_{t} 1=1$, we have $\mathscr{L} 1=\frac{d}{d t} P_{t} 1=0$, so
$$
\left\langle P_{t} f, \mathscr{L} P_{t} f\right\rangle_{\mu}^{2}=\left\langle P_{t} f-\mu f, \mathscr{L} P_{t} f\right\rangle_{\mu}^{2} \leq \operatorname{Var}_{\mu}\left[P_{t} f\right]\left\|\mathscr{L} P_{t} f\right\|_{L^{2}(\mu)}^{2}
$$
by the Cauchy-Schwarz inequality. It follows that $\frac{d^{2}}{d t^{2}} \log \operatorname{Var}_{\mu}\left[P_{t}\right] \geq 0$, so that we have shown that the function $t \mapsto \log \operatorname{Var}_{\mu}\left[P_{t} f\right]$ is convex. The proof for $t \mapsto \log \mathcal{E}\left(P_{t} f, P_{t} f\right)$ is entirely analogous, once we observe that the Dirichlet form also satisfies the Cauchy-Schwarz inequality $\mathcal{E}(f, g)^{2} \leq \mathcal{E}(f, f) \mathcal{E}(g, g)$ (to prove this, use that $\mathcal{E}(f+t g, f+t g) \geq 0$ for all $t \in \mathbb{R}$ by Corollary 2.29). \(\square\)
\end{itemize}

We can now complete the proof of Theorem 2.18.
Proof (Theorem 2.18, Part II). We first prove $2 \Rightarrow 3$. By Lemma 2.32,
$$
t \mapsto \frac{d}{d t} \log \operatorname{Var}_{\mu}\left[P_{t} f\right]=-\frac{2 \mathcal{E}\left(P_{t} f, P_{t} f\right)}{\operatorname{Var}_{\mu}\left[P_{t} f\right]}
$$
is increasing. In particular, we have
$$
-\frac{2 \mathcal{E}\left(P_{t} f, P_{t} f\right)}{\operatorname{Var}_{\mu}\left[P_{t} f\right]} \geq-\frac{2 \mathcal{E}(f, f)}{\operatorname{Var}_{\mu}[f]} .
$$
Rearranging this inequality yields
$$
\frac{\mathcal{E}\left(P_{t} f, P_{t} f\right)}{\mathcal{E}(f, f)} \leq \frac{\operatorname{Var}_{\mu}\left[P_{t} f\right]}{\operatorname{Var}_{\mu}[f]}=\frac{\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)}^{2}}{\|f-\mu f\|_{L^{2}(\mu)}^{2}},
$$
and we have therefore established the implication 2 ⇒ 3.
It remains to prove $4 \Rightarrow 2$ and $5 \Rightarrow 3$. In fact, both these implications follow immediately from Lemma 2.32 by applying the following lemma to the convex functions $t \mapsto \log \left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)}^{2}$ and $t \mapsto \log \mathcal{E}\left(P_{t} f, P_{t} f\right)$. \(\square\)

Lemma 2.33. If the function $g: \mathbb{R}_{+} \rightarrow \mathbb{R}$ is convex and $g(t) \leq K-\alpha t$ for all $t \geq 0$, then in fact $g(t) \leq g(0)-\alpha t$ for all $t \geq 0$.

Proof. It suffices to show that the assumption implies that $g^{\prime}(t) \leq-\alpha$ for all $t \geq 0$. Suppose that this is not the case. Then there exists $s \geq 0$ such that $g^{\prime}(s)=-\beta>-\alpha$. As $g$ is convex, $g^{\prime}$ is increasing and thus $g^{\prime}(t) \geq-\beta$ for all $t \geq s$. In particular, it follows that $g(t) \geq g(s)-\beta t$ for all $t \geq s$. As $\beta<\alpha$, this contradicts the assumption that $g(t) \leq K-\alpha t$ for all $t \geq 0$. \(\square\)

Remark 2.34 (Finite state space and spectral gaps). While the elementary implications in Theorem 2.18 are entirely intuitive, the role of reversibility in the remaining implications may not be entirely obvious: indeed, Lemma 2.32, which containes the essence of the reversibility argument, appears as a bit of a miracle. The aim of this remark is to highlight a complementary viewpoint on Theorem 2.18 that sheds additional light on the interpretation of the Poincaré inequality and on the role of reversibility. While this viewpoint can be developed more generally, we restrict attention for simplicity to the setting of finite state Markov processes as in Examples 2.12 and 2.15 above.

Let $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$be a Markov process in a finite state space $X_{t} \in\{1, \ldots, d\}$. Denote by $\Lambda$ the transition rate matrix, by $\mu$ the stationary measure, and let us assume that the reversibility condition $\mu_{i} \Lambda_{i j}=\mu_{j} \Lambda_{j i}$ holds. For notational simplicity, we will implicitly identify functions and measures on $\{1, \ldots, d\}$ with vectors in $\mathbb{R}^{d}$ in the obvious fashion. Note that we can write
$$
\begin{aligned}
\mathcal{E}(f, g) & =-\sum_{i, j=1}^{d} \mu_{i} f_{i} \Lambda_{i j} g_{j}=\sum_{i, j=1}^{d} \mu_{i} f_{i} \Lambda_{i j}\left(g_{i}-g_{j}\right) \\
& =\frac{1}{2} \sum_{i, j=1}^{d} \mu_{i} \Lambda_{i j}\left(f_{i}-f_{j}\right)\left(g_{i}-g_{j}\right)
\end{aligned}
$$
where we have used $\sum_{j} \Lambda_{i j}=0$ in the second equality and that $\mu_{i} \Lambda_{i j}\left(g_{i}-g_{j}\right)$ is a skew-symmetric matrix in the third equality. In particular, we have
$$
\mathcal{E}(f, f)=\frac{1}{2} \sum_{i, j=1}^{d} \mu_{i} \Lambda_{i j}\left(f_{i}-f_{j}\right)^{2} .
$$
Again, $\mathcal{E}(f, f)$ can be naturally interpreted as an expected square gradient.
Let us now consider the Poincaré inequality from the point of view of linear algebra. As the matrix $\Lambda$ is self-adjoint with respect to the weighted inner product $\langle\cdot, \cdot\rangle_{\mu}$, it has real eigenvalues $\lambda_{1} \geq \lambda_{2} \geq \cdots \geq \lambda_{d}$ and associated eigenvectors $v_{1}, \ldots, v_{d}$. The property $\mathcal{E}(f, f)=-\langle f, A f\rangle_{\mu} \geq 0$ evidently implies that $\lambda_{1} \leq 0$, that is, all the eigenvalues of $\Lambda$ are nonpositive. Moreover, the property $\sum_{j} \Lambda_{i j}=0$ implies that $v_{1}=\mathbf{1}$ (the vector of ones) is an eigenvector with maximal eigenvalue $\lambda_{1}=0$. If $\mu f=\langle\mathbf{1}, f\rangle_{\mu}=0$, we have
$$
\mathcal{E}(f, f)=-\langle f, \Lambda f\rangle_{\mu} \geq-\lambda_{2}\langle f, f\rangle_{\mu}=\left(\lambda_{1}-\lambda_{2}\right) \operatorname{Var}_{\mu}[f],
$$
and this inequality is tight for $f=v_{2}$. Thus the best constant in the Poincaré inequality is the spectral gap $\lambda_{1}-\lambda_{2}$ of the generator $\Lambda$. For this reason, Poincaré inequalities are sometimes called spectral gap inequalities.

We can now also understand why the Poincaré inequality is so closely related to exponential convergence of the Markov semigroup. Indeed, expand any function $f$ in the eigenbasis of $\Lambda$ as $f=\sum_{i=1}^{d} a_{i} v_{i}$. Then
$$
P_{t} f=e^{t \Lambda} f=\sum_{i=1}^{d} e^{\lambda_{i} t} a_{i} v_{i} .
$$
As $\lambda_{1}=0$, we have
$$
\sup _{f} \frac{\left\|P_{t} f-\mu f\right\|_{L^{2}(\mu)}^{2}}{\|f-\mu f\|_{L^{2}(\mu)}^{2}}=\sup _{f} \frac{\sum_{i=2}^{d} e^{2 \lambda_{i} t} a_{i}^{2}}{\sum_{i=2}^{d} a_{i}^{2}}=e^{-2\left(\lambda_{1}-\lambda_{2}\right) t} .
$$
Thus the spectral gap $\lambda_{1}-\lambda_{2}$ controls precisely the exponential convergence rate of the semigroup. The various implications of Theorem 2.18 now become rather elementary from the linear algebra viewpoint. However, the fact that these equivalences can be proved hinges from the outset on the fact that $\Lambda$ admits a spectral decomposition into eigenvectors with real-valued eigenvalues. This explains why reversibility of the semigroup (that is, the self-adjointness of $\Lambda$ ) is essential to obtaining a complete set of equivalences in Theorem 2.18, despite that this fact was not entirely explicit in our general proof given above.

Problems
2.11 (Covariance identities). Let $P_{t}$ be a reversible ergodic Markov semigroup with stationary measure $\mu$. The goal of this problem is to prove useful integral representations of the covariance $\operatorname{Cov}_{\mu}(f, g):=\langle f-\mu f, g-\mu g\rangle_{\mu}$.
\begin{itemize}
\item[a.] Prove the following identity:
$$
\operatorname{Cov}_{\mu}(f, g)=2 \int_{0}^{\infty} \mathcal{E}\left(P_{t} f, P_{t} g\right) d t
$$
\item[b.] Prove the following identity:
$$
\operatorname{Cov}_{\mu}(f, g)=\int_{0}^{\infty} \mathcal{E}\left(f, P_{t} g\right) d t
$$
\item[c.] Let $X \sim N(0, \Sigma)$ be a centered Gaussian vector in $\mathbb{R}^{n}$ with covariance matrix $\Sigma$. Assume that that the entries are positively correlated, that is, $\Sigma_{i j} \geq 0$ for all $i, j$. Prove that this implies the following much stronger positive association property: for every pair of functions $f, g$ that are coordinatewise increasing, we have $\operatorname{Cov}(f(X), g(X)) \geq 0$.
Hint: write $X=\Sigma^{1 / 2} Y$ for $Y \sim N(0, I)$, and apply one of the above identities for the $n$-dimensional Ornstein-Uhlenbeck process (which is defined in the precisely the same manner as the one-dimensional Ornstein-Uhlenbeck process but using an $n$-dimensional Brownian motion).
\end{itemize}
2.12 (Local Poincaré inequalities I). We have seen that the validity of a Poincaré inequality for a given distribution $\mu$ is intimately connected with exponential ergodicity of Markov processes that admit $\mu$ as the stationary measure. In this problem, we will develop a method to deduce Poincaré inequalities for the distribution of the Markov process $X_{t}$ at a finite time $t$, rather than for the stationary distribution (which is obtained as $t \rightarrow \infty$ ). In most cases, the stationary case is more useful, as it is much easier to construct a Markov process that admits a given measure $\mu$ as its stationary measure than to construct a Markov process that has distribution $\mu$ at a finite time. Nonetheless, there are several situations in which such local Poincaré inequalities are useful. In the following problem, we will see that this viewpoint provides significant insight even on the stationary case.

Let $P_{t}$ be a Markov semigroup with generator $\mathscr{L}$. For the purposes of this problem, we do not assume the existence of a stationary measure.
\begin{itemize}
\item[a.] Prove the following variance identity:
$$
P_{t}\left(f^{2}\right)-\left(P_{t} f\right)^{2}=2 \int_{0}^{t} P_{t-s} \Gamma\left(P_{s} f, P_{s} f\right) d s
$$
where we recall the definition of the carré du champ (Problem 2.7)
\end{itemize}
$$
\Gamma(f, g):=\frac{1}{2}\{\mathscr{L}(f g)-f \mathscr{L} g-g \mathscr{L} f\} .
$$
Hint: apply the fundamental theorem of calculus to $P_{t-s}\left(\left(P_{s} f\right)^{2}\right)$.
\begin{itemize}
\item[b.] Suppose that we can prove an identity of the form
$$
\Gamma\left(P_{s} f, P_{s} f\right) \leq \alpha(s) P_{s} \Gamma(f, f)
$$
for some function $\alpha: \mathbb{R}_{+} \rightarrow \mathbb{R}_{+}$. Conclude that
$$
P_{t}\left(f^{2}\right)-\left(P_{t} f\right)^{2} \leq c(t) P_{t} \Gamma(f, f), \quad c(t)=\int_{0}^{t} 2 \alpha(s) d s
$$
Such an inequality is called a local Poincaré inequality.
\item[c.] Let $\left(W_{t}\right)_{t \in \mathbb{R}_{+}}$be standard Brownian motion. Brownian motion is itself a Markov process. Compute an explicit expression for its semigroup and generator (in analogy with Lemma 2.22), and show that in this case
$$
\Gamma\left(P_{t} f, P_{t} f\right) \leq P_{t} \Gamma(f, f) .
$$
Show that the local Poincaré inequality consequently provides a alternative proof of the Gaussian Poincaré inequality using Brownian motion.
\item[d.] The present approach provides a convenient method to derive Poincaré inequalities for infinitely divisible distributions (this part requires some familiarity with Lévy processes). Let $\nu$ be a positive measure on $\mathbb{R}$ such that $\int_{\mathbb{R}}(1 \wedge|x|) \nu(d x)<\infty$, and let $X$ be an infinitely divisible random variable whose characteristic function has the Lévy-Khintchin representation $\mathbf{E}\left[e^{i u x}\right]=\exp \left\{\int\left(e^{i u z}-1\right) \nu(d z)\right\}$. Then $X \sim X_{1}$, where $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$is the Lévy process with Lévy measure $\nu$. The latter is Markov with generator
$$
\mathscr{L} f(x)=\int D_{y} f(x) \nu(d y), \quad D_{y} f(x):=f(x+y)-f(x) .
$$
Use the above machinery to prove the following Poincaré inequality:
$$
\operatorname{Var}[f(X)] \leq \mathbf{E}\left[\int\left(D_{y} f(X)\right)^{2} \nu(d y)\right] .
$$
In particular, deduce Poincaré inequalities for the Poisson distribution and for the one-sided exponential distribution (the latter being distinct from both Poincaré inequalities in Problem 2.9 above).
\end{itemize}
2.13 (Local Poincaré inequalities II). The approach of Problem 2.12 makes it possible to obtain Poincaré inequalities using Markov processes that do not admit a stationary measure. However, even for ergodic Markov processes, it can be useful to develop a Poincaré inequality for the stationary measure $\mu$ by letting $t \rightarrow \infty$ in a local Poincaré inequality. The reason for this is the following result that will be proved in this problem.

Theorem 2.35 (Local Poincaré inequality). The following are equivalent:
\begin{itemize}
\item[1.] $c \Gamma_{2}(f, f) \geq \Gamma(f, f)$ for all $f$ (Bakry-Émery criterion).
\item[2.] $\Gamma\left(P_{t} f, P_{t} f\right) \leq e^{-2 t / c} P_{t} \Gamma(f, f)$ for all $f, t$ (local ergodicity).
\item[3.] $P_{t}\left(f^{2}\right)-\left(P_{t} f\right)^{2} \leq c\left(1-e^{-2 t / c}\right) P_{t} \Gamma(f, f)$ for all $f, t$ (local Poincaré).
\end{itemize}
Here we defined
$$
\Gamma_{2}(f, g):=\frac{1}{2}\{\mathscr{L} \Gamma(f, g)-\Gamma(f, \mathscr{L} g)-\Gamma(\mathscr{L} f, g)\} .
$$
This is called the iterated carré du champ or $\Gamma_{2}$-operator.
Why is this result useful? Suppose that $P_{t}$ is an ergodic Markov semigroup with stationary measure $\mu$. To prove a Poincaré inequality using Theorem 2.18, we had to be able to prove exponential ergodicity of the semigroup. This is typically a nontrivial matter: one cannot readily read off exponential ergodicity from the expression for the generator $\mathscr{L}$, for example. In contrast, the first property of Theorem 2.35 is an algebraic identity
$$
c \Gamma_{2}(f, f) \geq \Gamma(f, f)
$$
that can be verified readily from the expression for $\mathscr{L}$. On the other hand, if this identity is valid, letting $t \rightarrow \infty$ in property 3 of Theorem 2.35 yields
$$
\operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f)
$$
(cf. Problem 2.7). Thus the local approach provides us with an algebraic criterion for the validity of a Poincaré inequality. This can be extremely useful, as we will see below. However, the Bakry-Émery criterion is strictly stronger than the validity of a Poincaré inequality for the stationary measure $\mu$.

Let us begin by proving the various implications of Theorem 2.35
\begin{itemize}
\item[a.] Prove $2 \Rightarrow 3$. Hint: this follows easily as in Problem 2.12.
\item[b.] Prove $1 \Rightarrow 2$. Hint: $\frac{d}{d s} P_{t-s} \Gamma\left(P_{s} f, P_{s} f\right)$.
\item[c.] Prove $3 \Rightarrow 1$. Hint: $\lim _{t \downarrow 0} t^{-2}\left\{P_{t}\left(f^{2}\right)-\left(P_{t} f\right)^{2}-c\left(1-e^{-2 t / c}\right) P_{t} \Gamma(f, f)\right\}$.
\end{itemize}
We now demonstrate the power of Theorem 2.35 in an important example.
\begin{itemize}
\item[d.] Let $\mu$ be a probability measure on $\mathbb{R}^{n}$ with density $\mu(d x)=e^{-W(x)} d x$ where $W$ is a smooth convex function. Such distributions are called log-concave. Note that is $X \sim \mu$, then $X_{1}, \ldots, X_{n}$ are not independent. Nonetheless, we have the following result: if $W$ is $\rho$-uniformly convex, that is,
$$
\sum_{i, j=1}^{n} v_{i} v_{j} \frac{\partial^{2} W(x)}{\partial x_{i} \partial x_{j}} \geq \rho \sum_{i=1}^{n} v_{i}^{2} \quad \text { for all } v \in \mathbb{R}^{n},
$$
then we have the dimension-free Poincaré inequality
\end{itemize}
$$
\operatorname{Var}_{\mu}[f] \leq \frac{1}{\rho} \int\|\nabla f\|^{2} d \mu
$$
To prove it, we note that $\mu$ is the stationary measure of the Langevin stochastic differential equation ( $B$ is $n$-dimensional Brownian motion)
$$
d X_{t}=-\nabla W\left(X_{t}\right) d t+\sqrt{2} d B_{t},
$$
which is a Markov process with generator
$$
\mathscr{L} f(x)=-\sum_{i=1}^{n} \frac{\partial W(x)}{\partial x_{i}} \frac{\partial f(x)}{\partial x_{i}}+\sum_{i=1}^{n} \frac{\partial^{2} f(x)}{\partial x_{i}^{2}} .
$$
Prove the log-concave Poincaré inequality using the Bakry-Émery criterion.
Remark. We have shown that $\rho$-uniformly log-concave measures admit a dimension-free Poincaré inequality with constant $\rho^{-1}$. This says nothing about general case where $\rho$ may be zero. One of the deepest open problems in the theory of Poincaré inequalities is to understand the situation for general logconcave measures. It has been conjectured by Kannan, Lovász and Simonovits that if $\mu$ is a log-concave measure on $\mathbb{R}^{n}$ with zero mean and identity covariance matrix, then $\operatorname{Var}_{\mu}[f] \leq C \int\|\nabla f\|^{2} d \mu$ for a universal constant $C$ (independent of the dimension!) To date, there is little progress in this direction.

\section*{Notes}
§2.1. The tensorization property of the variance is classical. It is sometimes called the Efron-Stein inequality after [58], where it was used to investigate Tukey's jackknife estimator. The importance of tensorization as a fundamental principle was emphasized by Ledoux [82]. The random matrix example was taken from [25]. Problems 2.4 and 2.5 are from [26] and [82], respectively. Much of what is known on superconcentration can be found in [37].
§2.2. The text [86] gives an introduction to Markov processes in continuous time. A comprehensive treatment of Markov semigroups and their connections with functional inequalities is given in [10].
§2.3 and §2.4. The treatment of Poincaré inequalities given here follows [10], as do many of the problems. Problem 2.9 is inspired by [20], and Problem 2.10 is taken from [151]. The application of local Poincaré inequalities to infinitely divisible distributions in Problem 2.12 is inspired by [31]. See [30, 6] for more on the conjecture of Kannan, Lovász and Simonovits for log-concave measures.

\title{
Subgaussian concentration and log-Sobolev inequalities
}

In Chapter 2 we investigated the simplest form of the concentration phenomenon: the variance of a function $f\left(X_{1}, \ldots, X_{n}\right)$ of independent (or weakly dependent) random variables is small if the "gradient" of $f$ is small. This is indeed an embodiment of the concentration phenomenon as it was informally presented in Chapter 1: the variance measures the size of the fluctuations of the random variable $f\left(X_{1}, \ldots, X_{n}\right)$, while the gradient measures the sensitivity of $f(x)$ to its coordinates $x_{i}$. While variance bounds can be extremely useful and are of interest in their own right, it is often important in applications to have sharper control on the distribution of the fluctuations.

What type of refined behavior can we expect? Let us recall our original motivating example where $f\left(X_{1}, \ldots, X_{n}\right)=\frac{1}{n} \sum_{k=1}^{n} X_{k}$ is a linear function. By the weak law of large numbers, we expect that the fluctuations are of order
$$
f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \sim \sigma / \sqrt{n},
$$
which is indeed captured correctly by the variance bounds developed in the previous chapter. In this case, however, the central limit theorem provides us with much sharper information: it controls not only the size of the fluctuations, but also the distribution of the fluctuations
$$
f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \approx N\left(0, \sigma^{2} / n\right) .
$$
In particular, we might expect that
$$
\mathbf{P}\left[\left|f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)\right| \geq t\right] \lesssim e^{-n t^{2} / 2 \sigma^{2}},
$$
as would be true if the fluctuations were in fact Gaussian (we will show this below). Such a Gaussian tail inequality provides much more precise control of the fluctuations than a bound on the variance. This will be important, for example, in understanding the behavior of suprema later on in the course.

As in the previous chapter, it turns out that the above idea is not restricted to linear functions, but is in fact a manifestation of a general phenomenon: it is
often possible to obtain Gaussian tail bounds on the fluctuations of nonlinear functions $f$ provided that their "gradient" is small in a suitable sense. In this chapter, we begin the investigation of such concentration inequalities.

\subsection*{3.1 Subgaussian variables and Chernoff bounds}

Before we can prove any concentration inequalities, we must first consider how one might go about proving that a random variable satisfies a Gaussian tail bound. Most tail bounds in probability theory are proved using some form of Markov's inequality. For example, if we have a bound on the variance as in the previous chapter, we immediately obtain a tail bound of the form
$$
\mathbf{P}[|X-\mathbf{E}[X]| \geq t] \leq \frac{\operatorname{Var}[X]}{t^{2}} .
$$
However, this bound only decays as $t^{-2}$, and we cannot obtain Gaussian tail bounds from Poincaré inequalities in this manner. To obtain Gaussian tail bounds, we must use Markov's inequality in a more sophisticated manner. The basic method is known as the Chernoff bound.

Lemma 3.1 (Chernoff bound). Define the log-moment generating function $\psi$ of a random variable $X$ and its Legendre dual $\psi^{*}$ as
$$
\psi(\lambda):=\log \mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right], \quad \psi^{*}(t)=\sup _{\lambda \geq 0}\{\lambda t-\psi(\lambda)\} .
$$
Then $\mathbf{P}[X-\mathbf{E} X \geq t] \leq e^{-\psi^{*}(t)}$ for all $t \geq 0$.
Proof. The idea is strikingly simple: we simply exponentiate inside the probability before applying Markov's inequality. For any $\lambda \geq 0$, we have
$$
\mathbf{P}[X-\mathbf{E} X \geq t]=\mathbf{P}\left[e^{\lambda(X-\mathbf{E} X)} \geq e^{\lambda t}\right] \leq e^{-\lambda t} \mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right]=e^{-\{\lambda t-\psi(\lambda)\}}
$$
using Markov's inequality and that $x \mapsto e^{\lambda x}$ is increasing. As the left-hand side does not depend on the choice of $\lambda \geq 0$, we can optimize the right-hand side over $\lambda$ to obtain the statement of the lemma. \(\square\)

Remark 3.2. Note that the Chernoff bound only gives the upper tail, that is, the probability $\mathbf{P}[X \geq \mathbf{E} X+t]$ that the random variable $X$ exceeds its mean $\mathbf{E} X$ by a fixed amount. However, we can obtain an inequality for the lower tail by applying the Chernoff bound to the random variable $-X$, as
$$
\mathbf{P}[X \leq \mathbf{E} X-t]=\mathbf{P}[-X \geq \mathbf{E}[-X]+t] .
$$
In particular, given an upper and lower tail bound, we can obtain a bound on the magnitude of the fluctuations using the union bound
$$
\begin{aligned}
\mathbf{P}[|X-\mathbf{E} X| \geq t] & =\mathbf{P}[X \geq \mathbf{E} X+t \text { or } X \leq \mathbf{E} X-t] \\
& \leq \mathbf{P}[X \geq \mathbf{E} X+t]+\mathbf{P}[-X \geq \mathbf{E}[-X]+t] .
\end{aligned}
$$
In many cases, proving an upper tail bound will immediately imply a lower tail bound and a two-sided bound in this manner. On the other hand, sometimes upper or lower tail bounds will be proved under assumptions that are not invariant under negation. For example, if we prove an upper tail bound for convex functions $f(X)$, this does not automatically imply a lower tail bound as $-f(X)$ is concave and not convex; in such cases, a lower tail bound must be proved separately. One should therefore be careful when interpreting tail bounds to check separately the validity of upper and lower tail bounds.

Remark 3.3. The utility of the Chernoff bound is by no means restricted to proving Gaussian tails as we will do below. One can obtain many different tail behaviors in this manner. However, the method clearly only works if $\psi(\lambda)$ is finite at least for $\lambda$ in a neighborhood of 0. Therefore, to apply the Chernoff bound, the random variable $X$ should have at least exponential tails. For random variables with heavier tails an alternative method is needed, for example, one could take powers rather than exponentials in Markov's inequality:
$$
\mathbf{P}[X-\mathbf{E} X \geq t] \leq \inf _{p \in \mathbb{N}} \frac{\mathbf{E}\left[(X-\mathbf{E} X)_{+}^{p}\right]}{t^{p}} .
$$
In fact, even when the Chernoff bound is applicable, it is not difficult to show that this moment bound is at least as good as the Chernoff bound.

Why are Chernoff bounds so useful? There are some simple examples, such as the case of sums of random variables, where the Chernoff bound proves to be easy to manipulate (we will exploit this in the next section). However, the real power of the Chernoff bound is that the log-moment generating function $\lambda \mapsto \psi(\lambda)$ is a continuous object, and can therefore be investigated using calculus. We will repeatedly exploit this approach in the sequel.

To show how the Chernoff bound can give rise to Gaussian tail bounds, let us first consider the case of an actual Gaussian random variable.

Example 3.4. Let $X \sim N\left(\mu, \sigma^{2}\right)$. Then $\mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right]=e^{\lambda^{2} \sigma^{2} / 2}$, so
$$
\psi(\lambda)=\frac{\lambda^{2} \sigma^{2}}{2}, \quad \psi^{*}(t)=\frac{t^{2}}{2 \sigma^{2}} .
$$
In particular, we have $\mathbf{P}[X-\mathbf{E} X \geq t] \leq e^{-t^{2} / 2 \sigma^{2}}$.
Observe that in order to get the tail bound in Example 3.4, the fact that $X$ is Gaussian was not actually important: it would suffice to assume that the log-moment generating function is bounded from above by that of a Gaussian $\psi(\lambda) \leq \lambda^{2} \sigma^{2} / 2$. Random variables that satisfy this condition play a central role in the investigation of Gaussian tail bounds.

Definition 3.5 (Subgaussian random variables). A random variable is called $\sigma^{2}$-subgaussian if its log-moment generating function satisfies $\psi(\lambda) \leq$ $\lambda^{2} \sigma^{2} / 2$ for all $\lambda \in \mathbb{R}$ (and the constant $\sigma^{2}$ is called the variance proxy).

Note that if $\psi(\lambda)$ is the log-moment generating function of a random variable $X$, then $\psi(-\lambda)$ is the log-moment generating function of the random variable $-X$. For a $\sigma^{2}$-subgaussian random variable $X$, we can therefore apply the Chernoff bound to both the upper and lower tails to obtain
$$
\mathbf{P}[X \geq \mathbf{E} X+t] \leq e^{-t^{2} / 2 \sigma^{2}}, \quad \mathbf{P}[X \leq \mathbf{E} X-t] \leq e^{-t^{2} / 2 \sigma^{2}} .
$$
As moment generating functions will prove to be much easier to manipulate than the tail probabilities themselves, we will almost always study Gaussian tail behavior of random variables in terms of the subgaussian property. Fortunately, it turns out that little is lost in making this simplification: any random variable that satisfies Gaussian tail bounds must necessarily be subgaussian (albeit for a slightly larger variance proxy), cf. Problem 3.1 below.

So far, the only examples of subgaussian random variables that we have encountered are Gaussians, which is not terribly interesting. One of the most basic results on subgaussian random variables is that every bounded random variable is subgaussian. This statement is made precise by Hoeffding's lemma, which could be viewed as a far-reaching generalization of the trivial Lemma 2.1. Even in this simple setting, the proof provides a nontrivial illustration of the important role of calculus in bounding moment generating functions.

Lemma 3.6 (Hoeffding lemma). Let $a \leq X \leq b$ a.s. for some $a, b \in \mathbb{R}$. Then $\mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] \leq e^{\lambda^{2}(b-a)^{2} / 8}$, i.e., $X$ is $(b-a)^{2} / 4$-subgaussian.

Proof. We can assume without loss of generality that $\mathbf{E} X=0$. In this case we have $\psi(\lambda)=\log \mathbf{E}\left[e^{\lambda X}\right]$, and we can readily compute
$$
\psi^{\prime}(\lambda)=\frac{\mathbf{E}\left[X e^{\lambda X}\right]}{\mathbf{E}\left[e^{\lambda X}\right]}, \quad \psi^{\prime \prime}(\lambda)=\frac{\mathbf{E}\left[X^{2} e^{\lambda X}\right]}{\mathbf{E}\left[e^{\lambda X}\right]}-\left[\frac{\mathbf{E}\left[X e^{\lambda X}\right]}{\mathbf{E}\left[e^{\lambda X}\right]}\right]^{2} .
$$
Thus $\psi^{\prime \prime}(\lambda)$ can be interpreted as the variance of the random variable $X$ under the twisted probability measure $d \mathbf{Q}=\frac{e^{\lambda X}}{\mathbf{E}\left[e^{\lambda X}\right]} d \mathbf{P}$. But then Lemma 2.1 yields $\psi^{\prime \prime}(\lambda) \leq(b-a)^{2} / 4$, and the fundamental theorem of calculus yields
$$
\psi(\lambda)=\int_{0}^{\lambda} \int_{0}^{\mu} \psi^{\prime \prime}(\rho) d \rho d \mu \leq \frac{\lambda^{2}(b-a)^{2}}{8}
$$
using $\psi(0)=\log 1=0$ and $\psi^{\prime}(0)=\mathbf{E} X=0$. \(\square\)

\section*{Problems}
3.1 (Subgaussian variables). There are several different notions of random variables with a Gaussian tail that are all essentially equivalent up to constants. The aim of this problem is to obtain some insight into these notions.
\begin{itemize}
\item[a.] As a warmup exercise, show that if $X$ is $\sigma^{2}$-subgaussian, then $\operatorname{Var}[X] \leq \sigma^{2}$.
\item[b.] Show that for any increasing and differentiable function $\Phi$
$$
\mathbf{E}[\Phi(|X|)]=\Phi(0)+\int_{0}^{\infty} \Phi^{\prime}(t) \mathbf{P}[|X| \geq t] d t
$$
This elementary identity will be needed below.
\end{itemize}

In the following, we will assume for simplicity that $\mathbf{E} X=0$. We now prove that the following three properties are equivalent for suitable constants $\sigma, b, c$ : (1) $X$ is $\sigma^{2}$-subgaussian; (2) $\mathbf{P}[|X| \geq t] \leq 2 e^{-b t^{2}}$; and (3) $\mathbf{E}\left[e^{c X^{2}}\right] \leq 2$.
\begin{itemize}
\item[c.] Show that if $X$ is $\sigma^{2}$-subgaussian, then $\mathbf{P}[|X| \geq t] \leq 2 e^{-t^{2} / 2 \sigma^{2}}$.
\item[d.] Show that if $\mathbf{P}[|X| \geq t] \leq 2 e^{-t^{2} / 2 \sigma^{2}}$, then $\mathbf{E}\left[e^{X^{2} / 6 \sigma^{2}}\right] \leq 2$. Hint: use part b.
\item[e.] Show that if $\mathbf{E}\left[e^{X^{2} / 6 \sigma^{2}}\right] \leq 2$, then $X$ is $18 \sigma^{2}$-subgaussian. Hint: for large values of $\lambda$, use Young's inequality $|\lambda X| \leq \frac{a \lambda^{2}}{2}+\frac{X^{2}}{2 a}$ for a suitable choice of $a$; for small values of $\lambda$, use Young's inequality together with $\mathbf{E}\left[e^{\lambda X}\right] \leq 1+\frac{\lambda^{2}}{2} \mathbf{E}\left[X^{2} e^{|\lambda X|}\right]$ by Taylor's theorem.
\end{itemize}

In addition, the subgaussian property of $X$ is equivalent to the fact that the moments of $X$ scale as is the case for the Gaussian distribution.
\begin{itemize}
\item[f.] Show that if $X$ is $\sigma^{2}$-subgaussian, then $\mathbf{E}\left[X^{2 q}\right] \leq\left(4 \sigma^{2}\right)^{q} q!$ for all $q \in \mathbb{N}$. Hint: use part b.
\item[g.] Show that if $\mathbf{E}\left[X^{2 q}\right] \leq\left(4 \sigma^{2}\right)^{q} q!$ for all $q \in \mathbb{N}$, then $\mathbf{E}\left[e^{X^{2} / 8 \sigma^{2}}\right] \leq 2$. Hint: expand in a power series.
\end{itemize}

Note: the numerical constants in this problem are not intended to be sharp.
3.2 (Tightness of Hoeffding's lemma). Show that the bound of Hoeffding's lemma is the best possible by considering $\mathbf{P}[X=a]=\mathbf{P}[X=b]=\frac{1}{2}$.
3.3 (Chernoff bound vs. moments). Show that for $t \geq 0$
$$
\mathbf{P}[X-\mathbf{E} X \geq t] \leq \inf _{p \geq 0} \frac{\mathbf{E}\left[(X-\mathbf{E} X)_{+}^{p}\right]}{t^{p}} \leq \inf _{\lambda \geq 0} e^{-\lambda t} \mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] .
$$
Thus the moment bound of Remark 3.3 is at least as good as the Chernoff bound. However, the former is much harder to use than the latter.
Hint: use $\mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] \geq \mathbf{E}\left[\mathbf{1}_{X-\mathbf{E} X>0} e^{\lambda(X-\mathbf{E} X)}\right]$ and expand in a power series.
3.4 (Chernoff bound exercises). Compute the explicit form of the Chernoff bound for Poisson and Bernoulli random variables.
3.5 (Maxima of subgaussian variables). Let $X_{1}, X_{2}, \ldots$ be (not necessarily independent) $\sigma^{2}$-subgaussian random variables. Show that
$$
\mathbf{P}\left[\max _{i \leq n}\left\{X_{i}-\mathbf{E} X_{i}\right\} \geq(1+\varepsilon) \sigma \sqrt{2 \log n}\right] \xrightarrow{n \rightarrow \infty} 0 \quad \text { for all } \varepsilon>0 .
$$
Hint: use the union bound
$$
\mathbf{P}[X \vee Y \geq t]=\mathbf{P}[X \geq t \text { or } Y \geq t] \leq \mathbf{P}[X \geq t]+\mathbf{P}[Y \geq t] .
$$
This problem shows that the maximum $\max _{i \leq n}\left\{X_{i}-\mathbf{E} X_{i}\right\}$ of $\sigma^{2}$-subgaussian random variables is at most of order $\sigma \sqrt{2 \log n}$. This is the simplest example of the crucial role played by tail bounds in estimating the size of maxima of random variables. The second part of this course will be entirely devoted to the investigation of such problems (using much deeper ideas).

\subsection*{3.2 The martingale method}

Let $X_{1}, \ldots, X_{n}$ be independent random variables. In the previous chapter, we showed that the variance of $f\left(X_{1}, \ldots, X_{n}\right)$ can be bounded in many cases by a "square gradient" of the function $f$. The aim of this chapter is to obtain a much stronger type of result: we would like to show that $f\left(X_{1}, \ldots, X_{n}\right)$ is subgaussian with variance proxy controlled by a "square gradient" of $f$.

A key idea developed in the previous chapter was to use tensorization to reduce the problem to the one-dimensional case. With the tensorization inequality in hand, we could even apply a trivial bound such as Lemma 2.1 to obtain a nontrivial variance inequality in terms of bounded differences. Our first instinct in the present setting is therefore to prove a tensorization inequality for the subgaussian property, which could then be combined with Hoeffding's Lemma 3.6 (which plays the analogous role in the present setting to the trivial Lemma 2.1 for the variance) in order to obtain a concentration inequality in terms of bounded differences. Unfortunately, it turns out that unlike in the case of the variance, the subgaussian property does not tensorize in a natural manner, and thus we cannot directly implement this program. One of the most important ideas that will be developed in the following sections is that the proof of subgaussian inequalities can be reduced to a strengthened form of Poincaré inequalities, called log-Sobolev inequalities, that do tensorize exactly in the same manner as the variance. This will provide us with a very powerful tool to prove subgaussian concentration.

There is, however, a more elementary approach that should be attempted before we begin introducing new ideas. Even though the subgaussian property does not tensorize in the same manner as the variance, we can still repeat some of the steps in the proof of the tensorization Theorem 2.3 in the subgaussian setting. Recall that the main idea of the proof of Theorem 2.3 is to write
$$
f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)=\sum_{k=1}^{n} \Delta_{k},
$$
where
$$
\Delta_{k}=\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k}\right]-\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right]
$$
are martingale differences. The following simple result, which exploits the nice behavior of the exponential of a sum, could be viewed as a sort of poor man's tensorization property for sums of martingale increments. By working directly with the martingale increments, we will be able to derive a first concentration inequality. This approach is commonly known as the martingale method.

Lemma 3.7 (Azuma). Let $\left\{\mathcal{F}_{k}\right\}_{k \leq n}$ be any filtration, and let $\Delta_{1}, \ldots, \Delta_{n}$ be random variables that satisfy the following properties for $k=1, \ldots, n$ :
\begin{itemize}
\item[1.] Martingale difference property: $\Delta_{k}$ is $\mathcal{F}_{k}$-measurable and $\mathbf{E}\left[\Delta_{k} \mid \mathcal{F}_{k-1}\right]=0$.
\item[2.] Conditional subgaussian property: $\mathbf{E}\left[e^{\lambda \Delta_{k}} \mid \mathcal{F}_{k-1}\right] \leq e^{\lambda^{2} \sigma_{k}^{2} / 2}$ a.s.
\end{itemize}
Then the sum $\sum_{k=1}^{n} \Delta_{k}$ is subgaussian with variance proxy $\sum_{k=1}^{n} \sigma_{k}^{2}$.
Proof. For any $1 \leq k \leq n$, we can compute
$$
\mathbf{E}\left[e^{\lambda \sum_{i=1}^{k} \Delta_{i}}\right]=\mathbf{E}\left[e^{\lambda \sum_{i=1}^{k-1} \Delta_{i}} \mathbf{E}\left[e^{\lambda \Delta_{k}} \mid \mathcal{F}_{k-1}\right]\right] \leq e^{\lambda^{2} \sigma_{k}^{2} / 2} \mathbf{E}\left[e^{\lambda \sum_{i=1}^{k-1} \Delta_{i}}\right] .
$$
It follows by induction that $\mathbf{E}\left[e^{\lambda \sum_{i=1}^{n} \Delta_{i}}\right] \leq e^{\lambda^{2} \sum_{i=1}^{n} \sigma_{i}^{2} / 2}$. \(\square\)

Remark 3.8. While we did not explicitly use the martingale difference property in the proof, $\mathbf{E}\left[e^{\lambda \Delta_{k}} \mid \mathcal{F}_{k-1}\right] \leq e^{\lambda^{2} \sigma_{k}^{2} / 2}$ can in fact only hold if $\mathbf{E}\left[\Delta_{k} \mid \mathcal{F}_{k-1}\right]=0$ (consider $\left(\mathbf{E}\left[e^{\lambda \Delta_{k}} \mid \mathcal{F}_{k-1}\right]-1\right) / \lambda$ as $\lambda \downarrow 0$ ). In general, the conditional subgaussian property of $X$ given $\mathcal{F}$ should read $\mathbf{E}\left[e^{\lambda(X-\mathbf{E}[X \mid \mathcal{F}])} \mid \mathcal{F}\right] \leq e^{\lambda^{2} \sigma^{2} / 2}$ a.s.

In combination with Hoeffding's Lemma 3.6, we now obtain a classical result on the tail behavior of sums of martingale differences.

Corollary 3.9 (Azuma-Hoeffding inequality). Let $\left\{\mathcal{F}_{k}\right\}_{k \leq n}$ be any filtration, and let $\Delta_{k}, A_{k}, B_{k}$ satisfy the following properties for $k=1, \ldots, n$ :
\begin{itemize}
\item[1.] Martingale difference property: $\Delta_{k}$ is $\mathcal{F}_{k}$-measurable and $\mathbf{E}\left[\Delta_{k} \mid \mathcal{F}_{k-1}\right]=0$.
\item[2.] Predictable bounds: $A_{k}, B_{k}$ are $\mathcal{F}_{k-1}$-measurable and $A_{k} \leq \Delta_{k} \leq B_{k}$ a.s.
\end{itemize}
Then $\sum_{k=1}^{n} \Delta_{k}$ is subgaussian with variance proxy $\frac{1}{4} \sum_{k=1}^{n}\left\|B_{k}-A_{k}\right\|_{\infty}^{2}$. In particular, we obtain for every $t \geq 0$ the tail bound
$$
\mathbf{P}\left[\sum_{k=1}^{n} \Delta_{k} \geq t\right] \leq \exp \left(-\frac{2 t^{2}}{\sum_{k=1}^{n}\left\|B_{k}-A_{k}\right\|_{\infty}^{2}}\right) .
$$
Proof. Applying Hoeffding's Lemma 3.6 to $\Delta_{k}$ conditionally on $\mathcal{F}_{k-1}$ implies $\mathbf{E}\left[e^{\lambda \Delta_{k}} \mid \mathcal{F}_{k-1}\right] \leq e^{\lambda^{2}\left(B_{k}-A_{k}\right)^{2} / 8}$. The result now follows from Lemma 3.7. \(\square\)

Example 3.10. The Azuma-Hoeffding inequality is often applied in the following setting. Let $X_{1}, \ldots, X_{n}$ be independent random variables such that $a \leq X_{i} \leq b$ for all $i$. Applying Corollary 3.9 with $\Delta_{k}=\left(X_{k}-\mathbf{E} X_{k}\right) / n$ yields
$$
\mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n}\left\{X_{i}-\mathbf{E} X_{i}\right\} \geq t\right] \leq e^{-2 n t^{2} /(b-a)^{2}} .
$$
By the central limit theorem, this bound is of the correct order both in terms of the size of the sum and its Gaussian tail behavior. However, just as for the case of the variance (see the discussion in section 2.1), this bound can be pessimistic in that it does not capture any information on the distribution of the variables $X_{i}$ : in particular, the variance proxy $(b-a)^{2} / 4$ may be much larger than the actual variance of the random variables $X_{i}$. Much of the effort in developing concentration inequalities is to obtain bounds in terms of "good" variance proxies for the purposes of the application at hand.

We motivated the development of tail bounds for martingale differences as a partial replacement of the tensorization inequality for the variance. Let us therefore return to the case of functions $f\left(X_{1}, \ldots, X_{n}\right)$ of independent random variables $X_{1}, \ldots, X_{n}$. Using the Azuma-Hoeffding inequality, we readily obtain our first and simplest subgaussian concentration inequality. Recall that
$$
\begin{aligned}
& D_{i} f(x):= \\
& \quad \sup _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right)-\inf _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right)
\end{aligned}
$$
are the discrete derivatives defined in section 2.1.
Theorem 3.11 (McDiarmid). For $X_{1}, \ldots, X_{n}$ independent, $f\left(X_{1}, \ldots, X_{n}\right)$ is subgaussian with variance proxy $\frac{1}{4} \sum_{k=1}^{n}\left\|D_{k} f\right\|_{\infty}^{2}$. In particular,
$$
\mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq e^{-2 t^{2} / \sum_{k=1}^{n}\left\|D_{k} f\right\|_{\infty}^{2}} .
$$
Proof. As in the proof of the tensorization Theorem 2.3, we write
$$
f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)=\sum_{k=1}^{n} \Delta_{k},
$$
where
$$
\Delta_{k}=\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k}\right]-\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right]
$$
are martingale differences. Note that $A_{k} \leq \Delta_{k} \leq B_{k}$ with
$$
\begin{aligned}
A_{k} & =\mathbf{E}\left[\inf _{z} f\left(X_{1}, \ldots, X_{k-1}, z, X_{k+1}, \ldots, X_{n}\right)-f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right], \\
B_{k} & =\mathbf{E}\left[\sup _{z} f\left(X_{1}, \ldots, X_{k-1}, z, X_{k+1}, \ldots, X_{n}\right)-f\left(X_{1}, \ldots, X_{n}\right) \mid X_{1}, \ldots, X_{k-1}\right]
\end{aligned}
$$
where we have used the independence of $X_{k}$ and $X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}$. The result now follows immediately from the Azuma-Hoeffding inequality of Corollary 3.9 once we note that $\left|B_{k}-A_{k}\right| \leq\left\|D_{k} f\right\|_{\infty}$. \(\square\)

McDiarmid's inequality should be viewed as a subgaussian form of the bounded difference inequality of Corollary 2.4. In Corollary 2.4, the variance is controlled by the expectation of the "square gradient" of the function $f$. In contrast, McDiarmid's inequality yields the stronger subgaussian property, but here the variance proxy is controlled by a uniform upper bound on the "square gradient" rather than its expectation. Of course, it makes sense that a stronger property requires a stronger assumption. We will repeatedly encounter this idea in the setting of concentration inequalities: typically the expectation of the "square gradient" controls the variance, while a uniform bound on the "square gradient" controls the subgaussian variance proxy.

However, from this viewpoint, the result of Theorem 3.11 is not satisfactory: as the appropriate notion of "square gradient" in the bounded difference inequality is $\sum_{k=1}^{n}\left|D_{k} f\right|^{2}$, we would expect a variance proxy of order $\left\|\sum_{k=1}^{n}\left|D_{k} f\right|^{2}\right\|_{\infty}$; however, Theorem 3.11 only yields control in terms of the larger quantity $\sum_{k=1}^{n}\left\|D_{k} f\right\|_{\infty}^{2}$. The former would constitute a crucial improvement over the latter in many situations (for example, in the setting of the random matrix Example 2.5). Unfortunately, the martingale method is far too crude to capture this idea. In the sequel, we will develop new techniques for proving subgaussian concentration inequalities that will make it possible to prove much more refined bounds in many settings.

\section*{Problems}
3.6 (Bin packing). For the bin packing Problem 2.3, show that the variance bound $\operatorname{Var}\left[B_{n}\right] \leq n / 4$ can be strengthened to a Gaussian tail bound
$$
\mathbf{P}\left[\left|B_{n}-\mathbf{E} B_{n}\right| \geq t\right] \leq 2 e^{-2 t^{2} / n} .
$$
In view of Problem 2.3, this bound has the correct order.
3.7 (Rademacher processes). Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be independent symmetric Bernoulli random variables $\mathbf{P}\left[\varepsilon_{i}= \pm 1\right]=\frac{1}{2}$, and let $T \subseteq \mathbb{R}^{n}$. Define
$$
Z=\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k} .
$$
In Problem 2.2, we showed that
$$
\operatorname{Var}[Z] \leq 4 \sup _{t \in T} \sum_{k=1}^{n} t_{k}^{2} .
$$
Show that McDiarmid's inequality can give, at best, a bound of the form
$$
\mathbf{P}[|Z-\mathbf{E} Z| \geq t] \leq 2 e^{-t^{2} / 2 \sigma^{2}} \quad \text { with } \quad \sigma^{2}=\sum_{k=1}^{n} \sup _{t \in T} t_{k}^{2} .
$$
Show by means of an example that the variance proxy in McDiarmid's inequality can exhibit a vastly incorrect scaling as a function of dimension $n$.
3.8 (Empirical frequencies). Let $X_{1}, \ldots, X_{n}$ be i.i.d. random variables with any distribution $\mu$ on a measurable space $E$, and let $\mathcal{C}$ be a countable class of measurable subsets of $E$. By the law of large numbers,
$$
\frac{\#\left\{k \in\{1, \ldots, n\}: X_{k} \in C\right\}}{n} \approx \mu(C)
$$
when $n$ is large. In order to analyze empirical risk minimization methods in machine learning, it is important to control the deviation between the true probability $\mu(C)$ and its empirical average uniformly over the class $\mathcal{C}$. In particular, one would like to guarantee that the uniform deviation
$$
Z_{n}=\sup _{C \in \mathcal{C}}\left|\frac{\#\left\{k \in\{1, \ldots, n\}: X_{k} \in C\right\}}{n}-\mu(C)\right|
$$
does not exceeed a certain level with high probability. As a starting point towards proving such a result, show that for every $n \geq 1$ and $t \geq 0$
$$
\mathbf{P}\left[Z_{n} \geq \mathbf{E} Z_{n}+t\right] \leq e^{-2 n t^{2}} .
$$
To obtain a bound on $\mathbf{P}\left[Z_{n} \geq t\right]$, it therefore remains to control $\mathbf{E} Z_{n}$ (the techniques for this will be developed in the second part of the course).
3.9 (Sums in Hilbert space). Let $X_{1}, \ldots, X_{n}$ be independent random variables with zero mean in a Hilbert space, and suppose that $\left\|X_{k}\right\| \leq C$ a.s. for every $k$. Let us prove a sort of Hilbert-valued analogue of Example 3.10.
\begin{itemize}
\item[a.] Show that for all $t \geq 0$
$$
\mathbf{P}\left[\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\| \geq \mathbf{E}\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\|+t\right] \leq e^{-n t^{2} / 2 C^{2}} .
$$
\item[b.] Show that
$$
\mathbf{E}\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\| \leq C n^{-1 / 2} .
$$
\item[c.] Conclude that for all $t \geq C n^{-1 / 2}$
$$
\mathbf{P}\left[\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\| \geq t\right] \leq e^{-n t^{2} / 8 C^{2}} .
$$
\item[d.] Finally, argue that for all $t \geq 0$
$$
\mathbf{P}\left[\left\|\frac{1}{n} \sum_{k=1}^{n} X_{k}\right\| \geq t\right] \leq 2 e^{-n t^{2} / 8 C^{2}} .
$$
\end{itemize}
3.10 (Random graphs). An Erdős-Rényi random graph $G(n, p)$ is a graph on $n$ vertices such that for every pair of vertices $v, v^{\prime}$ there is an edge between them with probability $p$, independently of the other edges. A coloring of the graph is the assignment of a color to each vertex such that every pair of vertices connected by an edge have a distinct color. The chromatic number $\chi$ is the minimal number of colors needed to color the graph. Show that
$$
\mathbf{P}[|\chi-\mathbf{E} \chi| \geq t \sqrt{n}] \leq 2 e^{-t^{2}} .
$$
It can be shown that the chromatic number satisfies $\mathbf{E} \chi \sim n / 2 \log _{b} n$ as $n \rightarrow$ $\infty$, where $b=1 /(1-p)$. We therefore see that the fluctuations of the chromatic number are of much smaller order than its magnitude.
3.11 (A generalization of Azuma-Hoeffding). Consider the same setting as in Corollary 3.9. The Azuma-Hoeffding inequality provides a Gaussian tail bound in the case that $\left|B_{k}-A_{k}\right|$ is uniformly bounded, but this may not always hold in practice. Prove the following general form of the Azuma-Hoeffding inequality that does not require boundedness of the increments:
$$
\mathbf{P}\left[\sum_{k=1}^{n} \Delta_{k} \geq t \text { and } \sum_{k=1}^{n}\left(B_{k}-A_{k}\right)^{2} \leq c^{2}\right] \leq e^{-2 t^{2} / c^{2}} .
$$
Hint: consider $\lambda \sum_{k=1}^{n} \Delta_{k}-\frac{\lambda^{2}}{8} \sum_{k=1}^{n}\left(B_{k}-A_{k}\right)^{2}$.

\subsection*{3.3 The entropy method}

The martingale method developed in the previous section has many useful applications. Nonetheless, as was explained above, the inequalities derived from this approach are often unsatisfactory in high dimension. In essence, the fundamental problem is that the subgaussian property does not tensorize naturally, and the martingale method can only partially address this issue. In order to obtain sharper results, we must confront the tensorization problem directly. In this section, we will introduce a powerful method to do just that. The key idea is to introduce an alternative formulation of the subgaussian property that behaves naturally under tensorization.

Recall that a random variable $X$ is subgaussian if its log-moment generating function satisfies $\psi(\lambda):=\log \mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] \lesssim \lambda^{2}$. We have already seen the importance of using calculus to bound moment generating functions in the proof of Hoeffding's Lemma 3.6: the idea used there is that if $\frac{d^{2}}{d \lambda^{2}} \psi(\lambda) \lesssim 1$, then the subgaussian property is obtained by integrating twice. The idea behind the following result is very similar: as the subgaussian property is equivalent to $\lambda^{-1} \psi(\lambda) \lesssim \lambda$, it suffices to show that $\frac{d}{d \lambda} \lambda^{-1} \psi(\lambda) \lesssim 1$.

Definition 3.12. The entropy of a nonnegative random variable $Z$ is
$$
\operatorname{Ent}[Z]:=\mathbf{E}[Z \log Z]-\mathbf{E}[Z] \log \mathbf{E}[Z] .
$$

Lemma 3.13 (Herbst). Suppose that
$$
\operatorname{Ent}\left[e^{\lambda X}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \mathbf{E}\left[e^{\lambda X}\right] \quad \text { for all } \lambda \geq 0 .
$$
Then
$$
\psi(\lambda):=\log \mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \quad \text { for all } \lambda \geq 0 .
$$
Proof. As $\psi(\lambda)=\log \mathbf{E}\left[e^{\lambda X}\right]-\lambda \mathbf{E} X$, we have
$$
\frac{d}{d \lambda} \frac{\psi(\lambda)}{\lambda}=\frac{1}{\lambda} \frac{\mathbf{E}\left[X e^{\lambda X}\right]}{\mathbf{E}\left[e^{\lambda X}\right]}-\frac{1}{\lambda^{2}} \log \mathbf{E}\left[e^{\lambda X}\right]=\frac{1}{\lambda^{2}} \frac{\operatorname{Ent}\left[e^{\lambda X}\right]}{\mathbf{E}\left[e^{\lambda X}\right]} .
$$
Thus the assumption of the lemma yields
$$
\frac{\psi(\lambda)}{\lambda}=\int_{0}^{\lambda} \frac{1}{u^{2}} \frac{\operatorname{Ent}\left[e^{u X}\right]}{\mathbf{E}\left[e^{u X}\right]} d u \leq \frac{\lambda \sigma^{2}}{2}
$$
using the fundamental theorem of calculus and $\lim _{\lambda \downarrow 0} \lambda^{-1} \psi(\lambda)=0$. \(\square\)

As an immediate consequence, we see that if a random variable $X$ satisfies
$$
\operatorname{Ent}\left[e^{\lambda X}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \mathbf{E}\left[e^{\lambda X}\right] \quad \text { for all } \lambda \in \mathbb{R},
$$
then $X$ is $\sigma^{2}$-subgaussian. Thus we have a sufficient condition for the subgaussian property in terms of entropy. In fact, up to a constant factor, the converse is also true: if $X$ is $\frac{\sigma^{2}}{4}$-subgaussian, then the assumption of Lemma 3.13 holds (Problem 3.12). We may therefore view the above entropy inequality as an alternative formulation of the subgaussian property of a random variable $X$.

It may not be immediately evident what we have accomplished. Indeed, we have obtained yet another formulation of the subgaussian property, which may appear at first sight no more useful than any other (and perhaps somewhat less intuitive than most). However, the formulation in terms of entropy proves to be a very powerful idea. For example, we will presently show that entropy obeys an exact analogue of the tensorization property of the variance, from which its utility in high dimension will be immediately obvious. In fact, it turns out that entropy behaves in many ways like the variance. Once we are comfortable with this idea, it will become evident that several other notions from Chapter 2 extend naturally to the subgaussian setting.

To formulate the tensorization inequality, let $X_{1}, \ldots, X_{n}$ be independent random variables. For each function $f\left(x_{1}, \ldots, x_{n}\right)$, we define the function
$$
\operatorname{Ent}_{i} f\left(x_{1}, \ldots, x_{n}\right):=\operatorname{Ent}\left[f\left(x_{1}, \ldots, x_{i-1}, X_{i}, x_{i+1}, \ldots, x_{n}\right)\right] .
$$
That is, $\operatorname{Ent}_{i} f(x)$ is the entropy of $f\left(X_{1}, \ldots, X_{n}\right)$ with respect to the variable $X_{i}$ only, the remaining variables being kept fixed.

Theorem 3.14 (Tensorization of entropy). We have
$$
\operatorname{Ent}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\sum_{i=1}^{n} \operatorname{Ent}_{i} f\left(X_{1}, \ldots, X_{n}\right)\right]
$$
whenever $X_{1}, \ldots, X_{n}$ are independent.
To prove Theorem 3.14 we will need a fundamental result that can be viewed as an analogue of Hölder's inequality for entropy.

Lemma 3.15 (Variational formula for entropy). We have
$$
\operatorname{Ent}[Z]=\sup \left\{\mathbf{E}[Z X]: X \text { is a random variable satisfying } \mathbf{E}\left[e^{X}\right]=1\right\} .
$$
Proof. Let $\mathbf{E}\left[e^{X}\right]=1$ and define the new probability $d \mathbf{Q}=e^{X} d \mathbf{P}$. Then
$$
\begin{aligned}
\operatorname{Ent}[Z]-\mathbf{E}[Z X] & =\mathbf{E}[Z \log Z]-\mathbf{E}\left[Z \log e^{X}\right]-\mathbf{E}[Z] \log \mathbf{E}[Z] \\
& =\mathbf{E}_{\mathbf{Q}}\left[e^{-X} Z \log \left(e^{-X} Z\right)\right]-\mathbf{E}_{\mathbf{Q}}\left[e^{-X} Z\right] \log \mathbf{E}_{\mathbf{Q}}\left[e^{-X} Z\right] .
\end{aligned}
$$
As $x \mapsto x \log x$ is convex, it follows from Jensen's inequality that $\operatorname{Ent}[Z]-$ $\mathbf{E}[Z X] \geq 0$ for every random variable $X$ such that $\mathbf{E}\left[e^{X}\right]=1$. But note that $\operatorname{Ent}[Z]-\mathbf{E}[Z X]=0$ for $X=\log (Z / \mathbf{E}[Z])$, and thus the proof is complete. \(\square\)

We can now complete the proof of Theorem 3.14.
Proof (Theorem 3.14). Let $Z=f\left(X_{1}, \ldots, X_{n}\right)$, and define for $k=1, \ldots, n$
$$
U_{k}=\log \mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k}\right]-\log \mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k-1}\right] .
$$
Then evidently
$$
\operatorname{Ent}[Z]=\mathbf{E}[Z(\log Z-\log \mathbf{E}[Z])]=\sum_{k=1}^{n} \mathbf{E}\left[Z U_{k}\right] .
$$
On the other hand, note that
$$
\begin{aligned}
& \mathbf{E}\left[e^{U_{k}} \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] \\
& =\frac{\mathbf{E}\left[\mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k}\right] \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right]}{\mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k-1}\right]} \\
& =\frac{\mathbf{E}\left[\mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k}\right] \mid X_{1}, \ldots, X_{k-1}\right]}{\mathbf{E}\left[Z \mid X_{1}, \ldots, X_{k-1}\right]}=1,
\end{aligned}
$$
where we have used that $X_{k+1}, \ldots, X_{n}$ and $X_{1}, \ldots, X_{k}$ are independent. Therefore, applying Lemma 3.15 conditionally yields
$$
\begin{aligned}
& \mathbf{E}\left[Z U_{k} \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] \\
& \leq \operatorname{Ent}\left[Z \mid X_{1}, \ldots, X_{k-1}, X_{k+1}, \ldots, X_{n}\right] \\
& =\operatorname{Ent}_{k} f\left(X_{1}, \ldots, X_{n}\right)
\end{aligned}
$$
where $\operatorname{Ent}[Z \mid \mathcal{G}]:=\mathbf{E}[Z \log Z \mid \mathcal{G}]-\mathbf{E}[Z \mid \mathcal{G}] \log \mathbf{E}[Z \mid \mathcal{G}]$. In particular,
$$
\mathbf{E}\left[Z U_{k}\right] \leq \mathbf{E}\left[\operatorname{Ent}_{k} f\left(X_{1}, \ldots, X_{n}\right)\right],
$$
by the tower property, and the proof is complete. \(\square\)

The entropic formulation of the subgaussian property and the tensorization inequality for entropy immediately indicate what type of inequalities we should prove to obtain subgaussian concentration inequalities. Informally, suppose we can prove an inequality in one dimension of the form
$$
\text { " entropy }\left(e^{g}\right) \lesssim \mathbf{E}\left[|\operatorname{gradient}(g)|^{2} e^{g}\right] \text {." }
$$
Then we obtain for product measures in any dimension, by tensorization,
$$
\text { " } \operatorname{entropy}\left(e^{\lambda f}\right) \lesssim \mathbf{E}\left[\|\operatorname{gradient}(\lambda f)\|^{2} e^{\lambda f}\right], \text { " }
$$
and thus $f$ is subgaussian with variance proxy of order $\left\|\|\operatorname{gradient}(f)\|^{2}\right\|_{\infty}$. This is precisely the subgaussian counterpart of the Poincaré inequalities
$$
\text { " variance }(f) \lesssim \mathbf{E}\left[\|\operatorname{gradient}(f)\|^{2}\right] \text { " }
$$
that were obtained in Chapter 2. The entropy inequalities informally described above are one form of a class of inequalities called modified log-Sobolev (MLS) inequalities. In the next section, we will develop a general framework for understanding and proving MLS inequalities that is similar to (but less powerful than) the theory developed in Chapter 2 for Poincaré inequalities.

As a first illustration of the entropy method, let us prove a log-Sobolev counterpart of the trivial variance inequality of Lemma 2.1.

Lemma 3.16 (Discrete MLS). Let $D^{-} f:=f-\inf f$. Then
$$
\operatorname{Ent}\left[e^{f}\right] \leq \operatorname{Cov}\left[f, e^{f}\right] \leq \mathbf{E}\left[\left|D^{-} f\right|^{2} e^{f}\right] .
$$
Remark 3.17. The constant in this inequality is not optimal. Improved constants will be derived in Problem 3.13 below. The suboptimal result is given here as its simple proof seems the most intuitive and insightful.

Proof. Note that $\log \mathbf{E}\left[e^{f}\right] \geq \mathbf{E}[f]$ by Jensen's inequality. Therefore
$$
\operatorname{Ent}\left[e^{f}\right]=\mathbf{E}\left[f e^{f}\right]-\mathbf{E}\left[e^{f}\right] \log \mathbf{E}\left[e^{f}\right] \leq \mathbf{E}\left[f e^{f}\right]-\mathbf{E}[f] \mathbf{E}\left[e^{f}\right]=\operatorname{Cov}\left[f, e^{f}\right] .
$$
To prove the second part, note that
$$
\operatorname{Cov}\left[f, e^{f}\right]=\mathbf{E}\left[(f-\inf f)\left(e^{f}-\mathbf{E}\left[e^{f}\right]\right)\right] \leq \mathbf{E}\left[(f-\inf f)\left(e^{f}-e^{\inf f}\right)\right] .
$$
Since $e^{x}$ is convex, the first-order condition for convexity implies $e^{f}-e^{\inf f} \leq$ $e^{f}(f-\inf f)$. Substituting into the above expression completes the proof. \(\square\)

We can now obtain Gaussian tail bounds in terms of one-sided differences
$$
\begin{aligned}
& D_{i}^{-} f(x):=f\left(x_{1}, \ldots, x_{n}\right)-\inf _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right), \\
& D_{i}^{+} f(x):=\sup _{z} f\left(x_{1}, \ldots, x_{i-1}, z, x_{i+1}, \ldots, x_{n}\right)-f\left(x_{1}, \ldots, x_{n}\right)
\end{aligned}
$$
by combining the discrete MLS inequality with tensorization of entropy.
Theorem 3.18 (Bounded difference inequality). For all $t \geq 0$
$$
\begin{aligned}
& \mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right) \geq \mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)+t\right] \leq e^{-t^{2} / 4\left\|\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2}\right\|_{\infty}}, \\
& \mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right) \leq \mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)-t\right] \leq e^{-t^{2} / 4\left\|\sum_{i=1}^{n}\left|D_{i}^{+} f\right|^{2}\right\|_{\infty}}
\end{aligned}
$$
whenever $X_{1}, \ldots, X_{n}$ are independent. In particular, the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is subgaussian with variance proxy $2\left\|\sum_{i=1}^{n}\left|D_{i} f\right|^{2}\right\|_{\infty}$.

Proof. By Lemma 3.16, we have
$$
\operatorname{Ent}_{i}\left[e^{f}\right] \leq \mathbf{E}\left[\left|D_{i}^{-} f\right|^{2} e^{f} \mid X_{1}, \ldots, X_{i-1}, X_{i+1}, \ldots, X_{n}\right] .
$$
Thus we have for $\lambda \geq 0$
$$
\operatorname{Ent}\left[e^{\lambda f}\right] \leq \lambda^{2} \mathbf{E}\left[\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2} e^{\lambda f}\right] \leq \lambda^{2}\left\|\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2}\right\|_{\infty} E\left[e^{\lambda f}\right]
$$
using the tensorization Theorem 3.14, where we used that $D_{i}^{-}(\lambda f)=\lambda D_{i}^{-} f$ for $\lambda \geq 0$. Thus Lemma 3.13 and the Chernoff bound yields the upper tail bound. The lower tail bound is obtained by applying the upper tail bound to $-f$ and noting that $D_{i}^{-}(-f)=-D_{i}^{+} f$. As $\left|D_{i}^{-} f\right| \leq\left|D_{i} f\right|$ and $\left|D_{i}^{+} f\right| \leq\left|D_{i} f\right|$, the subgaussian property is deduced identically from Lemma 3.13. \(\square\)

The bounds of Theorem 3.18 are a vast improvement over McDiarmid's inequality of Theorem 3.11: here the variance proxy is a genuine upper bound on the square gradient $\left\|\sum_{i=1}^{n}\left|D_{i} f\right|^{2}\right\|_{\infty}$, while in McDiarmid's inequality the gradient must be bounded coordinatewise $\sum_{i=1}^{n}\left\|D_{i} f\right\|_{\infty}^{2}$. We also obtain finer bounds in terms of one-sided differences, which is important in many applications. What enables these improved bounds is that the modified log-Sobolev inequality tensorizes much more efficiently than the subgaussian property itself. Indeed, we have kept the gradient inside the expectation throughout the tensorization process, and only took its uniform norm at the end to obtain a subgaussian inequality; had we directly tensorized the subgaussian bound of Lemma 3.13, we would only be able to recover McDiarmid's inequality.

On the other hand, unlike in the previous bounds we have encountered, we see here an important case where the upper and lower tail bounds are not symmetric: the upper tail bound is given in terms of the negative gradient $D_{i}^{-} f$, while the lower tail bound is given in terms of the positive gradient $D_{i}^{+} f$. There are applications where only one of these quantities can be controlled.

Example 3.19 (Random matrices). We recall the setting of Example 2.5. Let $M$ be an $n \times n$ symmetric matrix where $\left\{M_{i j}: i \geq j\right\}$ are i.i.d. symmetric Bernoulli random variables $\mathbf{P}\left[M_{i j}= \pm 1\right]=\frac{1}{2}$. We denote by $\lambda_{\text {max }}(M)$ the largest eigenvalue of $M$, and by $v_{\text {max }}(M)$ a corresponding eigenvector.

It was shown in Example 2.5 that
$$
D_{i j}^{-} \lambda_{\max }(M) \leq 4\left|v_{\max }(M)_{i}\right|\left|v_{\max }(M)_{j}\right| .
$$
Thus we can estimate
$$
\left\|\sum_{i, j=1}^{n}\left|D_{i j}^{-} \lambda_{\max }(M)\right|^{2}\right\|_{\infty} \leq 16\left[\sum_{i=1}^{n}\left|v_{\max }(M)_{i}\right|^{2}\right]^{2}=16,
$$
and we therefore obtain by Theorem 3.18 the upper tail bound
$$
\mathbf{P}\left[\lambda_{\max }(M)-\mathbf{E} \lambda_{\max }(M) \geq t\right] \leq e^{-t^{2} / 64}
$$
for all $t \geq 0$. This is a much sharper control of the fluctuations above the mean in comparison to the variance bound of Example 2.5.

On the other hand, we cannot use Theorem 3.18 to control the fluctuations below the mean. Indeed, for the positive gradient, we can compute
$$
D_{i j}^{+} \lambda_{\max }(M) \leq 4\left|v_{\max }\left(M^{(i j)}\right)_{i} \| v_{\max }\left(M^{(i j)}\right)_{j}\right|
$$
as in Example 2.5, where $M^{(i j)}$ is the matrix such that $M_{i j}^{(i j)}=M_{j i}^{(i j)}$ is chosen to maximize $\lambda_{\text {max }}(M)$ while the remaining entries are kept fixed. Now there is no reason to expect that $\sum_{i=1}^{n}\left|v_{\text {max }}\left(M^{(i j)}\right)_{i}\right|^{2}$ is bounded uniformly in the dimension (as a different matrix $M^{(i j)}$ is chosen for every entry $i$ ), and thus we cannot obtain a dimension-free lower tail bound in this manner.

It does not seem to be possible to prove a subgaussian lower tail bound in terms of $D_{i}^{-} f$ (or, equivalently, an upper tail bound in terms of $D_{i}^{+} f$ ). It is instructive to attempt to repeat the proof of the discrete MLS inequality of Lemma 3.16 in terms of the positive gradient: this gives at best
$$
\operatorname{Ent}\left[e^{f}\right] \leq \mathbf{E}\left[\left|D^{+} f\right|^{2}\right] \mathbf{E}\left[e^{f}\right],
$$
which does not behave well under tensorization. Thus the situation is inherently asymmetric. However, in many examples where the negative gradient $D_{i}^{-} f$ can be controlled, it turns out that in fact a stronger property holds as well that makes it possible to obtain both upper and lower tail bounds using a result known as Talagrand's concentration inequality. The machinery needed to prove such bounds will be discussed in the next chapter.

Problems
3.12 (Subgaussian variables and entropy). Lemma 3.13 states that if
$$
\operatorname{Ent}\left[e^{\lambda X}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \mathbf{E}\left[e^{\lambda X}\right] \quad \text { for all } \lambda \in \mathbb{R},
$$
then the random variable $X$ is $\sigma^{2}$-subgaussian. Prove the following converse implication: if $X$ is $\frac{\sigma^{2}}{4}$-subgaussian, then the above entropy inequality holds. We may therefore view this property as yet another equivalent formulation of the subgaussian property in the spirit of Problem 3.1.
Hint: Note that $\operatorname{Ent}\left[e^{\lambda X}\right] / \mathbf{E}\left[e^{\lambda X}\right]=\mathbf{E}[Z \log Z]$ for $Z=e^{\lambda X} / \mathbf{E}\left[e^{\lambda X}\right]$. Now use concavity of the logarithm and that $\mathbf{E}\left[e^{\lambda(X-\mathbf{E} X)}\right] \geq 1$ (why?).
3.13 (Optimal discrete MLS constants). The discrete MLS inequality of Lemma 3.16 yields a bounded difference inequality with variance proxy $2\left\|\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2}\right\|_{\infty}$. The constant is not optimal: in view of the bounded difference inequality for the variance (Corollary 2.4), we would expect a variance proxy $\left\|\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2}\right\|_{\infty}$ without the additional factor 2. Moreover, in terms of the two-sided difference, we would expect $\frac{1}{4}\left\|\sum_{i=1}^{n}\left|D_{i} f\right|^{2}\right\|_{\infty}$ which gains an additional factor $\frac{1}{4}$. It turns out that a more refined proof of the discrete MLS inequality can attain these improved numerical constants.

One place where we lose in the proof of Lemma 3.16 is in estimating the entropy by a covariance. Instead, we can use a variational principle for the entropy to obtain an improved upper bound. Of course, Lemma 3.15 is useless for this purpose as it can only yield lower bounds on the entropy.
\begin{itemize}
\item[a.] Prove the following variational principle:
$$
\operatorname{Ent}[Z]=\inf _{t>0} \mathbf{E}[Z \log Z-Z \log t-Z+t] .
$$
\item[b.] Use the above variational principle to show that
$$
\operatorname{Ent}\left[e^{f}\right] \leq \mathbf{E}\left[\varphi\left(D^{-} f\right) e^{f}\right], \quad \varphi(x):=e^{-x}+x-1 .
$$
\item[c.] Show that $\varphi(x) \leq \frac{x^{2}}{2}$ for $x \geq 0$, and use it to improve Lemma 3.16 to
$$
\operatorname{Ent}\left[e^{f}\right] \leq \frac{1}{2} \mathbf{E}\left[\left|D^{-} f\right|^{2} e^{f}\right] .
$$
\item[d.] We now consider the two-sided gradient $D f=\sup f-\inf f$. Use the bound $\psi^{\prime \prime}(\lambda) \leq(D f)^{2} / 4$ on the log-moment generating function from the proof of Lemma 3.6 and reason as in the proof of Lemma 3.13 to show that
$$
\operatorname{Ent}\left[e^{f}\right] \leq \frac{1}{8} \mathbf{E}\left[|D f|^{2} e^{f}\right] .
$$
Hint: express $\operatorname{Ent}\left[e^{\lambda f}\right] / \mathbf{E}\left[e^{\lambda f}\right]$ in terms of $\psi(\lambda)$ and its derivative and apply the fundamental theorem of calculus.
\end{itemize}
3.14 (Rademacher processes). Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be independent symmetric Bernoulli random variables $\mathbf{P}\left[\varepsilon_{i}= \pm 1\right]=\frac{1}{2}$, and let $T \subseteq \mathbb{R}^{n}$. Define
$$
Z=\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k} .
$$
Show that for $t \geq 0$
$$
\mathbf{P}[Z-\mathbf{E} Z \geq t] \leq e^{-t^{2} / 4 \sigma^{2}} \quad \text { with } \quad \sigma^{2}=4 \sup _{t \in T} \sum_{k=1}^{n} t_{k}^{2} .
$$
This is a crucial improvement over the result obtained in Problem 3.7 using McDiarmid's inequality. However, here we only obtain an upper tail bound: Talagrand's inequality is needed to obtain a matching lower tail.
3.15 (Convex MLS). Show that for a convex function $f:[a, b] \rightarrow \mathbb{R}$
$$
\operatorname{Ent}\left[e^{f}\right] \leq(b-a)^{2} \mathbf{E}\left[\left|f^{\prime}\right|^{2} e^{f}\right],
$$
where $f^{\prime}$ is the calculus (not discrete) derivative. Conclude that if $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ is convex and $L$-Lipschitz, i.e., $|f(x)-f(y)| \leq L\|x-y\|$ for all $x, y \in \mathbb{R}^{n}$, and if $X_{1}, \ldots, X_{n}$ are independent with values in $[a, b]$, then for every $t \geq 0$
$$
\mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq e^{-t^{2} / 4(b-a)^{2} L^{2}} .
$$
Note that this does not yield a lower tail bound: if $f$ is convex, $-f$ is concave.
Hint: Recall Problem 2.5.
3.16 (Exponential Poincaré inequalities). In this problem, we will assume the validity of a general kind of MLS inequality of the form
$$
\operatorname{Ent}\left[e^{\lambda f}\right] \leq \frac{\lambda^{2}}{2} \mathbf{E}\left[\Gamma(f) e^{\lambda f}\right]
$$
for $\lambda \geq 0$, where $\Gamma(f)$ is some suitable notion of " $\|\operatorname{gradient}(f)\|^{2}$." Such an inequality can be used to prove that $f$ is $\|\Gamma(f)\|_{\infty}^{2}$-subgaussian using Lemma 3.13. In this problem, we will show that it is in fact possible to obtain more precise control on the moment generating function of $f$. In fact, we will prove
$$
\mathbf{E}\left[e^{f-\mathbf{E} f}\right] \leq \mathbf{E}\left[e^{\Gamma(f)}\right],
$$
which could be viewed as an "exponential Poincaré inequality."
\begin{itemize}
\item[a.] Show that
$$
\operatorname{Ent}\left[e^{\lambda f}\right] \geq \lambda^{2} \mathbf{E}\left[\Gamma(f) e^{\lambda f}\right]-\mathbf{E}\left[e^{\lambda f}\right] \log \mathbf{E}\left[e^{\lambda^{2} \Gamma(f)}\right] .
$$
Hint: use the variational formula for entropy.
\item[b.] Use the MLS inequality to show that
$$
\operatorname{Ent}\left[e^{\lambda f}\right] \leq \lambda^{2} \gamma\left(\lambda^{2}\right) \mathbf{E}\left[e^{\lambda f}\right], \quad \gamma(s)=\log \left\|e^{\Gamma(f)}\right\|_{L^{s}} .
$$
\item[c.] Prove the exponential Poincaré inequality $\mathbf{E}\left[e^{f-\mathbf{E} f}\right] \leq \mathbf{E}\left[e^{\Gamma(f)}\right]$.
\end{itemize}

\subsection*{3.4 Modified log-Sobolev inequalities}

In the previous section, we have seen that one can prove dimension-free subgaussian concentration inequalities by establishing modified log-Sobolev inequalities. We proved a simple discrete MLS inequality using elementary methods, and used it to obtain subgaussian analogues of the bounded difference inequalities for the variance of section 2.1. As in the case of the variance, however, we would like to develop machinery to prove MLS inequalities in different settings and with respect to different notions of gradient.

In this section, we will develop a partial MLS analogue of the powerful Markov process machinery developed in section 2.3 to prove Poincaré inequalities: we will show that the validity of a modified log-Sobolev inequality for a measure $\mu$ is intimately connected to exponential convergence of a Markov semigroup to its stationary measure $\mu$ in the sense of entropy (rather than in $L^{2}(\mu)$, which would only yield a Poincaré inequality as in section 2.3). To be precise, we will prove an entropic analogue of the "easy" implications $3 \Rightarrow 1 \Leftrightarrow 2$ of Theorem 2.18 whose proofs do not require reversibility. It is not too surprising that we cannot reproduce the remaining implications in the entropic setting: exploiting reversibility essentially requires the structure of $L^{2}(\mu)$, while entropy (unlike the variance) is not an $L^{2}(\mu)$ notion (in the context of Remark 2.34, note that the entropy is not naturally expressed in terms of the spectrum of the generator). As a consequence, our MLS analogue of Theorem 2.18 is significantly less powerful than its Poincaré counterpart. Nonetheless, we will see that this approach remains extremely useful, particularly in the setting of continuous distributions.

In the sequel, we define $\operatorname{Ent}_{\mu}[f]:=\mu(f \log f)-\mu f \log \mu f$.
Theorem 3.20 (Modified log-Sobolev inequality). Let $P_{t}$ be a Markov semigroup with stationary measure $\mu$. The following are equivalent:
\begin{itemize}
\item[1.] $\operatorname{Ent}_{\mu}[f] \leq c \mathcal{E}(\log f, f)$ for all $f$ (modified log-Sobolev inequality).
\item[2.] $\operatorname{Ent}_{\mu}\left[P_{t} f\right] \leq e^{-t / c} \operatorname{Ent}_{\mu}[f]$ for all $f, t$ (entropic exponential ergodicity).
\end{itemize}
Moreover, if $\operatorname{Ent}_{\mu}\left[P_{t} f\right] \rightarrow 0$ as $t \rightarrow \infty$ (entropic ergodicity), then
\begin{itemize}
\item[3.] $\mathcal{E}\left(\log P_{t} f, P_{t} f\right) \leq e^{-t / c} \mathcal{E}(\log f, f)$ for all $f, t$
\end{itemize}
implies 1 and 2 above.
Proof. An elementary computation yields
$$
\frac{d}{d t} \operatorname{Ent}_{\mu}\left[P_{t} f\right]=\mu\left(\mathscr{L} P_{t} f \log P_{t} f\right)+\mu\left(\mathscr{L} P_{t} f\right)=-\mathcal{E}\left(\log P_{t} f, P_{t} f\right),
$$
where we have used that $\mu\left(\mathscr{L} P_{t} f\right)=\frac{d}{d t} \mu\left(P_{t} f\right)=\frac{d}{d t} \mu f=0$. We now prove:
\begin{itemize}
\item[-] 3 ⇒ 1: By the fundamental theorem of calculus, 3 implies
$$
\operatorname{Ent}_{\mu}[f]=\int_{0}^{\infty} \mathcal{E}\left(\log P_{t} f, P_{t} f\right) d t \leq \mathcal{E}(\log f, f) \int_{0}^{\infty} e^{-t / c} d t=c \mathcal{E}(\log f, f)
$$
\end{itemize}
\begin{itemize}
\item[-] 1 ⇒ 2: Assuming 1, we obtain 2 directly from
$$
\frac{d}{d t} \operatorname{Ent}_{\mu}\left[P_{t} f\right]=-\mathcal{E}\left(\log P_{t} f, P_{t} f\right) \leq-\frac{1}{c} \operatorname{Ent}_{\mu}\left[P_{t} f\right]
$$
\item[-] 2 ⇒ 1: Assuming 2, we can compute
$$
\mathcal{E}(\log f, f)=\lim _{t \downarrow 0} \frac{\operatorname{Ent}_{\mu}[f]-\operatorname{Ent}_{\mu}\left[P_{t} f\right]}{t} \geq \lim _{t \downarrow 0} \frac{1-e^{-t / c}}{t} \operatorname{Ent}_{\mu}[f] .
$$
This completes the proof. \(\square\)
\end{itemize}

As in section 2.3, it may not be obvious at first sight why the inequality $\operatorname{Ent}_{\mu}[f] \leq c \mathcal{E}(\log f, f)$ should be viewed as a modified log-Sobolev inequality in the sense that we introduced in the previous section. Once we consider some illuminating examples, it should become clear that this is indeed the case.

Example 3.21 (Discrete modified log-Sobolev inequality). Let $\mu$ be any probability measure, and define a Markov process $X_{t}$ as follows:
\begin{itemize}
\item[-] Draw $X_{0} \sim \mu$.
\item[-] Let $N_{t}$ be a Poisson process with rate 1, independent of $X_{0}$. Each time $N_{t}$ jumps, replace the current value of $X_{t}$ by an independent sample from $\mu$.
\end{itemize}
This is nothing other than the case $n=1$ of the ergodic Markov process defined in section 2.3.2. In particular, it is easily seen that $\mu$ is the stationary measure of $X_{t}$, and that its semigroup and Dirichlet form are given by
$$
P_{t} f=e^{-t} f+\left(1-e^{-t}\right) \mu f, \quad \mathcal{E}(f, g)=\operatorname{Cov}_{\mu}[f, g] .
$$
Now note that, by the convexity of $x \mapsto x \log x$,
$$
P_{t} f \log P_{t} f \leq e^{-t} f \log f+\left(1-e^{-t}\right) \mu f \log \mu f .
$$
Thus we have
$$
\operatorname{Ent}_{\mu}\left[P_{t} f\right]=\mu\left(P_{t} f \log P_{t} f\right)-\mu f \log \mu f \leq e^{-t} \operatorname{Ent}_{\mu}[f],
$$
and we conclude by implication $2 \Rightarrow 1$ of Theorem 3.20 that
$$
\operatorname{Ent}_{\mu}[f] \leq \mathcal{E}(\log f, f)=\operatorname{Cov}_{\mu}[\log f, f] .
$$
Replacing $f$ by $e^{g}$, we see that we have obtained the discrete MLS inequality of Lemma 3.16 as a special case of Theorem 3.20.

Remark 3.22. We have seen in section 2.3.2 that the characterization of Poincaré inequalities of Theorem 2.18 is sufficiently powerful to reproduce that tensorization inequality for variance. In contrast, in view of the above example, we see that Theorem 3.20 cannot reproduce the tensorization inequality for entropy. Indeed, extending the above example to the setting of section 2.3.2, we can obtain at best an inequality of the form
$$
\operatorname{Ent}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \mathbf{E}\left[\sum_{i=1}^{n} \operatorname{Cov}_{i}[\log f, f]\left(X_{1}, \ldots, X_{n}\right)\right],
$$
which has covariances on the right-hand side instead of entropies (that is, Theorem 3.20 yields a combination of the tensorization Theorem 3.14 and the discrete MLS inequality of Lemma 3.16). Thus the result of Theorem 3.20 is inherently less complete than that of Theorem 2.18. On the other hand, Theorem 3.20 still provides a powerful tool to prove MLS inequalities. This is particularly useful in the continuous case, as we will see presently.

Example 3.23 (Gaussian modified log-Sobolev inequality). Let us prove a MLS inequality for the standard Gaussian distribution $\mu=N(0,1)$ in one dimension (we will subsequently use tensorization to extend to higher dimensions). To this end, we will again use the Ornstein-Uhlenbeck process $X_{t}$ introduced in section 2.3.1. In particular, we recall two important properties of the Ornstein-Uhlenbeck process that were proved in section 2.3.1:
$$
\mathcal{E}(f, g)=\mu\left(f^{\prime} g^{\prime}\right), \quad\left(P_{t} f\right)^{\prime}=e^{-t} P_{t} f^{\prime} .
$$
Using these properties, we will now proceed to prove a MLS inequality.
Note that $(\log f)^{\prime} f^{\prime}=\left|f^{\prime}\right|^{2} / f$. We therefore have
$$
\left(\log P_{t} f\right)^{\prime}\left(P_{t} f\right)^{\prime}=e^{-2 t} \frac{\left|P_{t} f^{\prime}\right|^{2}}{P_{t} f} .
$$
By Cauchy-Schwarz, we obtain
$$
\left|P_{t} f^{\prime}\right|^{2}=\left|P_{t}\left(\frac{f^{\prime}}{\sqrt{f}} \sqrt{f}\right)\right|^{2} \leq P_{t}\left(\frac{\left|f^{\prime}\right|^{2}}{f}\right) P_{t} f=P_{t}\left((\log f)^{\prime} f^{\prime}\right) P_{t} f,
$$
and consequently
$$
\left(\log P_{t} f\right)^{\prime}\left(P_{t} f\right)^{\prime} \leq e^{-2 t} P_{t}\left((\log f)^{\prime} f^{\prime}\right) .
$$
Integrating with respect to $\mu$ on both sides yields
$$
\mathcal{E}\left(\log P_{t} f, P_{t} f\right) \leq e^{-2 t} \mathcal{E}(\log f, f),
$$
and thus the implication $3 \Rightarrow 1$ of Theorem 3.20 yields
$$
\operatorname{Ent}_{\mu}[f] \leq \frac{1}{2} \mathcal{E}(\log f, f) .
$$
This is the modified log-Sobolev inequality for the Gaussian distribution.
Having proved the Gaussian modified log-Sobolev inequality in one dimension, we immediately obtain an $n$-dimensional inequality by tensorization.

Theorem 3.24 (Gaussian log-Sobolev inequality). Let $X_{1}, \ldots, X_{n}$ be independent Gaussian random variables with zero mean and unit variance. Then
$$
\operatorname{Ent}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] \leq \frac{1}{2} \mathbf{E}\left[\nabla f\left(X_{1}, \ldots, X_{n}\right) \cdot \nabla \log f\left(X_{1}, \ldots, X_{n}\right)\right]
$$
for every $f \geq 0$.
Why is this a MLS inequality in the sense of the previous section? Note that, by the chain rule, the inequality of Theorem 3.24 is equivalent to
$$
\operatorname{Ent}\left[e^{f\left(X_{1}, \ldots, X_{n}\right)}\right] \leq \frac{1}{2} \mathbf{E}\left[\left\|\nabla f\left(X_{1}, \ldots, X_{n}\right)\right\|^{2} e^{f\left(X_{1}, \ldots, X_{n}\right)}\right]
$$
for every $f$. This is precisely the type of inequality that arises in the previous section. In particular, in this form, it is immediately evident that Theorem 3.24 provides the key ingredient to prove a Gaussian concentration inequality. The following result is one of the most important properties of Gaussian variables.

Theorem 3.25 (Gaussian concentration). Let $X_{1}, \ldots, X_{n}$ be independent Gaussian random variables with zero mean and unit variance. Then
$$
\mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq e^{-t^{2} / 2 \sigma^{2}}
$$
for all $t \geq 0$, where $\sigma^{2}=\| \| \nabla f\left\|^{2}\right\|_{\infty}$. In fact, $f\left(X_{1}, \ldots, X_{n}\right)$ is $\sigma^{2}$-subgaussian.
Proof. By Theorem 3.24 and the chain rule, we can estimate
$$
\operatorname{Ent}\left[e^{\lambda f\left(X_{1}, \ldots, X_{n}\right)}\right] \leq \frac{\lambda^{2}\| \| \nabla f\left\|^{2}\right\|_{\infty}}{2} \mathbf{E}\left[e^{\lambda f\left(X_{1}, \ldots, X_{n}\right)}\right]
$$
for all $\lambda \in \mathbb{R}$. The result now follows from Lemma 3.13. \(\square\)

Remark 3.26. In the Gaussian case, we have seen several different forms of the modified log-Sobolev inequality. Beside the form as stated in Theorem 3.24
$$
\operatorname{Ent}[f] \leq \frac{1}{2} \mathbf{E}[\nabla f \cdot \nabla \log f]=\frac{1}{2} \mathcal{E}(\log f, f)
$$
(which corresponds to the inequality in Theorem 3.20), we can write
$$
\operatorname{Ent}[f] \leq \frac{1}{2} \mathbf{E}\left[\frac{\|\nabla f\|^{2}}{f}\right]
$$
(which is in fact the form that was used in the proof of Theorem 3.24), or
$$
\operatorname{Ent}\left[e^{f}\right] \leq \frac{1}{2} \mathbf{E}\left[\|\nabla f\|^{2} e^{f}\right]
$$
(which was used in the proof of Theorem 3.25). Another equivalent form is
$$
\operatorname{Ent}\left[f^{2}\right] \leq 2 \mathbf{E}\left[\|\nabla f\|^{2}\right]=2 \mathcal{E}(f, f) .
$$
The latter inequality is called a log-Sobolev inequality. In the Gaussian case, all these inequalities are equivalent due to the fact that the Dirichlet form is given in terms of a gradient that satisfies the chain rule (and these inequalities are therefore collectively referred to as the Gaussian log-Sobolev inequality).

This is not the case in general, however: for many Markov processes (such as in Remark 3.21) the Dirichlet form does not satisfy the chain rule, and in this case the above inequalities are typically not equivalent to one another. In particular, the modified log-Sobolev inequality and the log-Sobolev inequality are not equivalent in general. Nonetheless, it is often possible to deduce useful forms of these inequalities even in the absence of the chain rule, as we did, for example, in the proof of Lemma 3.16. The "true" log-Sobolev inequality will play an important role in its own right later on in this course.

Remark 3.27. The Gaussian log-Sobolev inequality reads
$$
\mathbf{E}\left[f^{2} \log f\right]-\mathbf{E}\left[f^{2}\right] \log \|f\|_{2} \leq c\|\nabla f\|_{2}^{2},
$$
while the Poincaré inequality reads
$$
\mathbf{E}\left[f^{2}\right]-\mathbf{E}[f]^{2} \leq c\|\nabla f\|_{2}^{2} .
$$
When viewed in this manner, the log-Sobolev inequality looks only slightly stronger than the Poincaré inequality: the latter controls the $L^{2}$-norm of a function by the $L^{2}$-norm of its gradient, while the former controls the function in a slightly stronger (by a logarithmic factor) $L^{2} \log L$-norm. ${ }^{1}$ As we have seen, this apparently minor improvement has far-reaching consequences.

In classical analysis, an important role is played by Sobolev inequalities that have the form $\|f-\mathbf{E} f\|_{q} \leq c\|\nabla f\|_{2}$ for $q>2$. Such inequalities are even better than log-Sobolev inequalities: they ensure that the $L^{q}$-norm of function is controlled by the $L^{2}$-norm of its gradient, while log-Sobolev inequalities only improve over $L^{2}$ by a logarithmic factor (hence the name). However, unlike log-Sobolev inequalities, classical Sobolev inequalities do not tensorize. It is for this reason that log-Sobolev inequalities are much more important than classical Sobolev inequalities in high-dimensional probability.

In view of the previous remark, it is natural to conclude that log-Sobolev inequalities are strictly stronger than Poincaré inequalities, but this is not entirely obvious. We conclude this section by showing that this is indeed the case, even in the more general setting of Theorem 3.20. This clarifies, in particular, that the methods developed in this chapter to prove concentration inequalities can be viewed in a precise sense as direct extensions of the theory developed in the previous chapter to prove variance bounds.

\footnotetext{
${ }^{1}$ While the idea expressed here is intuitive, it should be noted that entropy is not a norm. However, the statement can be made precise in terms of Orlicz norms.
}

Lemma 3.28. The modified log-Sobolev inequality $\operatorname{Ent}[f] \leq c \mathcal{E}(\log f, f)$ for all $f \geq 0$ implies the Poincaré inequality $\operatorname{Var}[f] \leq 2 c \mathcal{E}(f, f)$ for all $f$.

Proof. The modified log-Sobolev inequality states for $\lambda \geq 0$
$$
\mathbf{E}\left[\lambda f e^{\lambda f}\right]-\mathbf{E}\left[e^{\lambda f}\right] \log \mathbf{E}\left[e^{\lambda f}\right] \leq c \mathcal{E}\left(\lambda f, e^{\lambda f}\right) .
$$
As $\mathcal{E}(f, 1)=0$, we can estimate
$$
\mathcal{E}\left(\lambda f, e^{\lambda f}\right)=\lambda^{2} \mathcal{E}(f, f)+o\left(\lambda^{2}\right),
$$
while we have
$$
\mathbf{E}\left[\lambda f e^{\lambda f}\right]=\lambda \mathbf{E}[f]+\lambda^{2} \mathbf{E}\left[f^{2}\right]+o\left(\lambda^{2}\right),
$$
and
$$
\mathbf{E}\left[e^{\lambda f}\right] \log \mathbf{E}\left[e^{\lambda f}\right]=\lambda \mathbf{E}[f]+\lambda^{2}\left\{\mathbf{E}\left[f^{2}\right]+\mathbf{E}[f]^{2}\right\} / 2+o\left(\lambda^{2}\right) .
$$
Thus we obtain the Poincaré inequality $\operatorname{Var}[f] \leq 2 c \mathcal{E}(f, f)$ by dividing the MLS inequality $\operatorname{Ent}\left[e^{\lambda f}\right] \leq c \mathcal{E}\left(\lambda f, e^{\lambda f}\right)$ by $\lambda^{2}$ and letting $\lambda \downarrow 0$. \(\square\)

\section*{Problems}
3.17 (Relative entropy convergence). As Theorem 3.20 does not require $P_{t}$ to be reversible, the MLS inequality $\operatorname{Ent}_{\mu}[f] \leq c \mathcal{E}(\log f, f)$ is not necessarily equivalent to the reverse inequality $\operatorname{Ent}_{\mu}[f] \leq c \mathcal{E}(f, \log f)$. There is, however, a dual form of Theorem 3.20 that will yield the latter.

Define the relative entropy between probability measures $\nu$ and $\mu$ as
$$
D(\nu \| \mu):=\operatorname{Ent}_{\mu}\left[\frac{d \nu}{d \mu}\right] \quad \text { for } \nu \ll \mu,
$$
and $D(\nu \| \mu):=\infty$ otherwise. The relative entropy should be viewed as a notion of "distance" between probability measures: in particular $D(\nu \| \mu) \geq 0$ and $D(\nu \| \mu)=0$ if and only of $\mu=\nu$. Note, however, that $D(\nu \| \mu)$ is not a metric (it is neither symmetric, nor does it satisfy a triangle inequality). The relative entropy will play an important role in the next chapter.

For every probability measure $\nu$, we can define the probability measure $\nu P_{t}$ by setting $\left(\nu P_{t}\right) f=\nu\left(P_{t} f\right)$ for every function $f$. Note that $\nu P_{t}$ is precisely the law of $X_{t}$ given that the initial condition $X_{0}$ is drawn from $\nu$ : indeed, if $X_{0} \sim \nu$, then $\nu P_{t} f=\mathbf{E}\left[P_{t} f\left(X_{0}\right)\right]=\mathbf{E}\left[\mathbf{E}\left[f\left(X_{t}\right) \mid X_{0}\right]\right]=\mathbf{E}\left[f\left(X_{t}\right)\right]$. In particular, the stationary measure $\mu$ satisfies, by its definition, $\mu P_{t}=\mu$ for all $t$.
\begin{itemize}
\item[a.] Let $h=\frac{d \nu}{d \mu}$. Show that $D\left(\nu P_{t} \| \mu\right)=\operatorname{Ent}_{\mu}\left[P_{t}^{*} h\right]$, where $P_{t}^{*}$ is the adjoint of the semigroup $P_{t}$ (that is, $\left\langle f, P_{t} g\right\rangle_{\mu}=\left\langle P_{t}^{*} f, g\right\rangle_{\mu}$ for all $f, g$ ).
\item[b.] Show that the modified log-Sobolev inequality
$$
\operatorname{Ent}_{\mu}[f] \leq c \mathcal{E}(f, \log f) \quad \text { for all } f
$$
holds if and only if $P_{t}$ is exponentially ergodic in relative entropy:
$$
D\left(\nu P_{t} \| \mu\right) \leq e^{-t / c} D(\nu \| \mu) \quad \text { for all } t, \nu .
$$
\end{itemize}
3.18 (Norms of Gaussian vectors). The goal of this problem is to prove some classical results about norms of Gaussian vectors. We begin with a simple but important consequence of Gaussian concentration.
\begin{itemize}
\item[a.] Let $X \sim N(0, \Sigma)$ be an $n$-dimensional centered Gaussian vector with arbitrary covariance matrix $\Sigma$. Prove that (see Problem 2.8 for a hint)
$$
\max _{i=1, \ldots, n} X_{i} \quad \text { is } \quad \tau^{2}:=\max _{i=1, \ldots, n} \operatorname{Var}\left[X_{i}\right] \text {-subgaussian. }
$$
\item[b.] Show that the mean and median of $\max _{i} X_{i}$ satisfy
$$
\mathbf{E}\left[\max _{i=1, \ldots, n} X_{i}\right] \leq \operatorname{med}\left[\max _{i=1, \ldots, n} X_{i}\right]+\tau \sqrt{2 \log 2}
$$
Hint: estimate $\mathbf{P}\left[\max _{i} X_{i} \geq \mathbf{E}\left[\max _{i} X_{i}\right]-t\right]$ from below for $t=\tau \sqrt{2 \log 2}$.
\end{itemize}

Let $\left(B,\|\cdot\|_{B}\right)$ be a Banach space, and let $X$ be a centered Gaussian vector in $B$ (that is, $X \in B$ and $\langle v, X\rangle$ is a Gaussian random variable for every element $v \in B^{*}$ in the dual space of $B$ ). Recall that the norm satisfies
$$
\|x\|_{B}=\sup _{v \in B^{*},\|v\| \leq 1}\langle v, x\rangle
$$
by duality. Assume for technical reasons that the supremum in this expression can be restricted to a countable dense subset $V \subset B^{*}$ independent of $x$ (this is the case, for example, if $B^{*}$ is separable). Define
$$
\sigma^{2}:=\sup _{v \in B^{*},\|v\| \leq 1} \mathbf{E}\left[\langle v, X\rangle^{2}\right] .
$$
\begin{itemize}
\item[c.] Show that $\sigma<\infty, \mathbf{E}\|X\|_{B}<\infty$, and that $\|X\|_{B}$ is $\sigma^{2}$-subgaussian.
Hint: $\operatorname{med}[|\langle v, X\rangle|] \leq \operatorname{med}\left[\|X\|_{B}\right]<\infty$ for all $v \in B^{*},\|v\| \leq 1$.
\item[d.] Prove the Landau-Shepp-Marcus-Fernique theorem:
$$
\mathbf{E}\left[e^{\alpha\|X\|_{B}^{2}}\right]<\infty \quad \text { if and only if } \quad \alpha<\frac{1}{2 \sigma^{2}} .
$$
Hint: for the only if part, use $\mathbf{E}\left[e^{\alpha\|X\|_{B}^{2}}\right] \geq \mathbf{E}\left[e^{\alpha\langle v, X\rangle^{2}}\right]$ for $v \in B^{*},\|v\| \leq 1$.
\end{itemize}
3.19 (Bakry-Émery criterion). In Problems 2.12 and 2.13 (we adopt the notation used there), we showed that the Bakry-Émery criterion $c \Gamma_{2}(f, f) \geq$ $\Gamma(f, f)$ provides an algebraic criterion for the validity of the Poincaré inequality. However, the Bakry-Émery criterion is strictly stronger than the validity of a Poincaré inequality. In the present problem, we will show that if the Markov semigroup is reversible and its carré du champ satisfies a chain rule, then the Bakry-Émery criterion even implies validity of the modified log-Sobolev inequality. This provides a very useful tool for proving log-Sobolev inequalities for certain classes of continuous distributions.

Let $P_{t}$ be a reversible and ergodic Markov semigroup with stationary measure $\mu$, and assume that the carré du champ satisfies the chain rule
$$
\Gamma(f, \phi \circ g)=\Gamma(f, g) \phi^{\prime} \circ g .
$$
For example, this is evidently the case when $\Gamma(f, g)=\nabla f \cdot \nabla g$.
\begin{itemize}
\item[a.] Show that
$$
\begin{aligned}
\mathcal{E}\left(\log P_{t} f, P_{t} f\right) & =\mu\left(\Gamma\left(P_{t} \log P_{t} f, f\right)\right) \\
& \leq \mu(\Gamma(f, f) / f)^{1 / 2} \mu\left(f \Gamma\left(P_{t} \log P_{t} f, P_{t} \log P_{t} f\right)\right)^{1 / 2} .
\end{aligned}
$$
\item[b.] Show that the Bakry-Émery criterion $c \Gamma_{2}(f, f) \geq \Gamma(f, f)$ for all $f$ implies
$$
\mathcal{E}\left(\log P_{t} f, P_{t} f\right) \leq e^{-t / c} \mathcal{E}(\log f, f)^{1 / 2} \mu\left(f P_{t} \Gamma\left(\log P_{t} f, \log P_{t} f\right)\right)^{1 / 2} .
$$
Hint: use Theorem 2.35 and the chain rule.
\item[c.] Show that the above inequality implies
$$
\mathcal{E}\left(\log P_{t} f, P_{t} f\right) \leq e^{-t / c} \mathcal{E}(\log f, f)^{1 / 2} \mathcal{E}\left(\log P_{t} f, P_{t} f\right)^{1 / 2},
$$
so the Bakry-Émery criterion implies the modified log-Sobolev inequality
$$
\operatorname{Ent}_{\mu}[f] \leq \frac{c}{2} \mathcal{E}(\log f, f) \quad \text { for all } f .
$$
\item[d.] Let $\mu$ be a $\rho$-uniformly log-concave probability measure on $\mathbb{R}^{n}$, that is, $\mu(d x)=e^{-W(x)} d x$ where the potential function $W$ satisfies $\nabla \nabla^{*} W \succeq \rho \operatorname{Id}$. Show that $\mu$ satisfies the dimension-free log-Sobolev inequality
$$
\operatorname{Ent}_{\mu}\left[f^{2}\right] \leq \frac{2}{\rho} \int\|\nabla f\|^{2} d \mu
$$
Hint: see Problem 2.13.
\end{itemize}

Remark. In the setting of this problem, it is in fact possible after some further work to show that the Bakry-Émery criterion is equivalent to the validity of a local log-Sobolev inequality, which strengthens the result of Theorem 2.35 under the chain rule assumption. We omit the details.
3.20 (Bounded perturbations). Let $\mu$ be a probability measure for which we have proved a MLS inequality. Let $\nu$ be a "small perturbation" of $\mu$. It is not entirely obvious that $\nu$ will also satisfy a MLS inequality. In this problem, we will show that log-Sobolev and Poincaré inequalities are stable under bounded perturbations, so that we can deduce an inequality for $\nu$ from the corresponding inequality for $\mu$. This can be a useful tool to prove log-Sobolev or Poincaré inequalities in cases for which it is not obvious how to proceed by a direct approach (for example, using Theorem 3.20).

Suppose that $\mu$ satisfies the modified log-Sobolev inequality
$$
\operatorname{Ent}_{\mu}[f] \leq c \mu(\Gamma(\log f, f)),
$$
where we have expressed the right-hand side in terms of a "square gradient" $\Gamma(\log f, f) \geq 0$. For example, if $\mu \sim N(0, I)$, we choose $\Gamma(f, g)=\nabla f \cdot \nabla g$. In the setting of Theorem 3.20, if the Markov semigroup is reversible, we can choose $\Gamma(\log f, f)$ to be the carré du champ of Problem 2.7; however, the present result is not specific to the Markov semigroup setting and can be applied to any modified log-Sobolev type inequality of the above form.
\begin{itemize}
\item[a.] Prove the following identity for $\nu \ll \mu$ :
$$
\operatorname{Ent}_{\nu}[X] \leq\left\|\frac{d \nu}{d \mu}\right\|_{\infty} \operatorname{Ent}_{\mu}[X] .
$$
Hint: use the variational principle of Problem 3.13.
\item[b.] Suppose that $\nu$ is a bounded perturbation of $\mu$ in the sense that $\varepsilon \leq \frac{d \nu}{d \mu} \leq \delta$ for some $\delta, \varepsilon>0$. Show that $\nu$ satisfies the modified log-Sobolev inequality
$$
\operatorname{Ent}_{\nu}[f] \leq \frac{c \delta}{\varepsilon} \nu(\Gamma(\log f, f)) .
$$
\item[c.] Define the probability measure $\nu(d x)=Z^{-1} e^{-V(x)} d x$ on $\mathbb{R}$, where $Z$ is the normalization factor. Suppose that the potential $V(x)$ is sandwiched between two quadratic functions: $x^{2}+a \leq V(x) \leq x^{2}+b$ for all $x \in \mathbb{R}$. Show that $\nu$ satisfies the log-Sobolev inequality
$$
\operatorname{Ent}_{\nu}\left[f^{2}\right] \leq e^{2(b-a)} \nu\left(\left|f^{\prime}\right|^{2}\right) .
$$
\item[d.] We have shown that the log-Sobolev inequality is stable under bounded perturbations. An analogous result holds for Poincaré inequalities. Indeed, suppose that $\mu$ that satisfies the Poincaré inequality
$$
\operatorname{Var}_{\mu}[f] \leq c \mu(\Gamma(f, f)) .
$$
Show that if $\varepsilon \leq \frac{d \nu}{d \mu} \leq \delta$, then
$$
\operatorname{Var}_{\nu}[f] \leq \frac{c \delta}{\varepsilon} \nu(\Gamma(f, f)) .
$$
\end{itemize}
Remark. While bounded perturbation results can be useful, the constant $\delta / \varepsilon$ can be quite large in practice. In particular, it is typically the case that $\delta / \varepsilon$ will increase exponentially with dimension, so that the bounded perturbation method does not yield satisfactory results when applied in high dimension. However, one can of course apply the bounded perturbation method in one dimension, and then obtain dimension-free results by tensorization.

\section*{Notes}
§3.1 and §3.2. Much of this material is classical. See, e.g., [25, 51] for a more systematic treatment of subgaussian inequalities and the martingale method. Theorem 3.11 was popularized by McDiarmid [94] for combinatorial problems.
§3.3 and §3.4. Logarithmic Sobolev inequalities were first systematically studied by Gross [73], together with their connection to Markov semigroups. A comprehensive treatment is given in [75] and in [10] (see also [22] where such connections are developed in the discrete setting). The tensorization property of entropy also appears already in [73]; we followed the proof in [84]. The variational formula for entropy plays a fundamental role in large deviations theory [46]. Lemma 3.13 is due to I. Herbst, but was apparently never published by him. The entropy method was systematically applied to the development of concentration inequalities by Ledoux [82, 84]. A comprehensive treatment of the entropy method for concentration inequalities is given in [25]. Problem 3.16 is from [21], while Problem 3.18 follows the approach in [83].

\title{
Lipschitz concentration and transportation inequalities
}

In the previous chapters, we have investigated the concentration phenomenon in the following form: the fluctuations of a function $f\left(X_{1}, \ldots, X_{n}\right)$ of independent (or weakly dependent) random variables are small if the "gradient" of $f$ is small. In this chapter, we will develop a different perspective on the concentration phenomenon. Rather than measuring the sensitivity of the function $f$ in terms of a gradient, we will introduce a metric viewpoint that emphasizes the role of Lipschitz functions. This complementary perspective will lead us to new methods to investigate and prove concentration, and to new inequalities that do not have a natural description in terms of gradients. In particular, we will prove Talagrand's inequality, which is important in many applications.

\subsection*{4.1 Concentration in metric spaces}

Recall a basic definition.
Definition 4.1 (Lipschitz functions). Let $(\mathbb{X}, d)$ be a metric space. A function $f: \mathbb{X} \rightarrow \mathbb{R}$ is called $L$-Lipschitz if $|f(x)-f(y)| \leq L d(x, y)$ for all $x, y \in \mathbb{X}$. The family of all 1-Lipschitz functions is denoted $\operatorname{Lip}(\mathbb{X})$.

What do Lipschitz functions have to do with concentration? While we have expressed our concentration results to date in terms of gradient bounds, such results can often be interpreted naturally in terms of Lipschitz properties. To make this point, let us begin by considering two examples.

Example 4.2 (Gaussian concentration). Let $X_{1}, \ldots, X_{n}$ be i.i.d. $N(0,1)$ random variables. Gaussian concentration (Theorem 3.25) states that the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is $\left\|\|\nabla f\|^{2}\right\|_{\infty}$-subgaussian. However, the quantity $\left\|\|\nabla f\|^{2}\right\|_{\infty}$ is naturally expressed in terms of a Lipschitz property.

Lemma 4.3. Let $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ be a $C^{1}$-function. Then $\left\|\|\nabla f\|^{2}\right\|_{\infty} \leq L^{2}$ if and only if $|f(x)-f(y)| \leq L\|x-y\|$ for all $x, y \in \mathbb{R}^{n}$.

Proof. Note that the $L$-Lipschitz property implies
$$
v \cdot \nabla f(x)=\lim _{t \rightarrow 0} \frac{f(x+t v)-f(x)}{t} \leq L\|v\| .
$$
Optimizing over $\|v\| \leq 1$ and $x$ yields $\left\|\|\nabla f\|^{2}\right\|_{\infty} \leq L^{2}$. Conversely,
$$
f(x)-f(y)=\int_{0}^{1} \frac{d}{d t} f(t x+(1-t) y) d t=\int_{0}^{1}(x-y) \cdot \nabla f(t x+(1-t) y) d t
$$
by the fundamental theorem of calculus. It therefore follows readily that if $\left\|\|\nabla f\|^{2}\right\|_{\infty} \leq L^{2}$, then $f(x)-f(y) \leq L\|x-y\|$ for all $x, y \in \mathbb{R}^{n}$. \(\square\)

In view of this lemma, it follows immediately ${ }^{1}$ that Gaussian concentration can be equivalently phrased in terms of Lipschitz functions: if $X \sim N(0, I)$, then $f(X)$ is 1-subgaussian for every $f \in \operatorname{Lip}\left(\mathbb{R}^{n},\|\cdot\|\right)$.

As a second example, let us revisit McDiarmid's inequality.
Example 4.4 (McDiarmid's inequality). Let $X_{1}, \ldots, X_{n}$ be independent random variables, where $X_{i}$ takes values in some measurable space $\mathbb{X}_{i}$ for $i=1, \ldots, n$. McDiarmid's inequality (Theorem 3.11) states that the random variable $f\left(X_{1}, \ldots, X_{n}\right)$ is $\frac{1}{4} \sum_{k=1}^{n}\left\|D_{k} f\right\|_{\infty}^{2}$-subgaussian. Also this inequality can be phrased in terms of a Lipschitz property. To this end, let us introduce the weighted Hamming distance $d_{c}(x, y)$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$ as
$$
d_{c}(x, y):=\sum_{i=1}^{n} c_{i} \mathbf{1}_{x_{i} \neq y_{i}} .
$$

Lemma 4.5. Let $f: \mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n} \rightarrow \mathbb{R}$. Then $\left\|D_{i} f\right\|_{\infty} \leq c_{i}$ for all $i=1, \ldots, n$ if and only if $|f(x)-f(y)| \leq d_{c}(x, y)$ for all $x, y \in \mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$.

Proof. Suppose that $f$ is 1 -Lipschitz with respect to $d_{c}$. If $x, y$ only differ in the $i$ th coordinate, it follows that $|f(x)-f(y)| \leq c_{i}$. In particular, we conclude that that $\left\|D_{i} f\right\|_{\infty} \leq c_{i}$ for all $i$. Conversely, consider the telescoping sum
$$
f(x)-f(y)=\sum_{i=1}^{n}\left\{f\left(x_{1}, \ldots, x_{i}, y_{i+1}, \ldots, y_{n}\right)-f\left(x_{1}, \ldots, x_{i-1}, y_{i}, \ldots, y_{n}\right)\right\} .
$$
As the $i$ th term in the sum is the difference between $f$ evaluated at two points that differ only in the $i$ th coordinate, it is bounded by $\left\|D_{i} f\right\|_{\infty} \mathbf{1}_{x_{i} \neq y_{i}}$. Thus if $\left\|D_{i} f\right\|_{\infty} \leq c_{i}$ for all $i$, then $f$ is 1-Lipschitz with respect to $d_{c}$. \(\square\)

In view of this simple observation, we obtain the following equivalent formulation of McDiarmid's inequality: if $X$ is a random vector with independent entries, $f(X)$ is $\frac{1}{4}\|c\|^{2}$-subgaussian for every $f \in \operatorname{Lip}\left(\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}, d_{c}\right)$.

\footnotetext{
${ }^{1}$ The claim holds even when $f$ is not $C^{1}$ by a simple approximation argument: any Lipschitz function can be approximated uniformly by a smooth Lipschitz function by convolving with a smooth density. The details are left as an exercise.
}

At an informal level, we have introduced the general concentration principle by stating that a function $f\left(X_{1}, \ldots, X_{n}\right)$ of independent or weakly dependent random variables is close to its mean if the function $f$ is "not too sensitive" to any of its coordinates. Gradient bounds and Lipschitz properties provide two different ways of making the informal notion of "not too sensitive" precise. In the case of gradient bounds, the sensitivity of the function $f$ is measured locally, while the Lipschitz property quantifies the sensitivity in a global manner. These two points of view are very similar in spirit, however, and are often even equivalent as we have seen above in the case of the Gaussian concentration inequality and McDiarmid's inequality.

Nonetheless, it will prove to be extremely useful to reconsider the concentration principle from the metric perspective. The reasons for this are twofold:
\begin{itemize}
\item[-] While in some cases gradient bounds and Lipschitz properties can be shown to be equivalent, there are other cases in which these two notions are distinct. For example, the one-sided difference bound $\left\|\sum_{i=1}^{n}\left|D_{i}^{-} f\right|^{2}\right\|_{\infty} \leq L^{2}$ is not naturally formulated in terms of a Lipschitz property with respect to some metric. Conversely, there are important Lipschitz-type properties that cannot be naturally formulated in terms of a gradient; we will encounter such a property when we develop Talagrand's concentration inequalities later in this chapter. Thus the complementary viewpoints provided by gradient and metric notions of concentration give rise to genuinely different results that can be of substantial importance in different settings.
\item[-] Our emphasis on gradients in the previous chapters was intimately tied to a class of inequalities-Poincaré and log-Sobolev inequalities-that are of fundamental importance in proving and understanding concentration properties. The metric perspective, however, will require us to develop new types of inequalities that exploit the metric structure of the problem. The development of these ideas will significantly enhance our understanding of the concentration principle and will provide us with new tools to prove concentration inequalities that are not easily obtained by other methods.
\end{itemize}
Having roughly motivated the metric perspective on concentration, we are ready to take some first steps towards a general theory.

We have shown above that Gaussian concentration can be phrased as follows: if $X \sim N(0, I)$, then $f(X)$ is 1 -subgaussian for every $f \in \operatorname{Lip}\left(\mathbb{R}^{n},\|\cdot\|\right)$. Similarly, McDiarmid's inequality states that if $X$ is a random vector with independent entries, $f(X)$ is $\frac{1}{4}\|c\|^{2}$-subgaussian for $f \in \operatorname{Lip}\left(\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}, d_{c}\right)$. Motivated by these examples, we can pose the following basic question.

> For which probability measures $\mu$ on the metric space $(\mathbb{X}, d)$ is it true that if $X \sim \mu$, then $f(X)$ is $\sigma^{2}$-subgaussian for every $f \in \operatorname{Lip}(\mathbb{X})$ ?
We presently give a very general answer to this question in terms of a new class of inequalities that will play a fundamental role throughout this chapter.

Definition 4.6 (Wasserstein distance). The Wasserstein distance between probability measures $\mu, \nu \in \mathcal{P}_{1}(\mathbb{X}):=\left\{\rho: \int d(x, \cdot) \rho(d x)<\infty\right\}$ is defined as ${ }^{2}$
$$
W_{1}(\mu, \nu):=\sup _{f \in \operatorname{Lip}(\mathbb{X})}\left|\int f d \mu-\int f d \nu\right| .
$$

Definition 4.7 (Relative entropy). The relative entropy between probability measures $\nu$ and $\mu$ on any measurable space is defined as
$$
D(\nu \| \mu):= \begin{cases}\operatorname{Ent}_{\mu}\left[\frac{d \nu}{d \mu}\right] & \text { if } \nu \ll \mu, \\ \infty & \text { otherwise } .\end{cases}
$$

Theorem 4.8 (Bobkov-Götze). Let $\mu \in \mathcal{P}_{1}(\mathbb{X})$ be a probability measure on a metric space $(\mathbb{X}, d)$. Then the following are equivalent for $X \sim \mu$ :
\begin{itemize}
\item[1.] $f(X)$ is $\sigma^{2}$-subgaussian for every $f \in \operatorname{Lip}(\mathbb{X})$.
\item[2.] $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ for all $\nu$.
\end{itemize}

How should we interpret these concepts? Both the Wasserstein distance and the relative entropy define a form of distance between probability measures. The Wasserstein distance defines a metric in terms of expectations of Lipschitz functions. Relative entropy, on the other hand, is not a metric: it is not even symmetric and does not satisfy a triangle inequality. Nonetheless, it is a natural measure of "closeness" between probability measures (for example, $D(\nu \| \mu) \geq 0$ and $D(\nu \| \mu)=0$ if and only of $\mu=\nu$ ). As we will see in the proof of Theorem 4.8, relative entropy should be viewed as controlling moment generating functions in a suitable sense. As these two notions of distance are of an entirely different nature, there is no a priori reason why relative entropy and Wasserstein distance to a given measure $\mu$ should be comparable, and this is indeed not necessarily true for arbitrary $\mu$. Theorem 4.8 states that relative entropy and Wasserstein distance are comparable precisely when one can control the moment generating functions of Lipschitz functions. Inequalities such as $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ therefore play a role in the "metric" setting analogous to log-Sobolev inequalities in the "gradient" setting. We can informally view this inequality as a type of dual to the log-Sobolev inequality that is stated in terms of measures rather than functions (cf. Problem 4.1 below).

Before we turn to the proof of Theorem 4.8, let us illustrate how it can be used to prove a well-known inequality for relative entropy.

Example 4.9 (Pinsker's inequality). Let $d(x, y):=\mathbf{1}_{x \neq y}$ be the trivial metric. Then $f \in \operatorname{Lip}(\mathbb{X})$ if and only if $\sup f-\inf f \leq 1$. Thus the Wasserstein distance in this case is none other than the total variation distance
$$
W_{1}(\mu, \nu)=\sup _{0 \leq f \leq 1}\left|\int f d \mu-\int f d \nu\right|=:\|\mu-\nu\|_{\mathrm{TV}}
$$

\footnotetext{
${ }^{2}$ Note that $\rho \in \mathcal{P}_{1}(\mathbb{X})$ if and only if $\int f d \rho<\infty$ for every $f \in \operatorname{Lip}(\mathbb{X})$.
}
(note that the quantity inside the supremum is invariant under adding a constant to $f$, so there is no loss in restricting to $0 \leq f \leq 1$ only).

Now recall from Hoeffding's Lemma 3.6 that $f(X)$ is $\frac{1}{4}\{\sup f-\inf f\}$ - subgaussian for every $f$ and $\mu$. Thus Theorem 4.8 implies that
$$
\|\mu-\nu\|_{\mathrm{TV}} \leq \sqrt{\frac{1}{2} D(\nu \| \mu)}
$$
for every $\mu, \nu$. This extremely useful result is known as Pinsker's inequality (which also provides additional intuition for the fact that $D(\nu \| \mu)$ can be viewed as a form of "closeness" between probability measures). Of course, we could have also gone in the converse direction: if we had given an independent proof of Pinsker's inequality (there are numerous such proofs), then we could have used Theorem 4.8 to provide an alternative proof of Hoeffding's lemma.

Let us now turn to the proof of Theorem 4.8. The key insight that is needed is that relative entropy is intimately related to moment generating functions; once this has been understood, the remainder of the proof of Theorem 4.8 is essentially trivial. The following result, which dates back to the earliest history of statistical mechanics, makes this idea precise.

\section*{Lemma 4.10 (Gibbs variational principle).}
$$
\log \mathbf{E}_{\mu}\left[e^{f}\right]=\sup _{\nu}\left\{\mathbf{E}_{\nu}[f]-D(\nu \| \mu)\right\} .
$$
Proof. We may assume $f$ is bounded above to avoid integrability problems (if not, apply the result to $f \wedge M$ and then take the supremum over $M$ ). Define
$$
d \tilde{\mu}=\frac{e^{f} d \mu}{\mathbf{E}_{\mu}\left[e^{f}\right]} .
$$
We have for $D(\nu \| \mu)<\infty$
$$
\begin{aligned}
\log \mathbf{E}_{\mu}\left[e^{f}\right]-D(\nu \| \tilde{\mu}) & =\log \mathbf{E}_{\mu}\left[e^{f}\right]-\int\left(\log \frac{d \nu}{d \tilde{\mu}}\right) d \nu \\
& =\log \mathbf{E}_{\mu}\left[e^{f}\right]-\int\left(\log \frac{d \nu}{d \mu}\right) d \nu+\int\left(\log \frac{d \tilde{\mu}}{d \mu}\right) d \nu \\
& =\mathbf{E}_{\nu}[f]-D(\nu \| \mu)
\end{aligned}
$$
Taking the supremum over $\nu$ on both sides yields the result. \(\square\)

Remark 4.11. Note that Lemma 3.15 can be reformulated as
$$
D(\nu \| \mu)=\sup \left\{\mathbf{E}_{\nu}[f]: \mathbf{E}_{\mu}\left[e^{f}\right]=1\right\}=\sup \left\{\mathbf{E}_{\nu}[f]-\log \mathbf{E}_{\mu}\left[e^{f}\right]\right\},
$$
where the sup is taken over functions $f$. Thus Lemma 4.10 is precisely the dual convex optimization problem to the variational formula for entropy.

We can now complete the proof of Theorem 4.8.
Proof (Theorem 4.8). By definition, the property 1 can be stated as
$$
\log \mathbf{E}_{\mu}\left[e^{\lambda\left\{f-\mathbf{E}_{\mu} f\right\}}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \quad \text { for all } \lambda \in \mathbb{R}, f \in \operatorname{Lip}(\mathbb{X}) .
$$
By Lemma 4.10, this is equivalent to
$$
\sup _{\lambda \in \mathbb{R}} \sup _{f \in \operatorname{Lip}(\mathbb{X})} \sup _{\nu}\left\{\lambda\left\{\mathbf{E}_{\nu} f-\mathbf{E}_{\mu} f\right\}-D(\nu \| \mu)-\frac{\lambda^{2} \sigma^{2}}{2}\right\} \leq 0 .
$$
Exchanging the order of the suprema and evaluating explicitly the suprema over $f$ and $\lambda$ yields that the above expression is equivalent to
$$
\sup _{\nu}\left\{\frac{W_{1}(\mu, \nu)^{2}}{2 \sigma^{2}}-D(\nu \| \mu)\right\} \leq 0,
$$
which is evidently an immediate reformulation of property 2. \(\square\)

Theorem 4.8 characterizes the subgaussian property of Lipschitz functions on an arbitrary but fixed metric space $(\mathbb{X}, d)$. It is important to emphasize that this is not in itself a "high-dimensional" result. As in the previous chapters, the crucial idea that will be needed to work in high dimension is a tensorization principle. In the following section, we will develop a different perspective on the inequality $W_{1}(\mu, \nu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ that will enable us to prove such a tensorization principle. This will provide us with a powerful tool to develop and understand dimension-free Lipschitz concentration inequalities.

\section*{Problems}
4.1 (Discrete log-Sobolev and Lipschitz concentration). One simple way to gain some insight into the inequality $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ is to note that it implies a sort of "dual" form of the discrete log-Sobolev inequality $\operatorname{Ent}\left[e^{\lambda f}\right] \leq \operatorname{Cov}\left[\lambda f, e^{\lambda f}\right]$ of Lemma 3.16 for Lipschitz functions.
\begin{itemize}
\item[a.] Show that $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ implies the inequality
$$
\operatorname{Cov}\left[\lambda f, e^{\lambda f}\right]^{2} \leq 2 \lambda^{2} \sigma^{2} \operatorname{Ent}\left[e^{\lambda f}\right] \mathbf{E}\left[e^{\lambda f}\right] \quad \text { for } \lambda \in \mathbb{R}, f \in \operatorname{Lip}(\mathbb{X}) \text {. }
$$
Hint: consider $d \nu=e^{\lambda f} d \mu / \mathbf{E}_{\mu}\left[e^{\lambda f}\right]$.
\item[b.] Use the above inequality together with the discrete log-Sobolev inequality of Lemma 3.16 to prove that $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ implies that $f(X)$ is $4 \sigma^{2}$-subgaussian for $X \sim \mu, f \in \operatorname{Lip}(\mathbb{X})$ (which agrees precisely with the result of Theorem 4.8 up to the suboptimal constant 4).
\end{itemize}
4.2 (Isoperimetric inequalities and concentration). There is an entirely different approach to investigating Lipschitz concentration properties that played an important role in the historical development of this area: the isoperimetric method. While we have avoided using this approach in this course, the method remains of fundamental importance in the development and understanding of new concentration phenomena. The goal of this problem is to develop some basic ideas surrounding this approach.

Let $(\mathbb{X}, d)$ be a metric space. The idea behind the isoperimetric method is not to investigate the tail behavior of functions directly, but rather to focus attention on the probabilities of sets. For any measurable set $A \subseteq \mathbb{X}$, define its $\varepsilon$-fattening as $A^{\varepsilon}:=\{x \in \mathbb{X}: d(x, A) \leq \varepsilon\}$. A statement of the form
$$
\mu\left(A^{\varepsilon}\right) \geq 1-C e^{-\varepsilon^{2} / 2 \sigma^{2}} \text { for all } \varepsilon \geq 0, A \subseteq \mathbb{X} \text { such that } \mu(A) \geq \frac{1}{2}
$$
is called an isoperimetric inequality. It states that almost every point in $\mathbb{X}$ is $\varepsilon$-close to a set of measure $\frac{1}{2}$. One way to interpret this result is geometrically: given any set $A$ with $\mu(A)=\frac{1}{2}$, the measure of its $\varepsilon$-boundary is $\mu\left(A^{\varepsilon} \backslash A\right) \approx \frac{1}{2}$; thus the boundary of the set contains almost as much mass as the interior of the set. Mathematical phenomena relating the size of a set to the size of its boundary are generally referred to as "isoperimetric problems."
\begin{itemize}
\item[a.] Suppose that the measure $\mu$ satisfies the above isoperimetric inequality. Show that we have the concentration inequality
$$
\mathbf{P}_{\mu}[f-\operatorname{med}(f) \geq t] \leq C e^{-t^{2} / 2 \sigma^{2}} \quad \text { for all } t \geq 0, f \in \operatorname{Lip}(\mathbb{X}) .
$$
Hint: consider the set $A=\{f \leq \operatorname{med}(f)\}$. Here $\operatorname{med}(f)$ denotes the median.
\item[b.] Conversely, show that the above isoperimetric inequality is implied by
$$
\mathbf{P}_{\mu}[f-\operatorname{med}(f) \geq t] \leq C e^{-t^{2} / 2 \sigma^{2}} \quad \text { for all } t \geq 0, f \in \operatorname{Lip}(\mathbb{X}) .
$$
Hint: consider $f(x)=d(x, A)$.
\end{itemize}
We have discovered the elementary fact that isoperimetric inequalities are equivalent to tail bounds for Lipschitz functions. However, unlike most of our previous results this course, the deviation here is from the median rather than from the mean. It turns out that deviation inequalities from the median and the mean are equivalent, however, up to constants. Whether deviation from the median or the mean is more useful depends on the application (see Problem 3.18 for a situation where the median provides useful insight).
\begin{itemize}
\item[c.] Suppose that the above isoperimetric inequality holds. Show that
$$
\operatorname{med}(f) \leq \mathbf{E}_{\mu} f+C \sigma \sqrt{\pi / 2}
$$
for all $f \in \operatorname{Lip}(\mathbb{X})$, and conclude that
$$
\mathbf{P}_{\mu}\left[f-\mathbf{E}_{\mu} f \geq t\right] \leq e^{C^{2} \pi / 4} e^{-t^{2} / 8 \sigma^{2}} \quad \text { for all } t \geq 0 \text {. }
$$
Hint: estimate $\mathbf{E}_{\mu}\left[(\operatorname{med}(f)-f)_{+}\right]$by integrating the tail bound.
\end{itemize}
\begin{itemize}
\item[d.] Conversely, suppose that for $f \in \operatorname{Lip}(\mathbb{X})$
$$
\mathbf{P}_{\mu}\left[f-\mathbf{E}_{\mu} f \geq t\right] \leq C e^{-t^{2} / 2 \sigma^{2}} \quad \text { for all } t \geq 0 .
$$
Show that this implies
$$
\mathbf{E}_{\mu} f \leq \operatorname{med}(f)+\sigma \sqrt{2 \log 2 C}
$$
for all $f \in \operatorname{Lip}(\mathbb{X})$, and conclude that
$$
\mathbf{P}_{\mu}[f-\operatorname{med}(f) \geq t] \leq 2 C e^{-t^{2} / 8 \sigma^{2}} \quad \text { for all } t \geq 0 .
$$
Hint: see Problem 3.18.
\end{itemize}

Finally, we develop a direct connection between Theorem 4.8 and isoperimetry.
\begin{itemize}
\item[e.] Suppose that $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ for all $\nu$. Argue that
$$
d(A, B) \leq W_{1}(\mu(\cdot \mid A), \mu(\cdot \mid B)) \leq \sqrt{2 \sigma^{2} \log (1 / \mu(A))}+\sqrt{2 \sigma^{2} \log (1 / \mu(B))}
$$
for any disjoint sets $A, B \subseteq \mathbb{X}$.
\item[f.] Applying the above result to $B=\mathbb{X} \backslash A^{\varepsilon}$, argue that
$$
\mu\left(A^{\varepsilon}\right) \geq 1-2 e^{-\varepsilon^{2} / 8 \sigma^{2}} \text { for all } \varepsilon \geq 0, A \subseteq \mathbb{X} \text { such that } \mu(A) \geq \frac{1}{2} .
$$
Thus $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ yields directly an isoperimetric inequality.
\end{itemize}

\subsection*{4.2 Transportation inequalities and tensorization}

In the previous section, we have introduced the fundamental inequality $W_{1}(\nu, \mu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)}$ as a characterization of the Lipschitz concentration property on a fixed metric space. However, for this result to be useful in high dimension, we must understand whether it is possible to tensorize inequalities of this type. It turns out that there is indeed a tensorization principle that is extremely useful in this setting, but this is far from obvious from the formulation developed in the previous section. In order to develop this idea, it will prove to be necessary to formulate these inequalities in a different manner in terms of optimal transportation. We will presently develop this connection, and the tensorization principle that follows from it.

Optimal transportation is concerned with the classical notion of coupling. Recall that a coupling of probability measures of $\mu, \nu$ is any joint distribution of random variables $(X, Y)$ with marginal distributions $X \sim \mu$ and $Y \sim \nu$. Of course, there exist many different couplings for given $\mu, \nu$.

Definition 4.12 (Coupling). Let $\mu, \nu$ be two probability measures, and let
$$
\mathcal{C}(\mu, \nu):=\{\operatorname{Law}(X, Y): X \sim \mu, Y \sim \nu\} .
$$
Any probability measure $\mathbf{M} \in \mathcal{C}(\mu, \nu)$ is called a coupling of $\mu, \nu$.

Let $f \in \operatorname{Lip}(\mathbb{X})$. Then for any $\mathbf{M} \in \mathcal{C}(\mu, \nu)$, we have
$$
\left|\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f\right|=\left|\mathbf{E}_{\mathbf{M}}[f(X)-f(Y)]\right| \leq \mathbf{E}_{\mathbf{M}}[d(X, Y)] .
$$
In particular, we obtain the elementary inequality
$$
W_{1}(\mu, \nu) \leq \inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)] .
$$
That is, the Wasserstein distance is controlled by the smallest expected distance between random variables $X, Y$ such that $X \sim \mu$ and $Y \sim \mu$. The latter optimization over couplings is called an optimal transportation problem. The name derives not from viewing $\mu, \nu$ as probabilities but rather as distributions of mass, for example, in a sandpile: the optimal transportation problem tells us how to transform one sandpile into another sandpile in a manner that minimizes the total distance we need to transport the grains of sand.

Remarkably, it turns out that nothing is lost in estimating the Wasserstein distance by an optimal transportation cost, under mild technical conditions. This is the statement of the following classical result.

Theorem 4.13 (Monge-Kantorovich duality). We have
$$
W_{1}(\mu, \nu)=\sup _{f \in \operatorname{Lip}(\mathbb{X})}\left|\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f\right|=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)]
$$
for all probability measures $\mu, \nu \in \mathcal{P}_{1}(\mathbb{X})$ on a separable metric space $(\mathbb{X}, d)$.
To avoid getting distracted by technicalities, we will prove Theorem 4.13 here in the discrete setting. The full intuition arises here, and the extension to the continuous case is an exercise in approximation (Problem 4.3).

Proof (Discrete case). Let $\mu, \nu$ be probabilities on the finite set $\mathbb{X}=\{1, \ldots, p\}$. The optimal transportation problem can evidently be phrased as follows:
$$
\begin{array}{cl}
\operatorname{Minimize}_{M} & \sum_{i, j=1}^{p} d(i, j) M(i, j) \\
\text { Subject to: } & M(i, j) \geq 0,1 \leq i, j \leq p \\
& \sum_{j=1}^{p} M(i, j)=\mu(i), 1 \leq i \leq p \\
& \sum_{i=1}^{p} M(i, j)=\nu(j), 1 \leq j \leq p
\end{array}
$$
This is nothing other than a standard linear programming problem. The dual linear programming problem corresponding to this primary problem is
$$
\begin{array}{ll}
\underset{f, g}{\text { Maximize: }} & \sum_{i=1}^{p} f(i) \mu(i)+\sum_{j=1}^{p} g(j) \nu(j) \\
\text { Subject to: } & f(i)+g(j) \leq d(i, j), 1 \leq i, j \leq p .
\end{array}
$$
By the strong duality theorem of linear programming, the optimal values of these two optimization problems coincide, so we have proved
$$
\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)]=\sup \left\{\mathbf{E}_{\mu} f+\mathbf{E}_{\nu} g: f(x)+g(y) \leq d(x, y) \forall x, y\right\}=:(*) .
$$
We must now show that the expression $(*)$ on the right-hand side coincides with the Wasserstein distance. Here we need to use the fact that $d$ is a metric (so far, we only used that $d$ is a nonnegative weight function!) To this end, note that $f, g$ satisfy $f(x)+g(y) \leq d(x, y)$ for all $x, y$ if and only if
$$
f(x) \leq \tilde{f}(x):=\inf _{z}\{d(x, z)-g(z)\} \leq-g(x) \quad \text { for all } x \text {. }
$$
Moreover, $\tilde{f} \in \operatorname{Lip}(\mathbb{X})$ as
$$
\tilde{f}(x)-\tilde{f}(y) \leq \sup _{z}\{d(x, z)-d(y, z)\} \leq d(x, y) .
$$
It follows immediately that
$$
\mathbf{E}_{\mu} f+\mathbf{E}_{\nu} g \leq \mathbf{E}_{\mu} \tilde{f}-\mathbf{E}_{\nu} \tilde{f} \leq W_{1}(\mu, \nu)
$$
whenever $f(x)+g(y) \leq d(x, y)$ for all $x, y$. Thus we have shown $(*) \leq W_{1}(\mu, \nu)$, while $(*) \geq W_{1}(\mu, \nu)$ holds trivially (restrict the supremum to $g=-f$ ). \(\square\)

The separability assumption of Theorem 4.13 is not entirely innocuous. For example, the trivial metric $d(x, y)=\mathbf{1}_{x \neq y}$ considered in Example 4.9 is not separable (unless $\mathbb{X}$ is discrete), yet Monge-Kantorovich duality still holds in this case. As this is both an important example and an interesting illustration, let us provide here a direct proof of Monge-Kantorovich duality for the trivial metric. It is in fact possible to obtain a more general version of Theorem 4.13 that contains both separable metrics and the trivial metric as special cases, but this will not be needed for our purposes.

Example 4.14 (Total variation). Let $d(x, y)=\mathbf{1}_{x \neq y}$ be the trivial metric. We have seen in Example 4.9 that in this case the Wasserstein distance coincides with the total variation distance, so that Monge-Kantorovich duality reads
$$
\|\mu-\nu\|_{\mathrm{TV}}=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{M}[X \neq Y] .
$$
That is, the total variation distance between $\mu, \nu$ is the minimal probability that random variables $X \sim \mu$ and $Y \sim \nu$ do not coincide. We will presently give a direct proof of this fundamental result. As
$$
\|\mu-\nu\|_{\mathrm{TV}}=\sup _{0 \leq f \leq 1}\left|\mathbf{E}_{\mathbf{M}}[f(X)-f(Y)]\right| \leq \mathbf{M}[X \neq Y]
$$
holds trivially for every $\mathbf{M} \in \mathcal{C}(\mu, \nu)$, it suffices to construct an optimal coupling that attains equality (in contrast, Theorem 4.13 is not constructive).

To construct an optimal coupling, let us assume that we can write $d \mu=$ $f d \rho$ and $d \nu=g d \rho$ for some reference measure $\rho$ and densities $f, g$ (this entails no loss of generality, as we can always choose $\rho=\mu+\nu$ ). The idea is now to decompose $\mu$ and $\nu$ into a "common part" and "disjoint parts." We can then construct a coupling by letting either $X=Y$ be drawn from the common part, or drawing $X$ and $Y$ independently from the disjoint parts, with the probabilities chosen appropriately so that this is a coupling. To be precise, let us define the "common part" $\eta$ and the "disjoint parts" $\tilde{\mu}, \tilde{\nu}$ as
$$
d \eta:=\{f \wedge g\} d \rho, \quad d \tilde{\mu}:=\{f-f \wedge g\} d \rho, \quad d \tilde{\nu}:=\{g-f \wedge g\} d \rho .
$$
Then $\eta, \tilde{\mu}, \tilde{\nu}$ are all positive measures, $\mu=\tilde{\mu}+\eta, \nu=\tilde{\nu}+\eta$, and $\tilde{\mu}, \tilde{\nu}$ have disjoint supports. This construction is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-089.jpg?height=428&width=947&top_left_y=946&top_left_x=275)
We now define the probability measure $\mathbf{M}$ as
$$
\mathbf{M}(d x, d y)=\eta(d x) \delta_{x}(d y)+\frac{\tilde{\mu}(d x) \tilde{\nu}(d y)}{1-\eta(\mathbb{X})}
$$
(here $\delta_{x}$ denotes the point mass at $x$ ). It is readily verified that $\mathbf{M} \in \mathcal{C}(\mu, \nu)$ by construction. Moreover, as $\tilde{\mu}, \tilde{\nu}$ have disjoint supports, we have
$$
\mathbf{M}[X \neq Y]=1-\eta(\mathbb{X})=\int\{f-f \wedge g\} d \rho
$$
But note that
$$
\int\{f-f \wedge g\} d \rho=\int(f-g)_{+} d \rho=\sup _{0 \leq h \leq 1} \int h\{f-g\} d \rho=\|\mu-\nu\|_{\mathrm{TV}}
$$
Thus we have constructed an optimal coupling that attains the infimum in the Monge-Kantorovich duality formula for total variation distance.

We now conclude our detour through the optimal transportation problem and return to the investigation of concentration. By virtue of Monge-Kantorovich duality, it evidently follows from Theorem 4.8 that $f(X)$ is $\sigma^{2}$ -subgaussian for every $f \in \operatorname{Lip}(\mathbb{X})$ and $X \sim \mu$ if and only if
$$
W_{1}(\mu, \nu)=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)] \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)} \quad \text { for all } \nu .
$$
Inequalities of this type are called transportation cost inequalities. While we have previously formulated them without any reference to transportation, it turns out that the formulation in terms of optimal transportation is crucial in order to develop a suitable tensorization principle. This is our next goal.

How might we expect Lipschitz concentration to tensorize? It is not even entirely clear what is meant. Let $\mu_{i}$ be a probability measure on $\left(\mathbb{X}_{i}, d_{i}\right)$ for $i=1, \ldots, n$, such that each $\mu_{i}$ satisfies the transportation cost inequality
$$
W_{1}\left(\nu, \mu_{i}\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)} \text { for all } \nu \text {. }
$$
We would like to deduce that the product measure $\mu_{1} \otimes \cdots \otimes \mu_{n}$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$ satisfies a Lipschitz concentration property, that is, that
$$
W_{1}\left(\nu, \mu_{1} \otimes \cdots \otimes \mu_{n}\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} \quad \text { for all } \nu .
$$
However, to even make sense of this statement, we must first specify a metric $d$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$. For example, one might be interested in working with the $\ell_{1}$-metric $d(x, y)=d_{1}\left(x_{1}, y_{1}\right)+\cdots+d\left(x_{n}, y_{n}\right)$, or with the $\ell_{2}$-metric $d(x, y)=\left\{d_{1}\left(x_{1}, y_{1}\right)^{2}+\cdots+d_{n}\left(x_{n}, y_{n}\right)^{2}\right\}^{1 / 2}$, or with any other suitable combination. Ultimately, however, the appropriate choice of metric will be dictated by whether we are able to prove a tensorization principle. As will become clear in the sequel, we can prove different forms of tensorization in product spaces (i.e., for different definitions of the metric $d$ ) by using different types of transportation cost inequalities. It is therefore fruitful, rather than considering one specific setting, to prove a tensorization principle for a rather general class of transportation cost inequalities. The following theorem does precisely that. Once its power has been understood, it will be straightforward to interpret the behavior of different transportation cost inequalities in high dimension.

Theorem 4.15 (Marton). Let $\varphi: \mathbb{R}_{+} \rightarrow \mathbb{R}_{+}$be a convex function, and let $w_{i}: \mathbb{X}_{i} \times \mathbb{X}_{i} \rightarrow \mathbb{R}_{+}$be positive weight function. Suppose that for $i=1, \ldots, n$
$$
\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{i}, \nu\right)} \varphi\left(\mathbf{E}_{\mathbf{M}}\left[w_{i}(X, Y)\right]\right) \leq 2 \sigma^{2} D\left(\nu \| \mu_{i}\right) \quad \text { for all } \nu .
$$
Then we have
$$
\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right)} \sum_{i=1}^{n} \varphi\left(\mathbf{E}_{\mathbf{M}}\left[w_{i}\left(X_{i}, Y_{i}\right)\right]\right) \leq 2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right) \quad \text { for all } \nu .
$$

The transportation cost inequality $W_{1}\left(\mu_{i}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)}$ corresponds to the assumption of Theorem 4.15 with $\varphi(x)=x^{2}$ and $w_{i}(x, y)=d_{i}(x, y)$. However, the quantity on the left-hand side of the "tensorized" inequality
$$
\left[\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right)} \sum_{i=1}^{n} \mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)\right]^{2}\right]^{1 / 2} \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)}
$$
is not itself a Wasserstein distance. We must therefore take an extra step to use this general tensorization principle. For example, if we define
$$
d_{c}(x, y):=\sum_{i=1}^{n} c_{i} d_{i}\left(x_{i}, y_{i}\right),
$$
the weighted $\ell_{1}$-metric on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$, we obtain the following.
Corollary 4.16. Suppose that the transportation cost inequality
$$
W_{1}\left(\mu_{i}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)} \quad \text { for all } \nu
$$
holds for $\mu_{i}$ on $\left(\mathbb{X}_{i}, d_{i}\right)$ for $i=1, \ldots, n$. Then the transportation cost inequality
$$
W_{1}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} \quad \text { for all } \nu
$$
holds for $\mu_{1} \otimes \cdots \otimes \mu_{n}$ on $\left(\mathbb{X}_{1} \times \cdots \mathbb{X}_{n}, d_{c}\right)$ whenever $\sum_{i=1}^{n} c_{i}^{2}=1$.
Proof. For probability measures $\nu, \rho$ on $\left(\mathbb{X}_{1} \times \cdots \mathbb{X}_{n}, d_{c}\right)$, we have
$$
W_{1}(\nu, \rho)=\inf _{\mathbf{M} \in \mathcal{C}(\nu, \rho)} \sum_{i=1}^{n} c_{i} \mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)\right] \leq\left[\inf _{\mathbf{M} \in \mathcal{C}(\nu, \rho)} \sum_{i=1}^{n} \mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)\right]^{2}\right]^{1 / 2}
$$
by the Cauchy-Schwarz inequality (as $\sum_{i=1}^{n} c_{i}^{2}=1$ ). The result now follows from Theorem 4.15 with $\varphi(x)=x^{2}$ and $w_{i}(x, y)=d_{i}(x, y)$. \(\square\)

Corollary 4.16 yields immediately another proof of McDiarmid's inequality.
Example 4.17 (McDiarmid's inequality). The trivial metric $d_{i}(x, y)=\mathbf{1}_{x \neq y}$ on $\mathbb{X}_{i}$ satisfies the transportation cost inequality $W_{1}(\mu, \nu) \leq\left\{\frac{1}{2} D(\nu \| \mu)\right\}^{1 / 2}$ by Pinsker's inequality (Example 4.9). Therefore, by Corollary 4.16, we have
$$
W_{1}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{\frac{1}{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)}
$$
on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$ with respect to the weighted Hamming distance $d_{c}(x, y)=$ $\sum_{i=1}^{n} c_{i} \mathbf{1}_{x_{i} \neq y_{i}}$. Thus Theorem 4.8 yields precisely the Lipschitz formulation of McDiarmid's inequality discussed in Example 4.4.

By using the Cauchy-Schwarz inequality as in Corollary 4.16, the tensorization principle of Theorem 4.15 yields dimension-free concentration inequalities in terms of weighted $\ell_{1}$-metrics. In the next section, we will use a more refined version of the argument that led to the transportation proof of McDiarmid's inequality to prove Talagrand's concentration inequality, which is a crucial improvement over McDiarmid's inequality in terms of "one-sided differences" that makes it possible to obtain lower tail bounds in many situations where a direct application of the log-Sobolev machinery fails.

On the other hand, Corollary 4.16 does not capture dimension-free concentration with respect to $\ell_{2}$-metrics, such as we have seen in the case of Gaussian concentration. It turns out that not every probability measure $\mu$ tensorizes in an $\ell_{2}$-fashion. Nonetheless, by using Theorem 4.15 in a different manner, we will be able to completely characterize measures $\mu$ for which this is the case using transportation cost inequalities. This will be discussed in detail in section 4.4 below, and we postpone further discussion until then.

The remainder of this section is devoted to the proof of Theorem 4.15. The first step in the proof will be based on the following elementary property.

Lemma 4.18 (Chain rule for relative entropy). Let M, N be probability measures that define the joint distribution of random variables $X, Y$. Then
$$
\begin{aligned}
& D(\mathbf{M}\{X, Y \in \cdot\} \| \mathbf{N}\{X, Y \in \cdot\})= \\
& D(\mathbf{M}\{X \in \cdot\} \| \mathbf{N}\{X \in \cdot\})+\mathbf{E}_{\mathbf{M}}[D(\mathbf{M}\{Y \in \cdot \mid X\} \| \mathbf{N}\{Y \in \cdot \mid X\})] .
\end{aligned}
$$
Proof. It is readily verified for $\mathbf{M} \ll \mathbf{N}$ that
$$
\frac{d \mathbf{M}\{X, Y \in \cdot\}}{d \mathbf{N}\{X, Y \in \cdot\}}=\frac{d \mathbf{M}\{X \in \cdot\}}{d \mathbf{N}\{X \in \cdot\}} \frac{d \mathbf{M}\{Y \in \cdot \mid X\}}{d \mathbf{N}\{Y \in \cdot \mid X\}}
$$
by definition of the Radon-Nikodym density (this is the Bayes formula). Thus
$$
\begin{aligned}
& D(\mathbf{M}\{X, Y \in \cdot\} \| \mathbf{N}\{X, Y \in \cdot\})= \\
& \mathbf{E}_{\mathbf{M}}\left[\log \frac{d \mathbf{M}\{X \in \cdot\}}{d \mathbf{N}\{X \in \cdot\}}\right]+\mathbf{E}_{\mathbf{M}}\left[\mathbf{E}_{\mathbf{M}}\left[\left.\log \frac{d \mathbf{M}\{Y \in \cdot \mid X\}}{d \mathbf{N}\{Y \in \cdot \mid X\}} \right\rvert\, X\right]\right],
\end{aligned}
$$
and the conclusion follows from the definition of relative entropy. \(\square\)

We now complete the proof of Theorem 4.15.
Proof (Theorem 4.15). The case $n=1$ is trivial as the conclusion coincides with the assumption. We will proceed with the proof by induction on $n$. That is, let us suppose that the result has been proved for the case $n=k$. We presently show that this implies the result holds also for the case $n=k+1$.

Fix for the time being a probability measure $\nu$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{k+1}$. Let $\nu^{(k)}$ be the marginal of $\nu$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{k}$, and let $\nu_{X_{1}, \ldots, X_{k}}$ be a version of the regular conditional probability $\mathbf{P}\left[X_{k+1} \in \cdot \mid X_{1}, \ldots, X_{k}\right]$. Then
$$
D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{k+1}\right)=D\left(\nu^{(k)} \| \mu_{1} \otimes \cdots \otimes \mu_{k}\right)+\mathbf{E}_{\nu}\left[D\left(\nu_{X_{1}, \ldots, X_{k}} \| \mu_{k+1}\right)\right]
$$
by the chain rule for relative entropy. We can now apply the induction hypothesis to the first term on the right and the assumption of the Theorem to the second term on the right. In particular, by the induction hypothesis
$$
2 \sigma^{2} D\left(\nu^{(k)} \| \mu_{1} \otimes \cdots \otimes \mu_{k}\right) \geq \inf _{\mathbf{M} \in \mathbb{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k}, \nu^{(k)}\right)} \sum_{i=1}^{k} \varphi\left(\mathbf{E}_{\mathbf{M}}\left[w_{i}\left(X_{i}, Y_{i}\right)\right]\right),
$$
while by the assumption of the Theorem
$$
2 \sigma^{2} D\left(\nu_{y_{1}, \ldots, y_{k}} \| \mu_{k+1}\right) \geq \inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{k+1}, \nu_{y_{1}, \ldots, y_{k}}\right)} \varphi\left(\mathbf{E}_{\mathbf{M}}\left[w_{k+1}(X, Y)\right]\right) .
$$
Fix $\varepsilon>0$, and choose an $\varepsilon$-minimizer $\mathbf{M}^{(k)} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k}, \nu^{(k)}\right)$ in the first inequality and an $\varepsilon$-minimizer $\mathbf{M}_{y_{1}, \ldots, y_{k}} \in \mathcal{C}\left(\mu_{k+1}, \nu_{y_{1}, \ldots, y_{k}}\right)$ in the second inequality for every choice of $y_{1}, \ldots, y_{k}$. Then we have shown that
$$
\begin{aligned}
& 2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{k+1}\right) \geq \\
& \sum_{i=1}^{k} \varphi\left(\mathbf{E}_{\mathbf{M}^{(k)}}\left[w_{i}\left(X_{i}, Y_{i}\right)\right]\right)+\varphi\left(\mathbf{E}_{\mathbf{M}^{(k)}}\left[\mathbf{E}_{\mathbf{M}_{Y_{1}, \ldots, Y_{k}}}\left[w_{k+1}\left(X_{k+1}, Y_{k+1}\right)\right]\right]\right)-2 \varepsilon,
\end{aligned}
$$
where we have used convexity of $\varphi$ and that $\left(Y_{1}, \ldots, Y_{k}\right) \sim \nu^{(k)}$ under $\mathbf{M}^{(k)}$.
We now construct a coupling $\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k+1}, \nu\right)$ by sticking together the couplings $\mathbf{M}^{(k)}$ and $\mathbf{M}_{y_{1}, \ldots, y_{k}}$. To be precise, define M such that
$$
\begin{aligned}
& \mathbf{M}\left[X_{1}, \ldots, X_{k}, Y_{1}, \ldots, Y_{k} \in \cdot\right]=\mathbf{M}^{(k)} \\
& \mathbf{M}\left[X_{k+1}, Y_{k+1} \in \cdot \mid X_{1}, \ldots, X_{k}, Y_{1}, \ldots, Y_{k}\right]=\mathbf{M}_{Y_{1}, \ldots, Y_{k}} .
\end{aligned}
$$
It is readily verified that $\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k+1}, \nu\right)$, so by the above inequality
$$
2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{k+1}\right) \geq \inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k+1}, \nu\right)} \sum_{i=1}^{k+1} \varphi\left(\mathbf{E}_{\mathbf{M}}\left[w_{i}\left(X_{i}, Y_{i}\right)\right]\right)-2 \varepsilon .
$$
As $\varepsilon>0$ and $\nu$ were arbitrary, the proof for the case $n=k+1$ is complete. \(\square\)

Remark 4.19. There is a minor technical issue that we have ignored in the above proof. We selected an $\varepsilon$-minimizer $\mathbf{M}_{y_{1}, \ldots, y_{k}}$ independently for every choice of $y_{1}, \ldots, y_{k}$, but in order for the remaining computations to make sense we must ensure that $\mathbf{M}_{y_{1}, \ldots, y_{k}}$ depends on $y_{1}, \ldots, y_{k}$ in a measurable fashion. However, this purely technical issue can be resolved using standard measurable selection arguments in any standard Borel space.

\section*{Problems}
4.3 (Monge-Kantorovich duality: continuous case). We have stated Theorem 4.13 in the setting where $(\mathbb{X}, d)$ is a separable metric space. However, we only provided a proof for the case where $\mathbb{X}$ is a finite set. The goal of this problem is to work through the approximations needed to deduce the general result from the discrete case. To avoid confusion, define
$$
T_{1}(\mu, \nu):=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)] .
$$
Our aim is to show that $T_{1}(\mu, \nu)=W_{1}(\mu, \nu)$.
\begin{itemize}
\item[a.] Prove that $T_{1}$ is a metric on $\mathcal{P}_{1}(\mathbb{X})$.
Hint: to prove $T_{1}(\mu, \nu) \leq T_{1}(\mu, \rho)+T_{1}(\nu, \rho)$, choose $\varepsilon$-optimal couplings $\mathbf{M}_{1}, \mathbf{M}_{2}$ in the definitions of $T_{1}(\mu, \rho), T_{1}(\nu, \rho)$ and consider $\mathbf{M}[X, Y, Z \in \cdot]$ defined by $\mathbf{M}[X, Y \in \cdot]=\mathbf{M}_{1}$ and $\mathbf{M}[Z \in \cdot \mid X, Y]=\mathbf{M}_{2}[X \in \cdot \mid Y]$.
\item[b.] For every $k \in \mathbb{N}$, construct disjoint sets $B_{n}^{k} \subseteq \mathbb{X}$ as follows:
$$
B_{1}^{k}=\left\{x \in \mathbb{X}: d\left(x, x_{1}\right)<2^{-k}\right\}, \quad B_{n}^{k}=\left\{x \in \mathbb{X}: d\left(x, x_{n}\right)<2^{-k}\right\} \backslash \bigcup_{i=1}^{n-1} B_{i}^{k},
$$
where $\left\{x_{n}: n \in \mathbb{N}\right\}$ is a countable dense subset of $\mathbb{X}$. Choose an arbitrary point $y_{n}^{k} \in B_{n}^{k}$ for every $n, k$. For any $\mu \in \mathcal{P}_{1}(\mathbb{X})$, we now define
$$
\mu_{k}=\sum_{n=1}^{\infty} \mu\left(B_{n}^{k}\right) \delta_{y_{n}^{k}} .
$$
Show that we have $W_{1}\left(\mu_{k}, \mu\right) \leq T_{1}\left(\mu_{k}, \mu\right) \leq 2^{-k}$ for all $k \in \mathbb{N}$.
\item[c.] Show that the above construction can be modified such that $\mu_{k}$ has finite (rather than countable) support for all $k \in \mathbb{N}$, and $T_{1}\left(\mu_{k}, \mu\right) \rightarrow 0$ as $k \rightarrow \infty$.
\item[d.] Conclude using the already proved discrete case of Theorem 4.13 that the conclusion extends to the case where $(\mathbb{X}, d)$ is any separable metric space.
\end{itemize}
4.4 (Monge-Kantorovich duality on $\mathbb{R}$ ). In many cases, explicit computation of the Wasserstein distance is impossible. However, there is an explicit expression for the Wasserstein distance on the real line $(\mathbb{R},|\cdot|)$ :
$$
W_{1}(\mu, \nu)=\int_{-\infty}^{\infty}|F(t)-G(t)| d t,
$$
where $F(t)=\mathbf{P}_{\mu}[X \leq t]$ and $G(t)=\mathbf{P}_{\nu}[X \leq t]$ denote the cumulative distribution functions of $\mu$ and $\nu$, respectively.
\begin{itemize}
\item[a.] Show that for smooth functions $f$ with compact support
$$
\int f d \mu=-\int_{-\infty}^{\infty} f^{\prime}(t) F(t) d t
$$
\item[b.] Use the previous part to prove the explicit expression for $W_{1}(\mu, \nu)$.
\item[c.] By Monge-Kantorovich duality, we obtain
$$
\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[|X-Y|]=\int_{-\infty}^{\infty}|F(t)-G(t)| d t .
$$
Find an explicit construction for the optimal coupling $\mathbf{M}$.
Hint: let $U \sim$ Uniform[ 0,1 ]. Then $F^{-1}(U) \sim \mu$ and $G^{-1}(U) \sim \nu$.
\end{itemize}
4.5 (Concentration for Markov chains). The transportation method can be useful for obtaining concentration results for dependent random variables. The goal of this problem is to develop the simplest possible example of this kind. Let $X_{1}, \ldots, X_{n}$ be a Markov chain with transition kernels
$$
\mathbf{P}\left[X_{k} \in A \mid X_{1}, \ldots, X_{k-1}\right]=Q_{k}\left(X_{k-1}, A\right) .
$$
We will assume that the chain satisfies the Doeblin condition
$$
\left\|Q_{k}(x, \cdot)-Q_{k}\left(x^{\prime}, \cdot\right)\right\|_{\mathrm{TV}} \leq 1-\alpha \text { for all } x, x^{\prime}
$$
for some $\alpha>0$. Even though $X_{1}, \ldots, X_{n}$ are not independent (we denote their joint distribution as $\mu$ ), we can still obtain a transportation cost inequality by adapting the proof of the tensorization principle of Theorem 4.15.
\begin{itemize}
\item[a.] Let $\rho_{1}, \rho_{2}, \rho_{3}$ be probability distributions on the same space. Show that there exists a joint distribution $\mathbf{M}$ of random variables $X, Y, Z$ such that
$$
\mathbf{M}[X \in \cdot]=\rho_{1}, \quad \mathbf{M}[Y \in \cdot]=\rho_{2}, \quad \mathbf{M}[Z \in \cdot]=\rho_{3},
$$
and such that
$$
\mathbf{M}[X \neq Y]=\left\|\rho_{1}-\rho_{2}\right\|_{\mathrm{TV}}, \quad \mathbf{M}[Y \neq Z]=\left\|\rho_{2}-\rho_{3}\right\|_{\mathrm{TV}} .
$$
Hint: this is similar to part a. of Problem 4.3.
\item[b.] Let $\nu$ be any distribution of random variables $Y_{1}, \ldots, Y_{n}$. Construct the probability measure $\mathbf{M}$ such that $Z_{k}=\left(X_{k}, \tilde{X}_{k}, Y_{k}\right), k \leq n$ satisfy
$$
\begin{aligned}
\mathbf{M}\left[X_{k} \in \cdot \mid Z_{1}, \ldots, Z_{k-1}\right] & =Q_{k}\left(X_{k-1}, A\right), \\
\mathbf{M}\left[\tilde{X}_{k} \in \cdot \mid Z_{1}, \ldots, Z_{k-1}\right] & =Q_{k}\left(Y_{k-1}, A\right), \\
\mathbf{M}\left[Y_{k} \in \cdot \mid Z_{1}, \ldots, Z_{k-1}\right] & =\nu\left(Y_{k} \in \cdot \mid Y_{1}, \ldots, Y_{k-1}\right),
\end{aligned}
$$
and
\end{itemize}
$$
\begin{aligned}
\mathbf{M}\left[X_{k} \neq \tilde{X}_{k} \mid Z_{1}, \ldots, Z_{k-1}\right] & =\left\|Q_{k}\left(X_{k-1}, \cdot\right)-Q_{k}\left(Y_{k-1}, \cdot\right)\right\|_{\mathrm{TV}}, \\
\mathbf{M}\left[\tilde{X}_{k} \neq Y_{k} \mid Z_{1}, \ldots, Z_{k-1}\right] & =\left\|Q_{k}\left(Y_{k-1}, \cdot\right)-\nu\left(Y_{k} \in \cdot \mid Y_{1}, \ldots, Y_{k-1}\right)\right\|_{\mathrm{TV}} .
\end{aligned}
$$
Show that
$$
\begin{aligned}
& \mathbf{M}\left[X_{k} \neq Y_{k} \mid Z_{1}, \ldots, Z_{k-1}\right] \\
& \quad \leq \sqrt{\frac{1}{2} D\left(\nu\left(Y_{k} \in \cdot \mid Y_{1}, \ldots, Y_{k-1}\right) \| Q_{k}\left(Y_{k-1}, \cdot\right)\right)}+(1-\alpha) \mathbf{1}_{X_{k-1} \neq Y_{k-1}} .
\end{aligned}
$$
\begin{itemize}
\item[c.] Now adapt the proof of Theorem 4.15 to show that
$$
\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \frac{\alpha}{\sqrt{n}} \sum_{k=1}^{n} \mathbf{M}\left[X_{k} \neq Y_{k}\right] \leq \sqrt{\frac{1}{2} D(\nu \| \mu)} \quad \text { for all } \nu,
$$
and deduce an extension of McDiarmid's inequality in the present setting (in the case of equal weights). The independent case is recovered if $\alpha=1$.
\end{itemize}

\subsection*{4.3 Talagrand's concentration inequality}

Up to this point, the metric perspective and the transportation method did not yield any new results beyond a complementary point of view on the concentration phenomenon. In the present section, however, we will see that the metric approach to concentration allows us to prove new concentration results that were not accessible by the methods we have developed so far.

Let $X_{1}, \ldots, X_{n}$ be independent. To understand the issue at hand, let us once more consider McDiarmid's inequality. One way to phrase it is as follows:
$$
\begin{aligned}
& \left\|D_{i} f\right\|_{\infty} \leq c_{i} \text { for } 1 \leq i \leq n \quad \Longrightarrow \\
& \mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq e^{-2 t^{2} / \sum_{i=1}^{n} c_{i}^{2}} \text { for } t \geq 0 .
\end{aligned}
$$
We proved this result in three different ways: using the martingale method, the transportation method, and the entropy method. The latter method, however, was able to produce much stronger results in terms of one-sided differences. For example, we obtained in Theorem 3.18 the one-sided bound
$$
\begin{aligned}
& D_{i}^{-} f(x) \leq c_{i}(x) \text { for } 1 \leq i \leq n \quad \Longrightarrow \\
& \mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq e^{-t^{2} / 4\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty}} \text { for } t \geq 0 .
\end{aligned}
$$
This is often a crucial improvement over McDiarmid's inequality. Unfortunately, while McDiarmid's inequality is a subgaussian inequality (it gives both an upper and a lower tail bound by applying the bound to $f$ and $-f$ ), the one-sided result obtained by the entropy method can only give an upper tail bound and not a lower tail bound in terms of the one-sided differences $D_{i}^{-} f$ (as $D_{i}^{-}(-f) \neq-D_{i}^{-} f$ ). There are many situations in which one can control
$D_{i}^{-} f$ only (cf. Example 3.19), and we have not yet developed any tool that can yield the subgaussian property in such cases.

The aim of this section is to investigate the one-sided difference inequality from the perspective of Lipschitz concentration. What type of Lipschitz property does the one-sided bound correspond to? For McDiarmid's inequality, the property $\left\|D_{i}\right\|_{\infty} \leq c_{i}$ for all $i$ is equivalent to the Lipschitz property
$$
f(x)-f(y) \leq \sum_{i=1}^{n} c_{i} \mathbf{1}_{x_{i} \neq y_{i}} \quad \text { for all } x, y \text {. }
$$
If we relax the assumption to $D_{i}^{-}(x) \leq c_{i}(x)$ for all $i, x$, it is therefore natural to consider the analogous "one-sided Lipschitz property"
$$
f(x)-f(y) \leq \sum_{i=1}^{n} c_{i}(x) \mathbf{1}_{x_{i} \neq y_{i}} \quad \text { for all } x, y \text {. }
$$
It is easily seen that the latter property does indeed imply $D_{i}^{-} f(x) \leq c_{i}(x)$. However, the converse is not true: the one-sided Lipschitz property is strictly stronger than control on the one-sided gradient. While the two assumptions can often be verified in the same manner in applications, the one-sided gradient bound is not naturally expressed as a Lipschitz property, while the one-sided Lipschitz property is not naturally expressed as a gradient.

We have thus arrived at a fork in the road where the perspective of the present chapter diverges from the perspective developed in the previous chapters. To exploit the one-sided Lipschitz property, we will use the transportation method to derive an important concentration inequality due to Talagrand. The remarkable aspect of this result is that it yields the full subgaussian property (i.e., an upper and lower tail bound) even though only a one-sided assumption was imposed. This makes it possible to obtain lower tails in many examples that were out of reach of the theory developed in the previous chapter.

Theorem 4.20 (Talagrand). Let $X_{1}, \ldots, X_{n}$ be independent, and suppose
$$
f(x)-f(y) \leq \sum_{i=1}^{n} c_{i}(x) \mathbf{1}_{x_{i} \neq y_{i}} \quad \text { for all } x, y .
$$
Then $f\left(X_{1}, \ldots, X_{n}\right)$ is $\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty}$-subgaussian.
Remark 4.21. As the one-sided Lipschitz assumption implies $D_{i}^{-} f(x) \leq c_{i}(x)$, the upper tail bound obtained from Talagrand's inequality requires a slightly stronger assumption than the upper tail bound obtained from the one-sided difference inequality of Theorem 3.18. As was emphasized above, the key improvement over the previous chapter is the lower tail bound. On the other hand, we will see in the proof of Theorem 4.20 that the lower tail bound can be proved with variance proxy $\mathbf{E}\left[\sum_{i=1}^{n} c_{i}^{2}\right]$, which is even better than the
bound $\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty}$ given in the statement given above (in fact, this variance proxy coincides with the variance bound of Corollary 2.4). Thus the statement of Theorem 4.20 can be somewhat improved both in the upper and lower tails, but the present (very useful) statement is the most compact form of the result.

To illustrate Talagrand's inequality, let us revisit Example 3.19.
Example 4.22 (Random matrices). We recall the setting of Examples 2.5 and 3.19. Let $M$ be an $n \times n$ symmetric matrix where $\left\{M_{i j}: i \geq j\right\}$ are i.i.d. symmetric Bernoulli random variables $\mathbf{P}\left[M_{i j}= \pm 1\right]=\frac{1}{2}$. We denote by $\lambda_{\text {max }}(M)$ the largest eigenvalue of $M$, and by $v_{\text {max }}(M)$ a corresponding eigenvector.

In Example 2.5 we computed the one-sided differences $D_{i j}^{-} \lambda_{\text {max }}(M)$. However, the one-sided Lipschitz property can be verified in precisely the same manner. In particular, repeating the computation of Example 2.5, we obtain
$$
\begin{aligned}
\lambda_{\max }(M)-\lambda_{\max }\left(M^{\prime}\right) & \leq 2 \sum_{i \geq j} v_{\max }(M)_{i} v_{\max }(M)_{j}\left(M_{i j}-M_{i j}^{\prime}\right) \\
& \leq 4 \sum_{i \geq j}\left|v_{\max }(M)_{i}\right|\left|v_{\max }(M)_{j}\right| \mathbf{1}_{M_{i j} \neq M_{i j}^{\prime}} .
\end{aligned}
$$
The function $M \mapsto \lambda_{\max }(M)$ therefore satisfies the one-sided Lipschitz property with weights $c_{i j}(M)=4\left|v_{\text {max }}(M)_{i} \| v_{\text {max }}(M)_{j}\right|$. It now follows immediately from Talagrand's concentration inequality that the random variable $\lambda_{\text {max }}(M)$ is 16-subgaussian. Thus we have finally obtained a full subgaussian counterpart of the variance bound obtained in Example 2.5.

The one-sided Lipschitz assumption of Talagrand's concentration inequality corresponds to a (local) Lipschitz property with respect to a weighted Hamming distance. When one is dealing with real-valued random variables, it is often most convenient to consider Lipschitz properties with respect to the usual Euclidean distance. While one can obtain such a result for specific distributions (for example, in the Gaussian case), it is not generally true that distributions in $\mathbb{R}^{n}$ satisfy a concentration property with respect to the Euclidean distance. However, for convex functions, such a concentration property turns out to hold for any family of independent bounded random variables, regardless of the specific properties of their distributions. This simple observation is a very useful consequence of Talagrand's inequality.

Corollary 4.23. Let $X_{1}, \ldots, X_{n}$ be independent with values in [0,1]. Then $f\left(X_{1}, \ldots, X_{n}\right)$ is $\left\|\|\nabla f\|^{2}\right\|_{\infty}$-subgaussian for every convex function $f$.

Proof. The first-order condition for convexity implies
$$
f(x)-f(y) \leq \nabla f(x) \cdot(x-y) \quad \text { for all } x, y .
$$
As $\left|x_{i}-y_{i}\right| \leq 1$ by assumption, we obtain
$$
f(x)-f(y) \leq \sum_{i=1}^{n}\left|\frac{\partial f(x)}{\partial x_{i}}\right| \mathbf{1}_{x_{i} \neq y_{i}} .
$$
The result follows immediately from Theorem 4.20. \(\square\)

We now turn to the proof of Theorem 4.20. We will attempt to follow as closely as possible the transportation proof of McDiarmid's inequality in Example 4.17. Of course, unlike the weighted Hamming distance, the quantity $\sum c_{i}(x) \mathbf{1}_{x_{i} \neq y_{i}}$ that appears in the one-sided Lipschitz property is not a metric: it is not even symmetric in $x, y$ ! Remarkably, this turns out to be unimportant: we will prove a transportation cost inequality for an asymmetric notion of Wasserstein "distance" that captures the one-sided Lipschitz property.

Theorem 4.24 (Marton). Define the asymmetric "distance"
$$
d_{2}(\mu, \nu):=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sup _{\mathbf{E}_{\mathbf{M}}\left[\sum_{i=1}^{n} c_{i}(X)^{2}\right] \leq 1} \mathbf{E}_{\mathbf{M}}\left[\sum_{i=1}^{n} c_{i}(X) \mathbf{1}_{X_{i} \neq Y_{i}}\right] .
$$
between probability measures $\mu, \nu$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$. Then
$$
\begin{aligned}
& d_{2}\left(\nu, \mu_{1} \otimes \cdots \otimes \mu_{n}\right) \leq \sqrt{2 D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)}, \\
& d_{2}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{2 D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)}
\end{aligned}
$$
for any probability measures $\nu$ and $\mu_{1} \otimes \cdots \otimes \mu_{n}$ and $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$.
With this asymmetric transportation cost inequality in hand, the remainder of the proof follows exactly as in the previous sections.

Proof (Theorem 4.20). Suppose $f$ satisfies the one-sided Lipschitz property
$$
f(x)-f(y) \leq \sum_{i=1}^{n} c_{i}(x) \mathbf{1}_{x_{i} \neq y_{i}} .
$$
Let $\mu:=\mu_{1} \otimes \cdots \otimes \mu_{n}$ be a product and let $\nu$ be any probability. Then
$$
\begin{aligned}
& \mathbf{E}_{\nu} f-\mathbf{E}_{\mu} f=\inf _{\mathbf{M} \in \mathcal{C}(\nu, \mu)} \mathbf{E}_{\mathbf{M}}[f(X)-f(Y)] \leq \mathbf{E}_{\nu}\left[\sum_{i=1}^{n} c_{i}^{2}\right]^{1 / 2} d_{2}(\nu, \mu), \\
& \mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[f(X)-f(Y)] \leq \mathbf{E}_{\mu}\left[\sum_{i=1}^{n} c_{i}^{2}\right]^{1 / 2} d_{2}(\mu, \nu) .
\end{aligned}
$$
We therefore have by Theorem 4.24
$$
\left|\mathbf{E}_{\nu} f-\mathbf{E}_{\mu} f\right| \leq \sqrt{2\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty} D(\nu \| \mu)},
$$
and it follows precisely as in the proof of Theorem 4.8 that $f\left(X_{1}, \ldots, X_{n}\right)$ is $\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty}$-subgaussian whenever $X \sim \mu_{1} \otimes \cdots \otimes \mu_{n}$. \(\square\)

Remark 4.25. We have used Theorem 4.8 to deduce the subgaussian property, which by its definition controls both the upper and lower tail probabilities. The proof of Theorem 4.8, however, implies also a one-sided result: given $f, \mu$,
$$
\log \mathbf{E}_{\mu}\left[e^{\lambda\left\{f-\mathbf{E}_{\mu} f\right\}}\right] \leq \frac{\lambda^{2} \sigma^{2}}{2} \quad \text { for all } \lambda \geq 0
$$
if and only if
$$
\mathbf{E}_{\nu} f-\mathbf{E}_{\mu} f \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)} \quad \text { for all } \nu .
$$
As $\lambda \geq 0$ here, this characterizes the upper tail; the lower tail is obtained by applying this result to $-f$. Now note that there is an asymmetry in the proof of Theorem 4.20: for the upper tail, the best we can do is
$$
\mathbf{E}_{\nu} f-\mathbf{E}_{\mu} f \leq \sqrt{2\left\|\sum_{i=1}^{n} c_{i}^{2}\right\|_{\infty} D(\nu \| \mu)} \quad \text { for all } \nu ;
$$
for the lower tail, however, we have an even better bound
$$
\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f \leq \sqrt{2 \mathbf{E}_{\mu}\left[\sum_{i=1}^{n} c_{i}^{2}\right] D(\nu \| \mu)} \quad \text { for all } \nu .
$$
Thus the proof of Theorem 4.20 already yields a sharper conclusion: for $t \geq 0$
$$
\begin{aligned}
& \mathbf{P}[f(X) \geq \mathbf{E} f(X)+t] \leq e^{-t^{2} / 2\left\|\sum_{i} c_{i}^{2}\right\|_{\infty}}, \\
& \mathbf{P}[f(X) \leq \mathbf{E} f(X)-t] \leq e^{-t^{2} / 2 \mathbf{E}\left[\sum_{i} c_{i}(X)^{2}\right]}
\end{aligned}
$$
when $\left\{X_{i}\right\}$ are independent and $f$ satisfies the one-sided Lipschitz property.
The rest of this section is devoted to the proof of Theorem 4.24. Following the logic of the previous section, the proof will consist of two parts. First, we will use a tensorization principle to reduce the problem to the one-dimensional case. Then, we will give a direct proof of Theorem 4.24 in one dimension, that is, we will prove an asymmetric analogue of Pinsker's inequality.

In order to understand how to apply tensorization, let us begin by stating a simple reformulation of the asymmetric distance $d_{2}$.

Lemma 4.26. For any $\mu, \nu$ on $\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n}$, we have
$$
d_{2}(\mu, \nu)=\left[\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sum_{i=1}^{n} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}\left[X_{i} \neq Y_{i} \mid X\right]^{2}\right]\right]^{1 / 2} .
$$
Proof. This follows immediately from
$$
\mathbf{E}_{\mathbf{M}}\left[\sum_{i=1}^{n} c_{i}(X) \mathbf{1}_{X_{i} \neq Y_{i}}\right]=\mathbf{E}_{\mathbf{M}}\left[\sum_{i=1}^{n} c_{i}(X) \mathbf{M}\left[X_{i} \neq Y_{i} \mid X\right]\right]
$$
and Cauchy-Schwarz for the inner product $\langle c, \tilde{c}\rangle=\mathbf{E}_{\mathbf{M}}\left[\sum_{i=1}^{n} c_{i}(X) \tilde{c}_{i}(X)\right]$. \(\square\)

This simple reformulation of the definition of $d_{2}$ is already very close to the form of the tensorization principle that we proved in Theorem 4.15. In fact, only a minor modification is needed in the proof to establish the following.

Proposition 4.27. Let $\mu_{i}$ be a probability measure on $\mathbb{X}_{i}$ such that
$$
\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{i}, \nu\right)} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}[X \neq Y \mid X]^{2}\right] \leq 2 D\left(\nu \| \mu_{i}\right) \quad \text { for all } \nu
$$
holds for every $i=1, \ldots, n$. Then we have
$$
\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right)} \sum_{i=1}^{n} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}\left[X_{i} \neq Y_{i} \mid X\right]^{2}\right] \leq 2 D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right) \quad \text { for all } \nu .
$$
The same conclusion follows if the infimum in the first inequality is replaced by $\mathbf{M} \in \mathcal{C}\left(\nu, \mu_{i}\right)$ and in the second inequality by $\mathbf{M} \in \mathcal{C}\left(\nu, \mu_{1} \otimes \cdots \otimes \mu_{n}\right)$.

Proof. We follow closely the proof of Theorem 4.15. Suppose the conclusion has been proved for the case $n=k$; it suffices to show that it holds for the case $n=k+1$. To this end, define probability measures $\nu, \nu^{(k)}, \nu_{y_{1}, \ldots, y_{k}}$ as in the proof of Theorem 4.15, and fix $\varepsilon>0$. By the induction hypothesis, we can find $\mathbf{M}^{(k)} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k}, \nu^{(k)}\right)$ and $\mathbf{M}_{y_{1}, \ldots, y_{k}} \in \mathcal{C}\left(\mu_{k+1}, \nu_{y_{1}, \ldots, y_{k}}\right)$ such that
$$
\begin{aligned}
2 D\left(\nu^{(k)}| | \mu_{1} \otimes \cdots \otimes \mu_{k}\right) & \geq \sum_{i=1}^{k} \mathbf{E}_{\mathbf{M}^{(k)}}\left[\mathbf{M}^{(k)}\left[X_{i} \neq Y_{i} \mid X\right]^{2}\right]-\varepsilon, \\
2 D\left(\nu_{y_{1}, \ldots, y_{k}}| | \mu_{k+1}\right) & \geq \mathbf{E}_{\mathbf{M}_{y_{1}, \ldots, y_{k}}}\left[\mathbf{M}_{y_{1}, \ldots, y_{k}}[X \neq Y \mid X]^{2}\right]-\varepsilon .
\end{aligned}
$$
Define $\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{k+1}, \nu\right)$ as in the proof of Theorem 4.15. Then we obtain using the chain rule of relative entropy and the definition of $\mathbf{M}$
$$
\begin{aligned}
2 D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{k+1}\right) \geq & \sum_{i=1}^{k} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}\left[X_{i} \neq Y_{i} \mid X_{1}, \ldots, X_{k}\right]^{2}\right]-2 \varepsilon \\
& +\mathbf{E}_{\mathbf{M}}\left[\mathbf{M}\left[X_{k+1} \neq Y_{k+1} \mid Y_{1}, \ldots, Y_{k}, X\right]^{2}\right] .
\end{aligned}
$$
Now note that as $\mathbf{M}_{Y_{1}, \ldots, Y_{k}}\left[X_{k+1} \in \cdot\right]=\mu_{k+1}$, evidently $X_{k+1}$ is independent of $\left\{X_{i}, Y_{i}: i \leq k\right\}$. Thus $\mathbf{M}\left[X_{i} \neq Y_{i} \mid X_{1}, \ldots, X_{k}\right]=\mathbf{M}\left[X_{i} \neq Y_{i} \mid X\right]$, so
$$
2 D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{k+1}\right) \geq \sum_{i=1}^{k+1} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}\left[X_{i} \neq Y_{i} \mid X\right]^{2}\right]-2 \varepsilon
$$
using Jensen. Taking the infimum over $\mathbf{M}$ and letting $\varepsilon \downarrow 0$ yields the claim.
The case where $\nu$ and $\mu$ are reversed corresponds to reversing the roles of $X$ and $Y$ in the above proof. Thus the only change in the proof is that we must now show $\mathbf{M}\left[X_{i} \neq Y_{i} \mid Y_{1}, \ldots, Y_{k}\right]=\mathbf{M}\left[X_{i} \neq Y_{i} \mid Y\right]$. This follows as $Y_{k+1}$ is conditionally independent of $X_{i}$ given $Y_{1}, \ldots, Y_{k}$ by the definition of $\mathbf{M}$. \(\square\)

By virtue of Proposition 4.27, it remains only to prove Theorem 4.24 in the case $n=1$. To this end, we will first prove an analogue of Monge-Kantorovich duality in this setting by adapting the computations in Example 4.14.

Lemma 4.28. Suppose that $\mu \sim \nu$ are probability measures on $\mathbb{X}$. Then
$$
\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}[X \neq Y \mid X]^{2}\right]^{\frac{1}{2}}=\sup _{\substack{f \geq 0 \\ \mu\left(f^{2}\right) \leq 1}}\left\{\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f\right\}=\left[\int\left(1-\frac{d \nu}{d \mu}\right)_{+}^{2} d \mu\right]^{\frac{1}{2}}
$$
Proof. It is easily seen by Cauchy-Schwarz that
$$
\sup \left\{\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f\right\}=\sup \int\left(1-\frac{d \nu}{d \mu}\right) f d \mu=\left[\int\left(1-\frac{d \nu}{d \mu}\right)_{+}^{2} d \mu\right]^{\frac{1}{2}}
$$
where the supremum taken is over $f \geq 0, \mu\left(f^{2}\right) \leq 1$. Moreover,
$$
\begin{aligned}
\sup \left\{\mathbf{E}_{\mu} f-\mathbf{E}_{\nu} f\right\} & =\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sup \mathbf{E}_{\mathbf{M}}[f(X)-f(Y)] \\
& \leq \inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sup \mathbf{E}_{\mathbf{M}}\left[f(X) \mathbf{1}_{X \neq Y}\right] \\
& =\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}\left[\mathbf{M}[X \neq Y \mid X]^{2}\right]^{\frac{1}{2}} .
\end{aligned}
$$
It remains to prove that the inequality is attained. To this end, construct precisely the same coupling $\mathbf{M} \in \mathcal{C}(\mu, \nu)$ as in Example 4.14. Then
$$
\mathbf{M}[X \neq Y \mid X]=\left(1-\frac{d \nu}{d \mu}(X)\right)_{+},
$$
and it follows immediately that $\mathbf{E}_{\mathbf{M}}\left[\mathbf{M}[X \neq Y \mid X]^{2}\right]=\int\left(1-\frac{d \nu}{d \mu}\right)_{+}^{2} d \mu$. \(\square\)

We can now complete the proof of Theorem 4.24.
Proof (Theorem 4.24). By Proposition 4.27, it suffices to consider the case $n=1$. That is, we must prove for any probability measures $\mu, \nu$ on $\mathbb{X}$
$$
d_{2}(\nu, \mu) \leq \sqrt{2 D(\nu \| \mu)}, \quad d_{2}(\mu, \nu) \leq \sqrt{2 D(\nu \| \mu)}
$$
(this is, in essence, an asymmetric analogue of Pinsker's inequality). It suffices to assume $\nu \ll \mu$, as otherwise $D(\nu \| \mu)=\infty$ and the result is trivial. By a simple perturbation argument, we can assume that $\mu \sim \nu$ (replace $\nu$ by $d \nu_{\varepsilon}=(1+\varepsilon)^{-1}\left(\frac{d \nu}{d \mu}+\varepsilon\right) d \mu$ and let $\varepsilon \downarrow 0$ at the end of the proof).

The proof is ultimately a calculus exercise. It is not difficult to show that
$$
x \log x-x+1-\frac{(1-x)^{2}}{2} \geq 0, \quad-\log x-1+x-\frac{(1-x)^{2}}{2} \geq 0
$$
for $0 \leq x \leq 1$ (note that the inequalities hold for $x=1$, and the left-hand sides in these inequalities are decreasing functions for $0 \leq x \leq 1$ ). Thus
$$
\begin{aligned}
x \log x-x+1 & =(x \log x-x+1) \mathbf{1}_{x \leq 1}+x\left(-\log x^{-1}-1+x^{-1}\right) \mathbf{1}_{x>1} \\
& \geq \frac{(1-x)_{+}^{2}+x\left(1-x^{-1}\right)_{+}^{2}}{2}
\end{aligned}
$$
for all $x \geq 0$. We can therefore estimate
$$
\begin{aligned}
d_{2}(\mu, \nu)^{2}+d_{2}(\nu, \mu)^{2} & =\int\left(1-\frac{d \nu}{d \mu}\right)_{+}^{2} d \mu+\int\left(1-\frac{d \mu}{d \nu}\right)_{+}^{2} \frac{d \nu}{d \mu} d \mu \\
& \leq 2 \int\left(\frac{d \nu}{d \mu} \log \frac{d \nu}{d \mu}-\frac{d \nu}{d \mu}+1\right) d \mu=2 D(\nu \| \mu)
\end{aligned}
$$
This evidently implies the claim. \(\square\)

\section*{Problems}
4.6 (Rademacher processes). Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be independent symmetric Bernoulli random variables $\mathbf{P}\left[\varepsilon_{i}= \pm 1\right]=\frac{1}{2}$, and let $T \subseteq \mathbb{R}^{n}$. Define
$$
Z=\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k}, \quad \sigma^{2}=4 \sup _{t \in T} \sum_{k=1}^{n} t_{k}^{2} .
$$
Show that $Z$ is $\sigma^{2}$-subgaussian (cf. Problems 2.2, 3.7, and 3.14).
4.7 (Balls and bins). Suppose that $m$ balls are thrown independently and uniformly at random into $n$ bins. Let $Z$ be the number of empty bins. What can we say about the magnitude and fluctuations of the random variable $Z$ ?
\begin{itemize}
\item[a.] Show that $\mathbf{E}[Z]=n(1-1 / n)^{m}$.
\item[b.] Use McDiarmid's inequality to show that $Z$ is $m / 4$-subgaussian.
\end{itemize}

The bound on the fluctuations obtained by McDiarmid's inequality is counterintuitive: $\mathbf{E}[Z]$ decreases with $m$ but the variance proxy in McDiarmid's inequality increases with $m$ ! Using Talagrand's concentration inequality, we can obtain a better bound on the fluctuations of $Z$.
\begin{itemize}
\item[c.] Use Talagrand's inequality to show that $Z$ is $n \wedge m$-subgaussian.
Hint: let $f_{m}\left(b_{1}, \ldots, b_{m}\right)$ be the number of nonempty bins if we put ball $i$ in bin $b_{i}$, and note that $f_{m}\left(b_{1}, \ldots, b_{m}\right)=\sum_{i=1}^{m} \mathbf{1}_{b_{i} \neq b_{j} \text { for } j<i}$. Show that $f_{m}(b) \leq f_{2 m}\left(b_{1}^{\prime}, b_{1}, \ldots, b_{m}^{\prime}, b_{m}\right) \leq f_{m}\left(b^{\prime}\right)+\sum_{i=1}^{m} \mathbf{1}_{b_{i} \neq b_{i}^{\prime}} \mathbf{1}_{b_{i} \neq b_{j} \text { for } j<i}$.
\end{itemize}
4.8 (Travelling salesman problem). Let $X_{1}, \ldots, X_{n}$ be i.i.d. points that are uniformly distributed in the unit square $[0,1]^{2}$. We think of $X_{i}$ as the location of city $i$. The goal of the travelling salesman problem is to find a tour through all $n$ cities with the shortest possible length. We denote by
$$
L_{n}:=\min _{\sigma}\left\{\left\|X_{\sigma(1)}-X_{\sigma(2)}\right\|+\left\|X_{\sigma(2)}-X_{\sigma(3)}\right\|+\cdots+\left\|X_{\sigma(n)}-X_{\sigma(1)}\right\|\right\}
$$
the length of the shortest tour, where the minimum is taken over all permutations of $\{1, \ldots, n\}$. Let us begin by investigating the magnitude of $L_{n}$.
\begin{itemize}
\item[a.] Show that $\mathbf{E}\left[L_{n}\right] \asymp \sqrt{n}$.
Hint: argue that $L_{n} \geq \sum_{k=1}^{n} \min _{l \neq k}\left\|X_{k}-X_{l}\right\|$ for the lower bound and $L_{n} \leq L_{n-1}+2 \min _{k<n}\left\|X_{n}-X_{k}\right\|$ for the upper bound.
\item[b.] Use McDiarmid's inequality to show that $L_{n}$ is $2 n$-subgaussian.
\end{itemize}

The bound using McDiarmid's inequality is terrible: it yields an upper bound on the magnitude of the fluctuations that is of the same order as the mean. Thus McDiarmid's inequality does not even show that $L_{n}$ concentrates around its mean. Using Talagrand's inequality, we will be able to obtain a much sharper concentration result. This requires some geometric insight.
\begin{itemize}
\item[c.] Let $v=(0, a)$ and $w=(b, 0)$ be corners of a right-angled triangle $T=$ $\operatorname{conv}\{0, v, w\}$. Show that $\|v-x\|^{2}+\|x-w\|^{2} \leq\|v-w\|^{2}$ for any $x \in T$.
\item[d.] Prove the following: for any $x_{1}, \ldots, x_{n} \in T$, there is a permutation $\sigma$ such that $\left\|v-x_{\sigma(1)}\right\|^{2}+\sum_{i=1}^{n-1}\left\|x_{\sigma(i)}-x_{\sigma(i+1)}\right\|^{2}+\left\|x_{\sigma(n)}-w\right\|^{2} \leq\|v-w\|^{2}$.
Hint: argue by induction. Suppose the result is true for all right-angled triangles $S$ and $x_{1}, \ldots, x_{n-1} \in S$. Divide $T$ into two right-angled triangles by drawing a line from the origin to the hypothenuse. If both triangles contain points, then use the induction hypothesis to conclude. Otherwise, continue subdividing until the induction hypothesis applies.
\item[e.] Conclude that for any points $x_{1}, \ldots, x_{n} \in[0,1]^{2}$, there exists a permutation $\sigma$ such that $\left\|x_{\sigma(1)}-x_{\sigma(2)}\right\|^{2}+\left\|x_{\sigma(2)}-x_{\sigma(3)}\right\|^{2}+\cdots+\left\|x_{\sigma(n)}-x_{\sigma(1)}\right\|^{2} \leq 4$.
\end{itemize}
We are now going to use this geometric insight to analyze the length of travelling salesman tours. Recall that a tour through a set of points $x_{1}, \ldots, x_{n}$ is defined by a permutation $\sigma$ of $\{1, \ldots, n\}$. The length of a given tour will be denoted as $l_{n}(x, \sigma)$, so we have $L_{n}:=\min _{\sigma} l_{n}(X, \sigma)$.
\begin{itemize}
\item[f.] Let $x=\left\{x_{1}, \ldots, x_{n}\right\}$ and $y=\left\{y_{1}, \ldots, y_{n}\right\}$ be sets of points with $x \cap y \neq \varnothing$. Let $\sigma$ be a tour of $x$ and $\tau$ be a tour of $y$. Show that there exists a tour $\rho$ of $x \cup y$ such that $l_{2 n}(x \cup y, \rho) \leq l_{n}(y, \tau)+2 \sum_{i=1}^{n} \mathbf{1}_{x_{i} \notin y} d_{i}(x, \sigma)$, where $d_{i}(x, \sigma)$ is the distance between $x_{i}$ and the previous point in the tour $\sigma$.
Hint: imagine $\sigma$ and $\tau$ are two partially overlapping hiking trails marked red and blue. Your aim is to systematically explore the union of the trails. To this end, perform the following walk: start walking the blue trail; if at any point the red trail diverges from the blue trail, walk down the red trail until just before it hits the blue trail again, then walk back to where you diverged from the blue trail and continue down the blue trail. While this walk is not a tour (as some points are visited twice), you can "straighten it out" into a genuine tour without increasing its length.
\item[g.] Fix for every $x_{1}, \ldots, x_{n} \in[0,1]^{2}$ a tour $\sigma_{x}$ as in part e. above. Show that $\min _{\sigma} l_{n}(x, \sigma) \leq \min _{\sigma} l_{n}(y, \sigma)+\sum_{i=1}^{n} 2 d_{i}\left(x, \sigma_{x}\right) \mathbf{1}_{x_{i} \neq y_{i}}$ for all $x, y \in[0,1]^{2 n}$.
\item[h.] Conclude that $L_{n}$ is 16-subgaussian for every $n \geq 1$.
\end{itemize}
4.9 (Convexity and Euclidean concentration). Corollary 4.23 shows that convex Lipschitz functions of bounded independent variables concentrate in the same manner as Lipschitz functions of Gaussian random variables. However, in the Gaussian case, convexity is not needed. The goal of this problem is to show that convexity is in fact essential in the setting of Corollary 4.23.

Let $\left\{X_{k}: k \geq 1\right\}$ be i.i.d. symmetric Bernoulli variables $\mathbf{P}\left[X_{i}= \pm 1\right]=\frac{1}{2}$. Consider for each $n \geq 1$ the function $f^{n}(x)=d\left(x, A^{n}\right)$ on $\mathbb{R}^{n}$, where
$$
A^{n}=\left\{y \in\{-1,1\}^{n}: \sum_{i=1}^{n} y_{i} \leq 0\right\}
$$
and $d(x, A):=\inf _{y \in A}\|x-y\|$. Note that the function $f^{n}(x)$ is not convex.
\begin{itemize}
\item[a.] Show that $f^{n}$ is 1 -Lipschitz with respect to the Euclidean distance on $\mathbb{R}^{n}$.
\item[b.] Show that $\operatorname{med}\left[f^{n}\left(X_{1}, \ldots, X_{n}\right)\right]=0$.
\item[c.] Show that if $x \in\{-1,1\}^{n}$ satisfies $\sum_{i=1}^{n} x_{i} \geq \sqrt{n}$, then
$$
\sqrt{n} \leq \sum_{i=1}^{n}\left(x_{i}-y_{i}\right) \leq \sum_{i=1}^{n}\left|x_{i}-y_{i}\right|^{2} \quad \text { for all } y \in A .
$$
In particular, this implies $f^{n}(x) \geq n^{1 / 4}$.
\item[d.] Show that
$$
\liminf _{n \rightarrow \infty} \mathbf{P}\left[f^{n}\left(X_{1}, \ldots, X_{n}\right) \geq n^{1 / 4}\right]>0 .
$$
Argue that this implies that $f^{n}\left(X_{1}, \ldots, X_{n}\right)$ cannot be subgaussian with variance proxy independent of the dimension $n$.
\item[e.] Show that if $g$ is convex and 1 -Lipschitz with respect to the Euclidean distance on $\mathbb{R}^{n}$, then $g\left(X_{1}, \ldots, X_{n}\right)$ is 4-subgaussian (independent of dimension $n$ ). In view of the above, convexity is evidently essential.
\end{itemize}

\subsection*{4.4 Dimension-free concentration and the $\boldsymbol{T}_{\mathbf{2}}$-inequality}

In the previous sections we have obtained a complete characterization of the concentration of Lipschitz functions on a fixed metric space in terms of transportation cost inequalities (Theorem 4.8), and we have developed a tensorization principle for such inequalities (Theorem 4.15). Together, these two principles allow us to deduce concentration of independent random variables in the following manner. Suppose that $X_{i} \sim \mu_{i}$ on $\left(\mathbb{X}_{i}, d_{i}\right)$ are such that
$$
f\left(X_{i}\right) \text { is 1-subgaussian when }|f(x)-f(y)| \leq d_{i}(x, y),
$$
and that $X_{1}, \ldots, X_{n}$ are independent. Then we have for any $\sum_{i=1}^{n} c_{i}^{2} \leq 1$
$$
f\left(X_{1}, \ldots, X_{n}\right) \text { is 1-subgaussian when }|f(x)-f(y)| \leq \sum_{i=1}^{n} c_{i} d_{i}\left(x_{i}, y_{i}\right) .
$$
This suffices to recover, for example, McDiarmid's inequality.
However, in the previous chapters, we have seen examples that exhibit substantially better concentration properties than is suggested by this general principle. For example, let $X_{i} \sim N(0,1)$ on $\mathbb{X}_{i}=\mathbb{R}$. Then the Gaussian concentration property states not only that each $X_{i}$ exhibits the Lipschitz concentration property with respect to the metric $d_{i}(x, y)=|x-y|$, but also
$$
f\left(X_{1}, \ldots, X_{n}\right) \text { is } 1 \text {-subgaussian when }|f(x)-f(y)| \leq\left[\sum_{i=1}^{n} d_{i}\left(x_{i}, y_{i}\right)^{2}\right]^{\frac{1}{2}} .
$$
Thus we even have dimension-free concentration for independent Gaussian variables with respect to the Euclidean distance $d(x, y)=\left[\sum_{i} d_{i}\left(x_{i}, y_{i}\right)^{2}\right]^{1 / 2}$ rather than just the weighted $\ell_{1}$-distance $d_{c}(x, y)=\sum_{i} c_{i} d_{i}\left(x_{i}, y_{i}\right)$. This is a much stronger conclusion: indeed, any 1-Lipschitz function with respect to $d_{c}$ is 1-Lipschitz with respect to $d$, but a function that is 1-Lipschitz with respect to $d$ may not be better than $\sqrt{n}$-Lipschitz with respect to $d_{c}$.

At first sight, the fact that we do not capture concentration with respect to the Euclidean distance might appear to be an inefficiency in our approach. One might hope that the conclusion of Theorem 4.15 can be improved to yield a statement of the following form: if
$$
W_{1}\left(\mu_{i}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)} \quad \text { for all } \nu
$$
holds for each $\mu_{i}$ on $\left(\mathbb{X}_{i}, d_{i}\right)$, then for any $n \geq 1$
$$
W_{1}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} \quad \text { for all } \nu
$$
holds for $\mu_{1} \otimes \cdots \otimes \mu_{n}$ on $\left(\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n},\left[\sum_{i=1}^{n} d_{i}^{2}\right]^{1 / 2}\right)$. However, this conclusion is false: in general, it is not true that a distribution that exhibits the Lipschitz concentration property in one dimension will exhibit dimension-free concentration with respect to the Euclidean distance. For example, we have seen in Problem 4.9 that this conclusion fails already for symmetric Bernoulli variables. Thus dimension-free Euclidean concentration is a strictly stronger property than is guaranteed by Theorem 4.8. In this section, we will show that the latter property can nonetheless be characterized completely by means of a stronger form of the transportation cost inequality.

In order to develop improved concentration results, we must first identify where lies the inefficiency of our previous tensorization argument. Recall that
$$
W_{1}\left(\mu_{i}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)} \quad \text { for all } \nu, i
$$
implies, using Theorem 4.15 with $\varphi(x)=x^{2}$ and $w_{i}(x, y)=d_{i}(x, y)$, that
$$
\left[\inf _{\mathbf{M} \in \mathcal{C}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right)} \sum_{i=1}^{n} \mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)\right]^{2}\right]^{1 / 2} \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} .
$$
The problem with this expression is that the left-hand side is not a Wasserstein distance. We resolved this problem in Corollary 4.16 by applying the Cauchy-Schwarz inequality. Such a brute-force solution can only yield a transportation cost inequality in terms of weighted $\ell_{1}$-distance, however. On the other hand, note that the quantity on the left-hand side is already tantalizingly close to a Euclidean transportation cost inequality: if only $\mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)\right]^{2}$ could be replaced by $\mathbf{E}_{\mathbf{M}}\left[d_{i}\left(X_{i}, Y_{i}\right)^{2}\right]$, we would immediately deduce
$$
W_{1}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} \quad \text { for all } \nu
$$
on $\left(\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n},\left[\sum_{i=1}^{n} d_{i}^{2}\right]^{1 / 2}\right)$ by Jensen's inequality. Given the technology that we have already developed, can easily engineer this situation by starting from a slighly stronger inequality in one dimension.

Definition 4.29 (Quadratic Wasserstein metric). The quadratic Wasserstein metric for probability measures $\mu, \nu$ on a metric space $(\mathbb{X}, d)$ is
$$
W_{2}(\mu, \nu):=\inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sqrt{\mathbf{E}\left[d(X, Y)^{2}\right]} .
$$

Corollary 4.30 ( $T_{2}$-inequality). Suppose that the probability measures $\mu_{i}$ on $\left(\mathbb{X}_{i}, d_{i}\right)$ satisfy the quadratic transportation cost $\left(T_{2}\right)$ inequality
$$
W_{2}\left(\mu_{i}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu_{i}\right)} \quad \text { for all } \nu .
$$
Then we have
$$
W_{2}\left(\mu_{1} \otimes \cdots \otimes \mu_{n}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \mid \mu_{1} \otimes \cdots \otimes \mu_{n}\right)} \quad \text { for all } \nu
$$
on $\left(\mathbb{X}_{1} \times \cdots \times \mathbb{X}_{n},\left[\sum_{i=1}^{n} d_{i}^{2}\right]^{1 / 2}\right)$.
Proof. Apply Theorem 4.15 with $\varphi(x)=x$ and $w_{i}(x, y)=d_{i}(x, y)^{2}$. \(\square\)

By Jensen's inequality, we evidently have
$$
W_{1}(\mu, \nu) \leq \inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y)] \leq \inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \sqrt{\mathbf{E}_{\mathbf{M}}\left[d(X, Y)^{2}\right]}=W_{2}(\mu, \nu) .
$$
The $T_{2}$-inequality is therefore a stronger assumption than the transportation cost inequalities (or $T_{1}$-inequalities) that we have considered so far. On the other hand, combining Corollary 4.30 and Theorem 4.8 shows that if each measure $\mu_{i}$ satisfies a $T_{2}$-inequality, then the product measure $\mu_{1} \otimes \cdots \otimes \mu_{n}$ satisfies the Lipschitz concentration property with respect to the Euclidean distance $d=\left[\sum_{i} d_{i}^{2}\right]^{1 / 2}$, which is a much stronger conclusion than could be deduced from the $T_{1}$-inequality. We have therefore obtained a sufficient condition for dimension-free Euclidean concentration.

We could verify at this point that the Gaussian distribution satisfies the $T_{2}$-inequality, so that the improved tensorization principle of Corollary 4.30 is sufficiently strong to capture Gaussian concentration (see Problems 4.10 and 4.11). This explains why the Gaussian distribution exhibits better concentration properties than were predicted by Corollary 4.16. Instead, we will presently prove a remarkable general fact: the $T_{2}$-inequality is not only sufficient, but also necessary for dimension-free Euclidean concentration to hold!

Theorem 4.31 (Gozlan). Let $\mu$ be a probability measure on a Polish space $(\mathbb{X}, d)$, and let $\left\{X_{i}\right\}$ be i.i.d. $\sim \mu$. Denote by $d_{n}(x, y):=\left[\sum_{i=1}^{n} d\left(x_{i}, y_{i}\right)^{2}\right]^{1 / 2}$ the Euclidean metric on $\mathbb{X}^{n}$. Then the following are equivalent:
\begin{itemize}
\item[1.] $\mu$ satisfies the $T_{2}$-inequality on $(\mathbb{X}, d)$ :
$$
W_{2}(\mu, \nu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)} \quad \text { for all } \nu .
$$
\item[2.] $\mu^{\otimes n}$ satisfies the $T_{1}$-inequality on $\left(\mathbb{X}^{n}, d_{n}\right)$ for every $n \geq 1$ :
$$
W_{1}\left(\mu^{\otimes n}, \nu\right) \leq \sqrt{2 \sigma^{2} D\left(\nu \| \mu^{\otimes n}\right)} \quad \text { for all } \nu, n \geq 1 \text {. }
$$
\item[3.] There is a constant $C$ such that
$$
\mathbf{P}\left[f\left(X_{1}, \ldots, X_{n}\right)-\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right) \geq t\right] \leq C e^{-t^{2} / 2 \sigma^{2}}
$$
for every $n \geq 1, t \geq 0$ and 1-Lipschitz function $f$ on $\left(\mathbb{X}^{n}, d_{n}\right)$.
\end{itemize}

Let us emphasize that this striking result is quite unexpected. While Theorem 4.8 shows that Lipschitz concentration on a fixed metric space is characterized by the $T_{1}$-inequality, the necessity in Theorem 4.8 has little bearing on the behavior of the quadratic Wasserstein metric. The necessity of the $T_{2}$-inequality in Theorem 4.31 has a different origin: it is a consequence of a classical large deviation result in probability theory.

Theorem 4.32 (Sanov). Let $\mu$ be a probability measure on a Polish space $\mathbb{X}$, and let $\left\{X_{i}\right\}$ be i.i.d. $\sim \mu$. Let $O$ be a set of probability measures on $\mathbb{X}$ that is open for the weak convergence topology. Then
$$
\liminf _{n \rightarrow \infty} \frac{1}{n} \log \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O\right] \geq-\inf _{\nu \in O} D(\nu \| \mu) .
$$
Remark 4.33. We have only stated half of Sanov's theorem: a matching upper bound can be proved also (see Problem 4.12 below). However, only the lower bound will be needed in the proof of Theorem 4.31.

Proof. Fix $\nu \in O$ such that $D(\nu \| \mu)<\infty$. Let $f=d \nu / d \mu$, and let $\mathbf{Q}$ be the probability under which $\left\{X_{i}\right\}$ are i.i.d. $\sim \nu$. As $f>0 \nu$-a.s., we can estimate
$$
\begin{aligned}
& \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O\right] \geq \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O, \prod_{k=1}^{n} f\left(X_{k}\right)>0\right] \\
& =\mathbf{E}_{\mathbf{Q}}\left[\mathbf{1}_{\left.\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O \prod_{k=1}^{n} f\left(X_{k}\right)^{-1}\right]}\right. \\
& \geq e^{-n\left\{\int \log f d \nu+\varepsilon\right\}} \mathbf{Q}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O, \frac{1}{n} \sum_{k=1}^{n} \log f\left(X_{k}\right) \leq \int \log f d \nu+\varepsilon\right] .
\end{aligned}
$$
Note that $\int \log f d \nu=D(\nu \| \mu)$, while we have by the law of large numbers $\frac{1}{n} \sum_{k=1}^{n} \log f\left(X_{k}\right) \rightarrow \int \log f d \nu$ and $\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \rightarrow \nu$ weakly Q-a.s. Thus the probability in the last line converges to one, and it follows readily that
$$
\liminf _{n \rightarrow \infty} \frac{1}{n} \log \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in O\right] \geq-D(\nu \| \mu)-\varepsilon .
$$
It remains to let $\varepsilon \downarrow 0$ and take the supremum over all $\nu \in O$. \(\square\)

We are now ready to prove Theorem 4.31. The proof of a few technical results that will be needed along the way is deferred to the end of this section.

Proof (Theorem 4.31). We already proved $1 \Rightarrow 2$ in Corollary 4.30, while the implication $2 \Rightarrow 3$ with $C=1$ follows from Theorem 4.8 and the usual Chernoff bound. It therefore remains to prove $3 \Rightarrow 1$.

We will need the following three facts that will be proved below.
\begin{itemize}
\item[1.] Wasserstein law of large numbers: $\mathbf{E}\left[W_{2}\left(\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}}, \mu\right)\right] \rightarrow 0$ as $n \rightarrow \infty$.
\item[2.] Lower-semicontinuity: $O_{t}:=\left\{\nu: W_{2}(\nu, \mu)>t\right\}$ is an open set.
\item[3.] Smoothness: $g_{n}:\left(x_{1}, \ldots, x_{n}\right) \mapsto W_{2}\left(\frac{1}{n} \sum_{k=1}^{n} \delta_{x_{k}}, \mu\right)$ is $n^{-1 / 2}$-Lipschitz.
\end{itemize}
The first two claims are essentially technical exercises: $\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}}$ converges weakly to $\mu$ by the law of large numbers, so the only difficulty is to verify that the convergence holds in the slightly stronger sense of the quadratic Wasserstein distance; and lower-semicontinuity of $W_{2}$ is an elementary technical fact. The third claim is a matter of direct computation, which we will do below. Let us presently take these claims for granted and complete the proof.

As $O_{t}$ is open, we can apply Sanov's theorem to conclude that
$$
-\inf _{\nu \in O_{t}} D(\nu \| \mu) \leq \liminf _{n \rightarrow \infty} \frac{1}{n} \log \mathbf{P}\left[g_{n}\left(X_{1}, \ldots, X_{n}\right)>t\right] .
$$
As the function $g_{n}$ is $n^{-1 / 2}$-Lipschitz, however, we have
$$
\mathbf{P}\left[g_{n}\left(X_{1}, \ldots, X_{n}\right)>t\right] \leq C e^{-n\left(t-\mathbf{E}\left[g_{n}\left(X_{1}, \ldots, X_{n}\right)\right]\right)^{2} / 2 \sigma^{2}}
$$
by the dimension-free concentration assumption. This implies
$$
-\inf _{\nu \in O_{t}} D(\nu \| \mu) \leq-\limsup _{n \rightarrow \infty} \frac{\left(t-\mathbf{E}\left[g_{n}\left(X_{1}, \ldots, X_{n}\right)\right]\right)^{2}}{2 \sigma^{2}}=-\frac{t^{2}}{2 \sigma^{2}}
$$
using the Wasserstein law of large numbers. Thus we have proved
$$
\sqrt{2 \sigma^{2} D(\nu \| \mu)} \geq t \quad \text { whenever } \quad W_{2}(\mu, \nu)>t .
$$
The $T_{2}$-inequality follows by choosing $t=W_{2}(\mu, \nu)-\varepsilon$ and letting $\varepsilon \downarrow 0$. \(\square\)

It remains to establish the three claims used in the proof. We begin with the Lipschitz property of $g_{n}$, which follows essentially from the triangle inequality.

Lemma 4.34. $g_{n}: x \mapsto W_{2}\left(\frac{1}{n} \sum_{k=1}^{n} \delta_{x_{k}}, \mu\right)$ is $n^{-1 / 2}$-Lipschitz on $\left(\mathbb{X}^{n}, d_{n}\right)$.
Proof. Let $\mathbf{M} \in \mathcal{C}\left(\frac{1}{n} \sum_{i=1}^{n} \delta_{x_{i}}, \mu\right)$. If we define $\mu_{i}=\mathbf{M}\left[Y \in \cdot \mid X=x_{i}\right]$, then
$$
\mathbf{E}_{\mathbf{M}}[f(X, Y)]=\frac{1}{n} \sum_{i=1}^{n} \int f\left(x_{i}, y\right) \mu_{i}(d y), \quad \frac{1}{n} \sum_{i=1}^{n} \mu_{i}=\mu .
$$
Conversely, every family of measures $\mu_{1}, \ldots, \mu_{n}$ with $\frac{1}{n} \sum_{i=1}^{n} \mu_{i}=\mu$ defines a coupling $\mathbf{M} \in \mathcal{C}\left(\frac{1}{n} \sum_{i=1}^{n} \delta_{x_{i}}, \mu\right)$ in this manner. We can therefore estimate
$$
\begin{aligned}
& W_{2}\left(\frac{1}{n} \sum_{i=1}^{n} \delta_{x_{i}}, \mu\right)-W_{2}\left(\frac{1}{n} \sum_{i=1}^{n} \delta_{\tilde{x}_{i}}, \mu\right) \\
& \leq \sup _{\frac{1}{n} \sum_{i=1}^{n} \mu_{i}=\mu}\left\{\left[\frac{1}{n} \sum_{i=1}^{n} \int d\left(x_{i}, y\right)^{2} \mu_{i}(d y)\right]^{\frac{1}{2}}-\left[\frac{1}{n} \sum_{i=1}^{n} \int d\left(\tilde{x}_{i}, y\right)^{2} \mu_{i}(d y)\right]^{\frac{1}{2}}\right\} \\
& \leq \sup _{\frac{1}{n} \sum_{i=1}^{n} \mu_{i}=\mu}\left[\frac{1}{n} \sum_{i=1}^{n} \int\left\{d\left(x_{i}, y\right)-d\left(\tilde{x}_{i}, y\right)\right\}^{2} \mu_{i}(d y)\right]^{\frac{1}{2}} \\
& \leq \frac{1}{\sqrt{n}}\left[\sum_{i=1}^{n} d\left(x_{i}, \tilde{x}_{i}\right)^{2}\right]^{\frac{1}{2}},
\end{aligned}
$$
where in the last two lines we used, respectively, the reverse triangle inequality for $L^{2}$ norms (that is, $\|X\|_{2}-\|Y\|_{2} \leq\|X-Y\|_{2}$ ) and for the metric $d$. \(\square\)

Next, we establish lower-semicontinuity of $W_{2}$. The proof of this technical lemma is little more than an exercise in using weak convergence.

Lemma 4.35. $\nu \mapsto W_{2}(\nu, \mu)$ is lower-semicontinuous in the weak topology.
Proof. Let $\nu_{n} \rightarrow \nu$ weakly as $n \rightarrow \infty$. We must show that
$$
\liminf _{n \rightarrow \infty} W_{2}\left(\nu_{n}, \mu\right) \geq W_{2}(\nu, \mu) .
$$
Fix $\varepsilon>0$, and choose for each $n$ a coupling $\mathbf{M}_{n} \in \mathcal{C}\left(\nu_{n}, \mu\right)$ such that
$$
W_{2}\left(\nu_{n}, \mu\right) \geq \sqrt{\mathbf{E}_{\mathbf{M}_{n}}\left[d(X, Y)^{2}\right]}-\varepsilon .
$$

We claim that the sequence $\left\{\mathbf{M}_{n}\right\}$ is tight. Indeed, the sequence $\left\{\nu_{n}\right\}$ is tight (as it converges) and clearly $\mu$ is itself tight. For any $\delta>0$, choose a compact set $K_{\delta}$ such that $\nu_{n}\left(K_{\delta}\right) \geq 1-\delta / 2$ for all $n \geq 1$ and $\mu\left(K_{\delta}\right) \geq 1-\delta / 2$. Then evidently $\mathbf{M}_{n}\left(K_{\delta} \times K_{\delta}\right) \geq 1-\delta$, and thus tightness follows.

Using tightness, we can choose a subsequence $n_{k} \uparrow \infty$ such that $\mathbf{M}_{n_{k}} \rightarrow \mathbf{M}$ weakly for some $\mathbf{M} \in \mathcal{C}(\nu, \mu)$ and $\liminf _{n} W_{2}\left(\nu_{n}, \mu\right)=\lim _{k} W_{2}\left(\nu_{n_{k}}, \mu\right)$. As the metric $d$ is continuous and nonnegative, we obtain
$$
\liminf _{n \rightarrow \infty} W_{2}\left(\nu_{n}, \mu\right) \geq \liminf _{k \rightarrow \infty} \sqrt{\mathbf{E}_{\mathbf{M}_{n_{k}}}\left[d(X, Y)^{2}\right]}-\varepsilon \geq \sqrt{\mathbf{E}_{\mathbf{M}}\left[d(X, Y)^{2}\right]}-\varepsilon .
$$
Thus $\liminf _{n} W_{2}\left(\nu_{n}, \mu\right) \geq W_{2}(\nu, \mu)-\varepsilon$, and we conclude by letting $\varepsilon \downarrow 0$. \(\square\)

Finally, we prove the Wasserstein law of large numbers. As the classical law of large numbers already implies that $\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \rightarrow \mu$ weakly, this is almost obvious. The only issue that arises here is that convergence in $W_{2}$ is stronger than weak convergence, as it implies convergence of expectations of unbounded functions with up to quadratic growth. Proving that this is indeed the case under the assumption of Theorem 4.31 is an exercise in truncation.

Lemma 4.36. Suppose that $\mu$ satisfies condition 3 of Theorem 4.31. Then we have $\mathbf{E}\left[W_{2}\left(\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}}, \mu\right)\right] \rightarrow 0$ as $n \rightarrow \infty$ when $\left\{X_{i}\right\}$ are i.i.d. $\mu$.

Proof. Let $x^{*} \in \mathbb{X}$ be some arbitrary point. We truncate as follows:
$$
\begin{aligned}
W_{2}(\mu, \nu)^{2} & =\inf _{\mathbf{M} \in \mathbb{C}(\mu, \nu)}\left\{\mathbf{E}_{\mathbf{M}}\left[d(X, Y)^{2} \mathbf{1}_{d(X, Y) \leq a}\right]+\mathbf{E}_{\mathbf{M}}\left[d(X, Y)^{2} \mathbf{1}_{d(X, Y)>a}\right]\right\} \\
& \leq a \inf _{\mathbf{M} \in \mathcal{C}(\mu, \nu)} \mathbf{E}_{\mathbf{M}}[d(X, Y) \wedge a]+\frac{4 \int d\left(x, x^{*}\right)^{3}\{\mu(d x)+\nu(d x)\}}{a}
\end{aligned}
$$
using $(b+c)^{3} \leq 4\left(b^{3}+c^{3}\right)$ for $b, c \geq 0$. We claim that if $\nu_{n} \rightarrow \mu$ weakly, then
$$
\inf _{\mathbf{M} \in \mathcal{C}\left(\nu_{n}, \mu\right)} \mathbf{E}_{\mathbf{M}}[d(X, Y) \wedge a] \xrightarrow{n \rightarrow \infty} 0 .
$$
Indeed, by the Skorokhod representation theorem, we can construct random variables $\left\{X_{n}\right\}$ and $X$ on a common probability space such that $X_{n} \sim \nu_{n}, X \sim$ $\mu$, and $X_{n} \rightarrow X$ a.s. Thus $\mathbf{E}\left[d\left(X_{n}, X\right) \wedge a\right] \rightarrow 0$ by bounded convergence, and as the joint law of $X_{n}, X$ is in $\mathcal{C}\left(\nu_{n}, \mu\right)$ the claim follows. Thus $\nu_{n} \rightarrow \mu$ implies $W_{2}\left(\nu_{n}, \mu\right) \rightarrow 0$ if we can control the second term in the above truncation.

Recall that $\mu_{n}=\frac{1}{n} \sum_{i=1}^{n} \delta_{X_{i}}$ satisfies $\mu_{n} \rightarrow \mu$ weakly a.s. by the law of large numbers. Therefore, following the above reasoning, we obtain
$$
\limsup _{n \rightarrow \infty} \mathbf{E}\left[W_{2}\left(\mu_{n}, \mu\right)^{2}\right] \leq \frac{8 \int d\left(x, x^{*}\right)^{3} \mu(d x)}{a}
$$
for every $a>0$. Thus the result follows by letting $a \rightarrow \infty$, provided we can show that $\int d\left(x, x^{*}\right)^{3} \mu(d x)<\infty$. But as $x \mapsto d\left(x, x^{*}\right)$ is 1-Lipschitz, this follows readily from condition 3 of Theorem 4.31. \(\square\)

We have now proved all the facts that were used above to establish Theorem 4.31. The proof of Theorem 4.31 is therefore complete.

\section*{Problems}
4.10 (The Gaussian $T_{2}$-inequality). As we have already proved the Gaussian concentration property using the entropy method, Theorem 4.31 implies that the standard Gaussian distribution $N(0,1)$ on $\mathbb{R}$ must satisfy the $T_{2}$ -inequality. It is instructive, however, to give a direct proof of this fact. By Theorem 4.31, this yields an alternative proof of Gaussian concentration.

Fix $X \sim \mu=N(0,1)$ and $\nu \ll \mu$. Denote their cumulative distribution functions as $F(t)=\mathbf{P}_{\mu}[X \leq t]$ and $G(t)=\mathbf{P}_{\nu}[X \leq t]$, and let $\varphi:=G^{-1} \circ F$.
\begin{itemize}
\item[a.] Show that
$$
W_{2}(\mu, \nu) \leq \mathbf{E}\left[|X-\varphi(X)|^{2}\right]^{1 / 2}, \quad D(\nu \| \mu)=\mathbf{E}\left[\log \frac{d \nu}{d \mu}(\varphi(X))\right] .
$$
\item[b.] Show that
$$
e^{-t^{2} / 2}=e^{-\varphi(t)^{2} / 2} \frac{d \nu}{d \mu}(\varphi(t)) \varphi^{\prime}(t) .
$$
\item[c.] Use Gaussian integration by parts (Lemma 2.23) to show that
$$
2 D(\nu \| \mu)=\mathbf{E}\left[|X-\varphi(X)|^{2}\right]+2 \mathbf{E}\left[\varphi^{\prime}(X)-1-\log \varphi^{\prime}(X)\right],
$$
and conclude that $N(0,1)$ satisfies the $T_{2}$-inequality with $\sigma=1$.
\end{itemize}
4.11 (Stochastic calculus and the Gaussian $T_{2}$-inequality). The goal of this problem is to give an alternative proof of the Gaussian $T_{2}$-inequality using stochastic calculus. The method developed here can be extended to prove the $T_{2}$-inequality for the laws of diffusion processes. For the purposes of this problem, we assume the reader is already familiar with stochastic calculus.

Fix $\mu=N(0,1)$ and $\nu \ll \mu$. Let $\left\{W_{t}\right\}_{t \in[0,1]}$ be standard Brownian motion under P, and define the probability measure $d \mathbf{Q}=\frac{d \nu}{d \mu}\left(W_{1}\right) d \mathbf{P}$.
\begin{itemize}
\item[a.] Show that for some nonanticipating process $\left\{\beta_{t}\right\}_{t \in[0,1]}$
$$
\frac{d \nu}{d \mu}\left(W_{1}\right)=\exp \left(\int_{0}^{1} \beta_{t} d W_{t}-\frac{1}{2} \int_{0}^{1} \beta_{t}^{2} d t\right)
$$
Hint: use the martingale representation theorem and Itô's formula.
\item[b.] Show that $\left\{Y_{t}\right\}_{t \in[0,1]}$ is Brownian motion under $\mathbf{Q}$, where
$$
Y_{t}:=W_{t}-\int_{0}^{t} \beta_{s} d s
$$
\item[c.] Argue that
$$
W_{2}(\mu, \nu)^{2} \leq \mathbf{E}_{\mathbf{Q}}\left[\int_{0}^{1} \beta_{t}^{2} d t\right]
$$
\end{itemize}
\begin{itemize}
\item[d.] Give a careful proof of the identity
$$
D(\nu \| \mu)=\mathbf{E}_{\mathbf{Q}}\left[\frac{1}{2} \int_{0}^{1} \beta_{t}^{2} d t\right]
$$
Conclude that $N(0,1)$ satisfies the $T_{2}$-inequality with $\sigma=1$.
\end{itemize}
4.12 (Sanov's theorem). We proved in Theorem 4.32 half of Sanov's theorem. The other half yields a matching upper bound: if $C$ is a set of probability measures on $\mathbb{X}$ that is compact for the weak convergence topology, then
$$
\limsup _{n \rightarrow \infty} \frac{1}{n} \log \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} \in C\right] \leq-\inf _{\nu \in C} D(\nu \| \mu) .
$$
Sanov's theorem therefore shows that relative entropy controls the exact asymptotic behavior, on a logarithmic scale, of the probability that empirical measures take values in a (sufficiently regular) unlikely set.

While only the lower bound in Sanov's theorem is needed in the proof of Theorem 4.31, it is instructive to prove the upper bound as well.
\begin{itemize}
\item[a.] Show that for any probability measure $\nu$ and bounded function $f$
$$
\frac{1}{n} \log \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} f\left(X_{k}\right)>\int f d \nu\right] \leq \log \int e^{f} d \mu-\int f d \nu
$$
\item[b.] Fix $\varepsilon>0$. Use the variational formula for entropy to show that for any probability measure $\nu$, there is a bounded continuous function $f_{\nu}$ such that
$$
\frac{1}{n} \log \mathbf{P}\left[\frac{1}{n} \sum_{k=1}^{n} f_{\nu}\left(X_{k}\right)>\int f_{\nu} d \nu\right] \leq-D(\nu \| \mu)+\varepsilon .
$$
\item[c.] Show that if $C$ is compact, then it can be covered by a finite number of sets of the form $\left\{\rho: \int f_{\nu} d \rho>\int f_{\nu} d \nu\right\}$ with $\nu \in C$.
\item[d.] Conclude the proof of the upper bound in Sanov's theorem.
\end{itemize}
4.13 ( $T_{2}$-inequality and log-Sobolev inequalities). We have developed two completely different methods to obtain concentration inequalities: the entropy method and the transportation method. The goal of this problem is to develop some connections between the two.
\begin{itemize}
\item[a.] Suppose that a probability $\mu$ on $\mathbb{R}^{d}$ satisfies the log-Sobolev inequality
$$
\operatorname{Ent}_{\mu}\left[e^{f}\right] \leq \frac{\sigma^{2}}{2} \mathbf{E}_{\mu}\left[\|\nabla f\|^{2} e^{f}\right] \quad \text { for all } f .
$$
Show that this implies that $\mu$ also satisfies the $T_{2}$-inequality.
\end{itemize}

By Theorem 4.31, the $T_{2}$-inequality is equivalent to dimension-free Euclidean concentration. We have just shown that the log-Sobolev inequality implies the $T_{2}$-inequality. One might hope that the converse is also true, that is, that $T_{2}$ implies log-Sobolev for probability measures on $\mathbb{R}^{d}$. This proves to be false, however: log-Sobolev is strictly stronger than $T_{2}$. It is possible to provide an explicit example that satisfies $T_{2}$ but not log-Sobolev (e.g., $\mu(d x) \propto$ $e^{-|x|^{3}-|x|^{9 / 4}-3 x^{2} \sin ^{2} x} d x$ on $\mathbb{R}$ ), but we omit the tedious verification of this fact.

Remarkably, however, it is easy to show that if $\mu$ satisfies the $T_{2}$-inequality, then it also satisfies the log-Sobolev inequality for convex functions. Moreover, for concave functions, the log-Sobolev inequality can even be improved!
\begin{itemize}
\item[a.] Show that for any measure $\mu$ and function $f$,
$$
\frac{\operatorname{Ent}_{\mu}\left[e^{f}\right]}{\mathbf{E}_{\mu}\left[e^{f}\right]} \leq \int f d \nu-\int f d \mu \quad \text { with } \quad d \nu=\frac{e^{f}}{\mathbf{E}_{\mu}\left[e^{f}\right]} d \mu
$$
\item[b.] Show that
$$
\begin{array}{ll}
\frac{\operatorname{Ent}_{\mu}\left[e^{f}\right]}{\mathbf{E}_{\mu}\left[e^{f}\right]} \leq \inf _{\mathbf{M} \in \mathbb{C}(\nu, \mu)} \mathbf{E}_{\mathbf{M}}[\nabla f(X) \cdot(X-Y)] & \text { for convex } f, \\
\frac{\operatorname{Ent}_{\mu}\left[e^{f}\right]}{\mathbf{E}_{\mu}\left[e^{f}\right]} \leq \inf _{\mathbf{M} \in \mathbb{C}(\nu, \mu)} \mathbf{E}_{\mathbf{M}}[\nabla f(Y) \cdot(X-Y)] & \text { for concave } f .
\end{array}
$$
\item[c.] Conclude that if $\mu$ satisfies the $T_{2}$-inequality, then
$$
\begin{array}{ll}
\operatorname{Ent}_{\mu}\left[e^{f}\right] \leq 2 \sigma^{2} \mathbf{E}_{\mu}\left[\|\nabla f\|^{2} e^{f}\right] & \\
\operatorname{Ent}_{\mu}\left[e^{f}\right] \leq 2 \sigma^{2} \mathbf{E}_{\mu}\left[\|\nabla f\|^{2}\right] \mathbf{E}_{\mu}\left[e^{f}\right] & \\
\text { for convex } f
\end{array}
$$
\item[d.] Deduce a version of the Gaussian concentration property (Theorem 3.25) for concave functions with improved variance proxy.
\end{itemize}
4.14 (Inf-convolution inequalities). The goal of this problem is to develop an alternative formulation of the $T_{2}$-inequality that is particularly useful for analysis of probability measures on $\mathbb{R}^{d}$. Before we state this alternative formulation, we must develop an analogue of Monge-Kantorovich duality for $W_{2}$.
\begin{itemize}
\item[a.] Let $(\mathbb{X}, d)$ be a separable metric space. Show that
$$
W_{2}(\mu, \nu)^{2}=\sup _{g(x)-f(y) \leq d(x, y)^{2}}\left\{\mathbf{E}_{\nu} g-\mathbf{E}_{\mu} f\right\} .
$$
Hint: emulate the proof of Theorem 4.13 and Problem 4.3.
\end{itemize}
For any function $f$, define the inf-convolution
$$
Q_{t} f(x):=\inf _{y \in \mathbb{X}}\left\{f(y)+\frac{1}{2 t} d(x, y)^{2}\right\} .
$$
We will show that for any probability $\mu$ on a separable metric space $(\mathbb{X}, d)$,
$$
W_{2}(\mu, \nu) \leq \sqrt{2 \sigma^{2} D(\nu \| \mu)} \quad \text { for all } \nu \quad \text { iff } \quad \mathbf{E}_{\mu}\left[e^{Q_{\sigma^{2}}\left\{f-\mathbf{E}_{\mu}[f]\right\}}\right] \leq 1 \quad \text { for all } f .
$$
The latter inequality is called an inf-convolution inequality.
\begin{itemize}
\item[b.] Prove the equivalence between the $T_{2}$ and inf-convolution inequalities. Hint: emulate the proof of Theorem 4.8.
\end{itemize}
Let $\mu$ be a probability measure on $\mathbb{R}^{d}$ that satisfies the $T_{2}$-inequality. We have seen above that this does not necessarily imply that $\mu$ satisfies a log-Sobolev inequality. However, we will presently show that $\mu$ must at least satisfy a Poincaré inequality whenever the $T_{2}$-inequality holds.
\begin{itemize}
\item[c.] Given any sufficiently smooth function $f: \mathbb{R}^{d} \rightarrow \mathbb{R}$, show that the function $v(t, x)=Q_{t} f(x)$ is the (Hopf-Lax) solution of the Hamilton-Jacobi equation
$$
\frac{\partial v}{\partial t}+\frac{1}{2}\|\nabla v\|^{2}=0, \quad v(0, \cdot)=f .
$$
\item[d.] Show that if a probability $\mu$ on $\mathbb{R}^{d}$ satisfies the $T_{2}$-inequality, then
$$
\operatorname{Var}_{\mu}[f] \leq \sigma^{2} \mathbf{E}_{\mu}\left[\|\nabla f\|^{2}\right] \quad \text { for all } f .
$$
Hint: apply the inf-convolution inequality to $t f$ and expand around $t=0$.
\end{itemize}

\section*{Notes}
§4.1. Historically, the metric approach to concentration was the first to be developed. The formulation in terms of Lipschitz functions dates back to the first proof of the Gaussian concentration property due to Tsirelson, Ibragimov, and Sudakov [140] using stochastic calculus, while the fundamental importance of Lipschitz concentration and its connection with with isoperimetric problems (Problem 4.2) was emphasized and systematically exploited by Milman in the context of Banach space theory [98]. A comprehensive treatment of these ideas can be found in [84]. Theorem 4.8 is due to [21]. The Gibbs variational principle dates back to the inception of statistical mechanics [69, Theorem III, p. 131]. Pinsker's inequality is a basic fact in information theory [42].
§4.2. The texts by Villani [149, 150] are a fantastic source on optimal transportation problems and their connections with other areas of mathematics. An elementary introduction to linear programming duality is given in [66] (in fact, linear programming duality was invented by Kantorovich in order to prove Theorem 4.13, see [145] for historical comments). The continuous extension in Problem 4.3 was inspired by the treatment in [56]. The optimal coupling for the trivial metric was constructed in [50].

The transportation method for proving concentration inequalities is due to Marton [90]. Both the tensorization method and Problem 4.5 are from [90]. The general formulation of Theorem 4.15 given here was taken from [25].
§4.3. Talagrand's concentration inequality was developed in [124, 129] in an isoperimetric form in terms of a "convex distance" from a point to a set (an
entire family of related inequalities is obtained there as well). A detailed exposition of these results can be found in [133, 84]. It was realized by Marton [91] that Talagrand's inequality can be proved using the transportation method using the asymmetric "distance" $d_{2}$, and the proof we give is due to her (with a simplified proof for $n=1$ due to Samson [116]). The general inequalities from [129] can also be recovered by the transportation method [45]. Problems 4.7 and 4.8 were inspired by the presentation in [51]. Problem 4.9 is from [124]. It is also possible to prove Talagrand's concentration inequality indirectly (through its isoperimetric form) using log-Sobolev methods; see [25].
§4.4. That the $T_{2}$-inequality suffices for dimension-free Euclidean transportation was noted by Talagrand [134]. Problem 4.10 follows the proof in [134] that the Gaussian measure satisfies the $T_{2}$-inequality. The stochastic calculus proof of Problem 4.11 is taken from [49]. Theorem 4.31 is due to Gozlan [72]. Sanov's theorem is a classical result in large deviations theory [46]; the proof given here was taken from lecture notes by Varadhan. Problem 4.13 is from [116]. The connection between concentration and inf-convolutions is due to Maurey [93]; Problem 4.14 follows the presentation in [84].

\section*{Part II}

\section*{Suprema}

\section*{Maxima, approximation, and chaining}

We have shown in the previous chapters that in many cases a function $f\left(X_{1}, \ldots, X_{n}\right)$ of i.i.d. random variables is close to its mean $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$. The concentration phenomenon says nothing, however, about the magnitude of the mean $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ itself. One cannot hope to address such questions at the same level as generality as we investigated concentration: some additional structure is needed in order to develop any meaningful theory.

The type of structure that will be investigated in the sequel are suprema
$$
F=\sup _{t \in T} X_{t},
$$
where $\left\{X_{t}\right\}_{t \in T}$ is a random process that is defined on some index set $T$. Such problems arise in numerous high-dimensional applications, such as random matrix theory and probability in Banach spaces, control of empirical processes in statistics and machine learning, random optimization problems, etc. It is typically the case that the distribution of individual $X_{t}$ is well understood, so that the main difficulty lies in understanding the effect of the supremum. To this end, we formulated in Chapter 1 the following informal principle:

> If $\left\{X_{t}\right\}_{t \in T}$ is "sufficiently continuous," the magnitude of $\sup _{t \in T} X_{t}$ is controlled by the "complexity" of the index set $T$.
In the sequel, we proceed to make this informal idea precise.

\subsection*{5.1 Finite maxima}

Before we can develop a general theory to control suprema of random processes, we must understand the simplest possible situation: the maximum of a finite number of random variables, that is, the case where the index set $T$ has finite cardinality $|T|<\infty$. In fact, this special case will form the most basic ingredient of our theory. To develop a more general theory, the fundamental idea in the sequel will be to approximate the supremum over a general
index set by the maximum over a finite set in increasingly sophisticated ways. By appropriately combining these two basic ingredients-finite maxima and approximation-we will develop powerful tools that yield remarkably sharp control over the suprema of many random processes.

How can one bound the maximum of a finite number of random variables? The most naive approach imaginable is to bound the supremum by a sum:
$$
\sup _{t \in T} X_{t} \leq \sum_{t \in T}\left|X_{t}\right| .
$$
Plugging this trivial fact into an expectation, we obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq|T| \sup _{t \in T} \mathbf{E}\left|X_{t}\right| .
$$
Thus if we can control the magnitude of every random variable $X_{t}$ individually, then we obtain a bound that grows linearly in the cardinality $|T|$.

Of course, bounding a maximum by a sum is an exceedingly crude idea, and it seems unlikely a priori that one could draw any remotely accurate conclusions from such a procedure. Nonetheless, this simple idea is not a bad as it may appear on first sight if we use it a bit more carefully. Suppose, for example, that the random variables $X_{t}$ have bounded $p$ th moment. Then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \mathbf{E}\left[\sup _{t \in T}\left|X_{t}\right|^{p}\right]^{1 / p} \leq|T|^{1 / p} \sup _{t \in T} \mathbf{E}\left[\left|X_{t}\right|^{p}\right]^{1 / p},
$$
where we have bounded the maximum by a sum after applying Jensen's inequality. This has significantly improved the dependence on the cardinality from $|T|$ to $|T|^{1 / p}$. Evidently our control of the maximum of random variables is closely related to the tail behavior of these random variables: the thinner the tails (i.e., the larger $p$ ), the better we can control their maximum. Once this idea has been understood, however, there is no need to stop at moments: if the random variables $X_{t}$ possess a finite moment generating function, we can apply an exponential transformation precisely as in the development of Chernoff bounds in section 3.1 to estimate the maximum.

Lemma 5.1 (Maximal inequality). Suppose that $\log \mathbf{E}\left[e^{\lambda X_{t}}\right] \leq \psi(\lambda)$ for all $\lambda \geq 0$ and $t \in T$, where $\psi$ is convex and $\psi(0)=\psi^{\prime}(0)=0$. Then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \psi^{*-1}(\log |T|),
$$
where $\psi^{*}(x)=\sup _{\lambda \geq 0}\{\lambda x-\psi(\lambda)\}$ denotes the Legendre dual of the function $\psi$. In particular, if $\bar{X}_{t}$ is $\sigma^{2}$-subgaussian for every $t \in T$, we have
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \sqrt{2 \sigma^{2} \log |T|} .
$$

Proof. By Jensen's inequality, we have for any $\lambda>0$
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \frac{1}{\lambda} \log \mathbf{E}\left[e^{\lambda \sup _{t \in T} X_{t}}\right] \leq \frac{1}{\lambda} \log \sum_{t \in T} \mathbf{E}\left[e^{\lambda X_{t}}\right] \leq \frac{\log |T|+\psi(\lambda)}{\lambda} .
$$
As $\lambda>0$ is arbitrary, we can now optimize over $\lambda$ on the right hand side. In the special case that $X_{t}$ is $\sigma^{2}$-subgaussian (so that $\psi(\lambda)=\lambda^{2} \sigma^{2} / 2$ ), we obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \inf _{\lambda>0}\left[\frac{\log |T|}{\lambda}+\frac{\sigma^{2} \lambda}{2}\right]=\sqrt{2 \sigma^{2} \log |T|} .
$$
In the general case, the only difficulty is to evaluate the infimum in
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \inf _{\lambda>0} \frac{\log |T|+\psi(\lambda)}{\lambda}=\psi^{*-1}(\log |T|) .
$$
Suppose $\psi^{*}$ is invertible. Note that $\left\{\psi^{*}(z)+\psi(\lambda)\right\} / \lambda \geq z$ for all $\lambda>0$ by the definition of $\psi^{*}$, and that the inequality is attained if we choose $\lambda$ to be the optimizer in the definition of $\psi^{*}$. Setting $\psi^{*}(z)=\log |T|$ yields the conclusion.

It remains to show that that $\psi^{*}$ is invertible. As $\psi^{*}$ is the supremum of linear functions, $x \mapsto \psi^{*}(x)$ is convex and strictly increasing except at those values $x$ where the maximum in the definition of $\psi^{*}$ is attained at $\lambda=0$, that is, when $\lambda x-\psi(\lambda) \leq-\psi(0)$ for all $\lambda \geq 0$. By the first-order condition for convexity, the latter occurs if and only if $x \leq \psi^{\prime}(0)=0$. Moreover, as $\psi^{*}(0)=0$, we conclude that $x \mapsto \psi^{*}(x)$ is convex, strictly increasing, and nonnegative for $x \geq 0$. Thus the inverse $\psi^{*-1}(x)$ is well defined for $x \geq 0$. \(\square\)

Lemma 5.1 should be viewed as an analogue of the Chernoff bound of Lemma 3.1 in the setting of maxima of random variables. Recall that the Chernoff bound states that if $\log \mathbf{E}\left[e^{\lambda X_{t}}\right] \leq \psi(\lambda)$ for all $\lambda \geq 0$ and $t \in T$, then
$$
\mathbf{P}\left[X_{t} \geq x\right] \leq e^{-\psi^{*}(x)} \quad \text { for all } x \geq 0, t \in T \text {. }
$$
Thus our bound on the magnitude of the maximum depends on $|T|$ as the inverse of the tail probability of the individual random variables (as the inverse of the function $e^{\psi^{*}(x)}$ is $\left.\psi^{*-1}(\log x)\right)$. This is not a coincidence. In fact, we can use the Chernoff bound directly to estimate the tail probabilities of the maximum (rather than the expectation as in Lemma 5.1) as follows.

Lemma 5.2 (Maximal tail inequality). Suppose that $\log \mathbf{E}\left[e^{\lambda X_{t}}\right] \leq \psi(\lambda)$ for all $\lambda \geq 0$ and $t \in T$, where $\psi$ is convex and $\psi(0)=\psi^{\prime}(0)=0$. Then
$$
\mathbf{P}\left[\sup _{t \in T} X_{t} \geq \psi^{*-1}(\log |T|+u)\right] \leq e^{-u} \quad \text { for all } u \geq 0 .
$$
In particular, if $X_{t}$ is $\sigma^{2}$-subgaussian for every $t \in T$, we have
$$
\mathbf{P}\left[\sup _{t \in T} X_{t} \geq \sqrt{2 \sigma^{2} \log |T|}+x\right] \leq e^{-x^{2} / 2 \sigma^{2}} \quad \text { for all } x \geq 0 .
$$

Proof. We readily estimate using the Chernoff bound
$$
\mathbf{P}\left[\sup _{t \in T} X_{t} \geq x\right]=\mathbf{P}\left[\bigcup_{t \in T}\left\{X_{t} \geq x\right\}\right] \leq \sum_{t \in T} \mathbf{P}\left[X_{t} \geq x\right] \leq e^{\log |T|-\psi^{*}(x)} .
$$
Writing $u=\psi^{*}(x)-\log |T|$ yields the first inequality (the invertibility of $\psi^{*}$ was shown in the proof of Lemma 5.1). In the subgaussian case,
$$
\psi^{*-1}(\log T+u)=\sqrt{2 \sigma^{2}(\log |T|+u)} \leq \sqrt{2 \sigma^{2} \log |T|}+\sqrt{2 \sigma^{2} u}
$$
yields the second inequality. \(\square\)

The argument used in the proof of Lemma 5.2 is called a union bound: we have estimated the probability of a union of events by the sum of the probabilities $\mathbf{P}[A \cup B] \leq \mathbf{P}[A]+\mathbf{P}[B]$. This crude estimate plays exactly the same role in the proof of Lemma 5.2 as does bounding the maximum of random variables by their sum in the proof of Lemma 5.1.

Remark 5.3. While this may not be evident at the outset, the proofs of Lemmas 5.1 and 5.2 are based on precisely the same idea. Indeed, the union bound is merely another example of bounding a maximum by a sum:
$$
\mathbf{P}\left[A_{1} \cup \cdots \cup A_{n}\right]=\mathbf{E}\left[\max \left\{\mathbf{1}_{A_{1}}, \ldots, \mathbf{1}_{A_{n}}\right\}\right] \leq \mathbf{E}\left[\mathbf{1}_{A_{1}}\right]+\cdots+\mathbf{E}\left[\mathbf{1}_{A_{n}}\right] .
$$
Lemmas 5.1 and 5.2 are therefore ultimately implementing the same bound in a slightly different way. In fact, is not difficult to deduce a form of Lemma 5.1 with a slightly worse constant directly from Lemma 5.2 by integrating the tail bound, that is, using $\mathbf{E}[Z]=\int_{0}^{\infty} \mathbf{P}[Z \geq z] d z$ for $Z \geq 0$.

We have obtained above some simple bounds on the maximum of a finite number of random variables. How good are these bounds? There are several reasons to be suspicious. On the one hand, we have obtained our estimates in an exceedingly crude fashion by bounding a maximum by a sum. On the other hand, while we made assumptions about the tail behavior of the individual variables $X_{t}$, we made no assumptions of any kind about the joint distribution of $\left\{X_{t}\right\}_{t \in T}$. One would expect that dependencies between the random variables $X_{t}$ to make a significant difference to their maximum. As an extreme example, suppose $\left\{X_{t}\right\}_{t \in T}$ are completely dependent in the sense that $X_{t}=X_{s}$ for all $t, s \in T$. Then $\mathbf{E}\left[\sup _{t} X_{t}\right]=\mathbf{E}\left[X_{s}\right]$ does not depend on $|T|$ at all, whereas the bound in Lemma 5.1 necessarily grows with $|T|$. Of course, there is no contradiction: Lemma 5.1 is correct, but is evidently far from sharp in the presence of strong dependence between the random variables $X_{t}$.

Remarkably, however, Lemmas 5.1 and 5.2 prove to be essentially sharp when the random variables $\left\{X_{t}\right\}_{t \in T}$ are independent. It is perhaps surprising that a method as crude as bounding a maximum by a sum would lead to a sharp result in any nontrivial situation. However, it turns out that this idea is not as bad as may be expected on first sight in the presence of independence.

For example, consider the union bound $\mathbf{P}[A \cup B] \leq \mathbf{P}[A]+\mathbf{P}[B]$. Equality holds when $A$ and $B$ are disjoint, but this is certainly not the case in the proof of Lemma 5.2. Nonetheless, when $A$ and $B$ are independent, the probability that they occur simultaneously is much smaller than the individual probabilities, so that we still have $\mathbf{P}[A \cup B] \gtrsim \mathbf{P}[A]+\mathbf{P}[B]$. This idea will be exploited in Problem 5.1 below to show that Lemmas 5.1 and 5.2 are essentially sharp in the independent case. When viewed in terms of a sum of random variables, we see that in this setting the sum is dominated by its largest term, so that approximating the maximum by a sum is not such a bad idea after all.

\section*{Problems}
5.1 (Maxima of independent random variables). The proofs of the maximal inequalities in the present section rely on a very crude device: bounding the maximum of random variable by a sum. Nonetheless, when the random variables are independent, the bounds we obtain above are often sharp. To understand why, we must prove lower bounds of the same order.

It is easiest to consider first the setting of Lemma 5.2. Let us begin by proving matching upper and lower union bounds for independent events.
\begin{itemize}
\item[a.] Show that if $A_{1}, \ldots, A_{n}$ are independent events, then
$$
\left(1-e^{-1}\right)\left\{1 \wedge \sum_{k=1}^{n} \mathbf{P}\left[A_{k}\right]\right\} \leq \mathbf{P}\left[\bigcup_{k=1}^{n} A_{k}\right] \leq 1 \wedge \sum_{k=1}^{n} \mathbf{P}\left[A_{k}\right] .
$$
Hint: $\prod_{k=1}^{n}\left\{1-x_{k}\right\} \leq \exp \left(-\sum_{k=1}^{n} x_{k}\right)$ and $1-e^{-x} \geq\left(1-e^{-1}\right) 1 \wedge x$.
\item[b.] Let $\eta^{*}$ be a strictly increasing convex function. Suppose that
$$
\mathbf{P}\left[X_{t} \geq x\right] \geq e^{-\eta^{*}(x)} \quad \text { for all } x \geq 0, t \in T,
$$
and that $\left\{X_{t}: t \in T\right\}$ are independent. Conclude that for $u \geq 0$
$$
\mathbf{P}\left[\sup _{t \in T} X_{t} \geq \eta^{*-1}(\log |T|+u)\right] \geq\left(1-e^{-1}\right) e^{-u},
$$
and compare with the corresponding upper bound in Lemma 5.2.
\end{itemize}

Now that we have obtained a lower bound on the tail probability of the maximum (corresponding to the upper bound of Lemma 5.2), we can obtain a lower bound on the expectation of the maximum (corresponding to the upper bound of Lemma 5.1) by integrating the tail bound.
\begin{itemize}
\item[c.] Deduce from the previous part that for $x \geq 0$
$$
\mathbf{P}\left[\sup _{t \in T} X_{t} \geq \eta^{*-1}(2 \log |T|) / 2+x\right] \geq\left(1-e^{-1}\right) e^{-\eta^{*}(2 x) / 2} .
$$
Hint: use concavity of $\eta^{*-1}$.
\end{itemize}
\begin{itemize}
\item[d.] Conclude that if
$$
e^{-\eta^{*}(x)} \leq \mathbf{P}\left[X_{t} \geq x\right] \leq e^{-\psi^{*}(x)} \quad \text { for all } x \geq 0, t \in T,
$$
then we have
$$
\eta^{*-1}(\log |T|)+\sup _{t \in T} \mathbf{E}\left[0 \wedge X_{t}\right] \lesssim \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \lesssim \psi^{*-1}(\log |T|) .
$$
Hint: use $\mathbf{E}[0 \vee Z]=\int_{0}^{\infty} \mathbf{P}[Z \geq x] d x$.
\end{itemize}

The upper and lower bound in the previous part are generally of the same order, provided that we start with upper and lower bounds on $\mathbf{P}\left[X_{t} \geq x\right]$ of the same order. For example, let us consider the case of Gaussian variables.
\begin{itemize}
\item[e.] For $X \sim N(0,1)$, show that
$$
\mathbf{P}[X \geq x] \geq \frac{e^{-x^{2}}}{2 \sqrt{2}} \quad \text { for all } x \geq 0 .
$$
Hint: write the probability as an integral and use $(v+x)^{2} \leq 2 v^{2}+2 x^{2}$.
\item[f.] Let $X_{1}, \ldots, X_{n}$ be i.i.d. Gaussian random variables with zero mean and unit variance. Show that the above bound implies
$$
\frac{1-e^{-1}}{2} \sqrt{2 \log n 2^{-3 / 4}}-\frac{1}{\sqrt{2 \pi}} \leq \mathbf{E}\left[\max _{i \leq n} X_{i}\right] \leq \sqrt{2 \log n} .
$$
In particular, $c \sqrt{\log n} \leq \mathbf{E}\left[\max _{i \leq n} X_{i}\right] \leq C \sqrt{\log n}$ for $n$ sufficiently large.
\item[g.] If $X_{1}, X_{2}, \ldots$ are i.i.d. Gaussian, prove the asymptotic
$$
\frac{\max _{i \leq n} X_{i}}{\sqrt{2 \log n}} \xrightarrow{n \rightarrow \infty} 1 \quad \text { in probability. }
$$
Hint: for the upper bound, see Problem 3.5. For the lower bound, proceed analogously using a suitable improvement on the Gaussian tail lower bound obtained above (use $(v+x)^{2} \leq\left(1+\varepsilon^{-1}\right) v^{2}+(1+\varepsilon) x^{2}$ ).
\end{itemize}
5.2 (Approximating a maximum by a sum). Show that for $\lambda>0$
$$
\max _{t \in T} X_{t} \leq \frac{1}{\lambda} \log \sum_{t \in T} e^{\lambda X_{t}} \leq \max _{t \in T} X_{t}+\frac{\log |T|}{\lambda} .
$$
Thus when $\lambda$ is large, the sum is increasingly dominated by its largest term. This simple observation is often useful in problems where a smooth approximation of the maximum function $x \mapsto \max _{i} x_{i}$ is needed.
5.3 (Johnson-Lindenstrauss lemma). The following functional analysis result has found many applications in computer science and signal processing.

Let $x_{1}, \ldots, x_{n}$ be points in a Hilbert space $H$. Then for every $0<\varepsilon<1$ and $k \gtrsim \varepsilon^{-2} \log n$, there exists a linear map $T: H \rightarrow \mathbb{R}^{k}$ such that
$$
(1-\varepsilon)\left\|x_{i}-x_{j}\right\| \leq\left\|T x_{i}-T x_{j}\right\| \leq(1+\varepsilon)\left\|x_{i}-x_{j}\right\| \quad \text { for all } 1 \leq i, j \leq n \text {. }
$$
This result should interpreted in terms of compression: if we want to store the distances between $n$ points in a data structure, and if we tolerate a small distortion of order $\varepsilon$, it suffices to store an $n \times k$ matrix of size $\sim n \log n$ rather than the full $n \times n$ distance matrix of size $\sim n^{2}$.

At first sight, the Johnson-Lindenstrauss lemma has nothing to do with probability: it is a deterministic statement about the geometry of Hilbert spaces. However, the easiest way to find $T$ is to select it randomly!
\begin{itemize}
\item[a.] Argue that we can assume without loss of generality that $H=\mathbb{R}^{n}$.
\item[b.] For a $k \times n$ random matrix $T$ such that $T_{i j}$ are i.i.d. $N\left(0, k^{-1}\right)$, show that
$$
\mathbf{P}[\|\|T z\|-\mathbf{E}\| T z\|\mid \geq \varepsilon\| z \|] \leq 2 e^{-k \varepsilon^{2} / 2} \quad \text { for } z \in \mathbb{R}^{n} .
$$
Hint: Gaussian concentration.
\item[c.] Show that
$$
\sqrt{1-k^{-1}}\|z\| \leq \mathbf{E}\|T z\| \leq\|z\|,
$$
and conclude that for $0<\varepsilon<1$ and $k \geq \varepsilon^{-1}$
$$
\mathbf{P}[(1-\varepsilon)\|z\|<\|T z\|<(1+\varepsilon)\|z\|] \geq 1-2 e^{-k \varepsilon^{2} / 8} \quad \text { for } z \in \mathbb{R}^{n} .
$$
Hint: Use $\mathbf{E}\|T z\| \leq \mathbf{E}\left[\|T z\|^{2}\right]^{1 / 2}$ for the upper bound. For the lower bound, estimate $\operatorname{Var}\|T z\|$ from above using the Gaussian Poincaré inequality.
\item[d.] Show that if $k>24 \varepsilon^{-2} \log n$, then
$$
\mathbf{P}\left[(1-\varepsilon)\left\|x_{i}-x_{j}\right\|<\left\|T x_{i}-T x_{j}\right\|<(1+\varepsilon)\left\|x_{i}-x_{j}\right\| \text { for all } i, j\right]>0 .
$$
Hint: use a union bound.
\end{itemize}

\subsection*{5.2 Covering, packing, and approximation}

If the set $T$ is infinite, the maximal inequalities of the previous section provide no information. This is, however, not surprising. We have seen that the inequalities for finite maxima work well when the random variables are independent. On the other hand, suppose that $T$ is infinite but that $t \mapsto X_{t}$ is continuous in a suitable sense. Then $\lim _{t \rightarrow s} X_{t}=X_{s}$, so $X_{t}$ and $X_{s}$ must be strongly dependent when $t$ and $s$ are nearby points! Thus the lack of independence should in fact help us to control the infinite supremum: we should apply the maximal inequalities of the previous section only to a finite number
of well-separated points (at which the process might be expected to be nearly independent), and use continuity to control the fluctuations of the remaining (strongly dependent) degrees of freedom. In this section, we will develop the crudest illustration of this principle, which will be systematically developed in the sequel into a powerful machinery to control suprema.

To implement the above idea, we need to have a quantitative notion of continuity. In this section, we will use the simplest (but, as we will see, often unsatisfactory) such notion for random processes.

Definition 5.4 (Lipschitz process). The random process $\left\{X_{t}\right\}_{t \in T}$ is called Lipschitz for a metric $d$ on $T$ if there exists a random variable $C$ such that
$$
\left|X_{t}-X_{s}\right| \leq C d(t, s) \quad \text { for all } t, s \in T \text {. }
$$

Given a Lipschitz process, our aim is to approximate the supremum over $T$ by the maximum over a finite set $N$, to which we will apply the inequalities of the previous section. To obtain a good bound, we have two competing demands: on the one hand, we would like the set $N$ to be as small as possible (so that the bound on the maximum is small); on the other hand, to control the approximation error, we must make sure that every point in $T$ is close to at least one of the points in $N$. This leads to the following concept.

Definition 5.5 ( $\epsilon$-net and covering number). A set $N$ is called an $\varepsilon$-net for $(T, d)$ if for every $t \in T$, there exists $\pi(t) \in N$ such that $d(t, \pi(t)) \leq \varepsilon$. The smallest cardinality of an $\varepsilon$-net for $(T, d)$ is called the covering number
$$
N(T, d, \varepsilon):=\inf \{|N|: N \text { is an } \varepsilon \text {-net for }(T, d)\} .
$$

The covering number $N(T, d, \varepsilon)$ should be viewed as a measure of the complexity of the set $T$ at the scale $\varepsilon$ : the more complex $T$, the more points we will need to approximate its structure up to a fixed precision. Alternatively, we can interpret the covering number as describing the geometry of the metric space $(T, d)$. Indeed, let $B(t, \varepsilon)=\{s: d(t, s) \leq \varepsilon\}$ be a ball of radius $\varepsilon$. Then
$$
N \text { is an } \varepsilon \text {-net } \quad \text { if and only if } \quad T \subseteq \bigcup_{t \in N} B(t, \varepsilon),
$$
so that the covering number $N(T, d, \varepsilon)$ is the smallest number of balls of radius $\varepsilon$ needed to cover $T$ (hence the name). We can therefore interpret the covering number as a measure of the degree of (non-)compactness of $(T, d)$.

Remark 5.6. In many applications, we may want to compute the supremum $\sup _{t \in T} X_{t}$ of a stochastic process $\left\{X_{t}\right\}_{t \in S}$ that is defined on a larger index set $S \supset T$. In this case, even though we are only interested in the process on the set $T$, it is not necessary to require that the $\varepsilon$-net $N$ is a subset of $T$ : it can be convenient to approximate the set $T$ by points in $S \backslash T$ also. For this reason, we have not insisted in the above definition that $N \subseteq T$.

We are now ready to develop our first bound on the supremum of a random process. We adopt the notation of Definitions 5.4 and 5.5.

Lemma 5.7 (Lipschitz maximal inequality). Suppose $\left\{X_{t}\right\}_{t \in T}$ is a Lipschitz process (Definition 5.4) and $X_{t}$ is $\sigma^{2}$-subgaussian for every $t \in T$. Then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \inf _{\varepsilon>0}\left\{\varepsilon \mathbf{E}[C]+\sqrt{2 \sigma^{2} \log N(T, d, \varepsilon)}\right\} .
$$

Note that this result is indeed a simple incarnation of the informal principle formulated in Chapter 1: if the process $X_{t}$ is "sufficiently continuous," then $\sup _{t \in T} X_{t}$ is controlled by the "complexity" of the index set $T$.

Proof. Let $\varepsilon>0$ and let $N$ be an $\varepsilon$-net. Then
$$
\sup _{t \in T} X_{t} \leq \sup _{t \in T}\left\{X_{t}-X_{\pi(t)}\right\}+\sup _{t \in T} X_{\pi(t)} \leq C \varepsilon+\max _{t \in N} X_{t} .
$$
Taking the expectation and using Lemma 5.1 yields
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \varepsilon \mathbf{E}[C]+\sqrt{2 \sigma^{2} \log |N|} .
$$
Optimizing over $\varepsilon$-nets $N$ and $\varepsilon>0$ yields the result. \(\square\)

Remark 5.8. The idea behind Lemma 5.7 is that it allows us to trade off between exploiting independence (better at large scales) and controlling for dependence (worse at large scales). However, note that we never explicitly assume or use independence in the proof: instead, the distance $d$ could be interpreted as a proxy for the degree of independence. While the conclusion of Lemma 5.7 does not depend on this validity of this interpretation, we expect that such bounds (and the more powerful bounds to be developed in the sequel) will be the most effective when the distance $d$ is chosen in such a way that large distance does indeed correspond to more independence. This is often the case in practice. In the case of Gaussian processes, for example, we will see in the next chapter that this idea holds to such a degree that we can obtain matching upper and lower bounds for the supremum of Gaussian processes in terms of the geometry of the index set $(T, d)$, albeit in a much more sophisticated manner than is captured by the trivial Lemma 5.7.

Remark 5.9. When $N(T, d, \varepsilon)=\infty$, the bound of Lemma 5.7 is infinite. However, note that if $X_{1}, X_{2}, \ldots$ are i.i.d. unbounded random variables, then we already have $\sup _{i} X_{i}=\infty$ a.s. It is therefore to be expected that the supremum of a random process will typically indeed be infinite if it contains infinitely many independent degrees of freedom. Thus the fact that $N(T, d, \varepsilon)=\infty$ (which means there are infinitely many points in $T$ that are well separated) yields an infinite bound is not a shortcoming of Lemma 5.7. To obtain a finite supremum for noncompact index sets $T$ one must often add a penalty inside the supremum; such problems will be investigated in section 5.4 below.

In the remainder of this section, we will illustrate the application of Lemma 5.7 using two illuminating examples. Along the way, we will develop some useful examples of how one can control covering numbers.

Example 5.10 (Random matrices). Let $M$ be an $n \times m$ random matrix such that $M_{i j}$ are independent $\sigma^{2}$-subgaussian random variables. We would like to estimate the magnitude of the operator norm
$$
\|M\|:=\sup _{v \in B_{2}^{n}, w \in B_{2}^{m}}\langle v, M w\rangle=\sup _{(v, w) \in T} X_{v, w},
$$
where $B_{2}^{n}=\left\{x \in \mathbb{R}^{n}:\|x\| \leq 1\right\}$ is the Euclidean unit ball in $\mathbb{R}^{n}$ and
$$
T:=B_{2}^{n} \times B_{2}^{m}, \quad X_{v, w}:=\langle v, M w\rangle=\sum_{i=1}^{n} \sum_{j=1}^{m} v_{i} M_{i j} w_{j} .
$$
It follows immediately from Azuma's inequality (Lemma 3.7) that $X_{v, w}$ is $\sigma^{2}$-subgaussian for every $(v, w) \in T$. On the other hand, note that
$$
\begin{aligned}
\left|X_{v, w}-X_{v^{\prime}, w^{\prime}}\right| & =\left|\langle v, M w\rangle-\left\langle v^{\prime}, M w^{\prime}\right\rangle\right| \\
& \leq\left|\left\langle v-v^{\prime}, M w\right\rangle\right|+\left|\left\langle v^{\prime}, M\left(w-w^{\prime}\right\rangle\right\rangle\right| \\
& \leq\left\|v-v^{\prime}\right\|\|M\|\|w\|+\left\|v^{\prime}\right\|\|M\|\left\|w-w^{\prime}\right\| \\
& \leq\|M\|\left\{\left\|v-v^{\prime}\right\|+\left\|w-w^{\prime}\right\|\right\}
\end{aligned}
$$
for $(v, w) \in T$. If we define a metric on $T$ as
$$
d\left((v, w),\left(v^{\prime}, w^{\prime}\right)\right):=\left\|v-v^{\prime}\right\|+\left\|w-w^{\prime}\right\|,
$$
we see that the random process $\left\{X_{v, w}\right\}_{(v, w) \in T}$ is Lipschitz for the metric $d$. Note that the random Lipschitz constant happens to be $\|M\|$, which is in fact the quantity we are trying to control in the first place! This is a rather peculiar situation, but we can nonetheless readily apply Lemma 5.7: this yields
$$
\mathbf{E}[\|M\|] \leq \varepsilon \mathbf{E}[\|M\|]+\sqrt{2 \sigma^{2} \log N(T, d, \varepsilon)}
$$
for every $\varepsilon>0$, which we can rearrange to obtain
$$
\mathbf{E}[\|M\|] \leq \inf _{\varepsilon>0} \frac{\sigma \sqrt{2}}{1-\varepsilon} \sqrt{\log N(T, d, \varepsilon)} .
$$
What remains is to estimate the covering number. To this end, we must introduce an additional idea that will be of significant importance in the sequel.

How can one construct a small $\varepsilon$-net $N$ ? The defining property of an $\varepsilon$-net is that every point in $T$ is within a distance at most $\varepsilon$ of some point in $N$. We can always achieve this by choosing a very dense set $N$. However, if we want $|N|$ to be small, we should intuitively choose the points in $N$ to be as far apart as possible. This motivates the following definition.

Definition 5.11 ( $\varepsilon$-packing and packing number). A set $N \subseteq T$ is called an $\varepsilon$-packing of $(T, d)$ if $d\left(t, t^{\prime}\right)>\varepsilon$ for every $t, t^{\prime} \in N, t \neq t^{\prime}$. The largest cardinality of an $\varepsilon$-packing of $(T, d)$ is called the packing number
$$
D(T, d, \varepsilon):=\sup \{|N|: N \text { is an } \varepsilon \text {-packing of }(T, d)\} .
$$

The key idea, which was already hinted at above, is that the notion of packing dual to the notion of covering, as is made precise by the following result. This means that we can use covering and packing interchangeably (up to constants). In some cases it is easier to estimate packing numbers than covering numbers, as we will see shortly. On the other hand, we will see in the following chapter that packing numbers arise naturally when we aim to prove lower bounds for the suprema of random processes (as opposed to upper bounds which are considered exclusively in this chapter).

Lemma 5.12 (Duality between covering and packing). For every $\varepsilon>0$
$$
D(T, d, 2 \varepsilon) \leq N(T, d, \varepsilon) \leq D(T, d, \varepsilon) .
$$

Note that this can indeed be viewed as a form of duality (in the sense of optimization): the packing number is defined in terms of a supremum, but the covering number is defined in terms of an infimum.

Proof. Let $D$ be a $2 \varepsilon$-packing and let $N$ be an $\varepsilon$-net. For every $t \in D$, choose $\pi(t) \in N$ such that $d(t, \pi(t)) \leq \varepsilon$. Then for $t \neq t^{\prime}$, we have
$$
2 \varepsilon<d\left(t, t^{\prime}\right) \leq d(t, \pi(t))+d\left(\pi(t), \pi\left(t^{\prime}\right)\right)+d\left(\pi\left(t^{\prime}\right), t^{\prime}\right) \leq 2 \varepsilon+d\left(\pi(t), \pi\left(t^{\prime}\right)\right),
$$
which implies $\pi(t) \neq \pi\left(t^{\prime}\right)$. Thus $\pi: D \rightarrow N$ is one-to-one, and therefore $|D| \leq|N|$. This yields the first inequality $D(T, d, 2 \varepsilon) \leq N(T, d, \varepsilon)$.

To obtain the second inequality, let $D$ be a maximal $\varepsilon$-packing of $(T, d)$ (that is, $|D|=D(T, d, \varepsilon)$ ). We claim that $D$ is necessarily an $\varepsilon$-net. Indeed, suppose this is not the case; then there is a point $t \in T$ such that $d\left(t, t^{\prime}\right)>\varepsilon$ for every $t^{\prime} \in D$. But then $D \cup\{t\}$ must be a $\varepsilon$-packing also, which contradicts the maximality of $D$. Thus we have $D(T, d, \varepsilon)=|D| \geq N(T, d, \varepsilon)$. \(\square\)

We are now in a position to bound the covering number of the Euclidean ball $B_{2}^{n}$ with respect to the Euclidean distance. The proof of this elementary result uses a clever technique known as a volume argument.

Lemma 5.13. We have $N\left(B_{2}^{n},\|\cdot\|, \varepsilon\right)=1$ for $\varepsilon \geq 1$ and
$$
\left(\frac{1}{\varepsilon}\right)^{n} \leq N\left(B_{2}^{n},\|\cdot\|, \varepsilon\right) \leq\left(\frac{3}{\varepsilon}\right)^{n} \quad \text { for } 0<\varepsilon<1 .
$$

Proof. That $N\left(B_{2}^{n},\|\cdot\|, \varepsilon\right)=1$ for $\varepsilon \geq 1$ is obvious: by definition, we have $\|t\|=\|t-0\| \leq 1$ for every $t \in B_{2}^{n}$, so the singleton $\{0\}$ is an $\varepsilon$-net.

The main part of the proof is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-130.jpg?height=432&width=431&top_left_y=208&top_left_x=243)
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-130.jpg?height=439&width=410&top_left_y=205&top_left_x=845)
The colored ball is $B_{2}^{n}$. To obtain an upper bound on the covering number, we choose a $2 \varepsilon$-packing $D$ of $B_{2}^{n}$ (black dots in left figure). Then balls of radius $\varepsilon$ around $t \in D$ be disjoint, and all these balls are contained in a large ball of size $1+\varepsilon$. As the sum of the volumes of the small balls (of which there are $|D|)$ is bounded above by the volume of the large ball, we obtain an upper bound on the size of $D$ (and thus on the covering number by Lemma 5.12). To obtain a lower bound on the covering number, we choose an $\varepsilon$-net $N$ of $B_{2}^{n}$ (black dots in right figure). As the balls of radius $\varepsilon$ around $t \in N$ cover $B_{2}^{n}$, the sum of the volumes of these balls (of which there are $|N|$ ) is bounded below by the volume of $B_{2}^{n}$. This yields a lower bound on the size of $N$.

We now proceed to make this argument precise. Let us begin with the upper bound. Let $D$ be a $2 \varepsilon$-packing of $B_{2}^{n}$. As $d\left(t, t^{\prime}\right)>2 \varepsilon$ for all $t \neq t^{\prime}$ in $D$, the balls $\{B(t, \varepsilon): t \in D\}$ must be disjoint. On the other hand, every ball $B(t, \varepsilon)$ for $t \in B_{2}^{n}$ must be contained in the larger ball $B(0,1+\varepsilon)$. Thus
$$
\sum_{t \in D} \lambda(B(t, \varepsilon))=\lambda\left(\bigcup_{t \in D} B(t, \varepsilon)\right) \leq \lambda(B(0,1+\varepsilon)),
$$
where $\lambda$ denotes the Lebesgue measure on $\mathbb{R}^{n}$. By homogeneity of the Lebesgue measure, $\lambda(B(t, \alpha))=\lambda(B(0, \alpha))=\lambda(\alpha B(0,1))=\alpha^{n} \lambda(B(0,1))$. Thus
$$
|D| \leq \frac{\lambda(B(0,1+\varepsilon))}{\lambda(B(0, \varepsilon))}=\left(\frac{1+\varepsilon}{\varepsilon}\right)^{n} .
$$
As this holds for every $2 \varepsilon$-packing $D$, we have evidently proved the upper bound $N(T, d, 2 \varepsilon) \leq D(T, d, 2 \varepsilon) \leq(1+1 / \varepsilon)^{n} \leq(3 / 2 \varepsilon)^{n}$ for $2 \varepsilon<1$.

To obtain the lower bound, let $N$ be an $\varepsilon$-net for $B_{2}^{n}$. Then
$$
\lambda\left(B_{2}^{n}\right) \leq \lambda\left(\bigcup_{t \in N} B(t, \varepsilon)\right) \leq \sum_{t \in N} \lambda(B(t, \varepsilon)),
$$
so we obtain
$$
|N| \geq \frac{\lambda\left(B_{2}^{n}\right)}{\lambda(B(0, \varepsilon))}=\left(\frac{1}{\varepsilon}\right)^{n} .
$$
As this holds for every $\varepsilon$-net $N$, we have proved $N(T, d, \varepsilon) \geq(1 / \varepsilon)^{n}$. \(\square\)

Remark 5.14. Lemma 5.13 quantifies explicitly the dependence of the covering number on dimension: the number of balls of radius $\varepsilon$ needed to cover a ball in $\mathbb{R}^{n}$ is polynomial in $1 / \varepsilon$ of order $n$. This is not surprising: think of how many cubes of side length $\varepsilon$ can fit into the unit cube in $\mathbb{R}^{n}$. While balls do not pack as nicely as cubes, the ultimate conclusion is the same (in fact, the conclusion of Lemma 5.13 carries over to any norm on $\mathbb{R}^{n}$, see Problem 5.5). In this manner, the dependence on dimension will enter explicitly into our estimates of the suprema of random processes.

Beyond the concrete result on covering numbers in $\mathbb{R}^{n}$, Lemma 5.13 provides a good way to think about the notion of dimension in the first place. The classical idea that $\mathbb{R}^{n}$ is $n$-dimensional stems from its linear structure: there is a basis of size $n$ such that any vector in $\mathbb{R}^{n}$ can be written as a linear combination of these basis elements. This linear-algebraic notion of dimension is not very useful in general spaces where one does not need to have any linear structure. Lemma 5.13 motivates a different notion of dimension that makes sense in any metric space: we say that a metric space $(T, d)$ has metric dimension $n$ if $N(T, d, \varepsilon) \sim \varepsilon^{-n}$. Lemma 5.13 shows that for (bounded subsets of) $\mathbb{R}^{n}$, the linear-algebraic and metric notions of dimension coincide; however, the definition of metric dimension is independent of the linear structure of the space. The notion of metric dimension certainly conforms to the intuitive notion that a high-dimensional space has more "room" than a low-dimensional space (the number of balls of fixed radius needed to cover the space increases exponentially in the dimension). Of course, not every metric space has finite metric dimension: we will shortly encounter an infinite-dimensional space ( $T, d$ ) for which the covering numbers grow exponentially in $1 / \varepsilon$.

Having developed some basic estimates, we can now complete the example of random matrices. Here we are not interested in the covering number of $B_{2}^{n}$ itself, but rather in the covering number of $T=B_{2}^{n} \times B_{2}^{m}$ with respect to the metric $d$. The latter is however easily estimated using Lemma 5.13. Let $N$ be an $\varepsilon$-net for $B_{2}^{n}$ and let $M$ be an $\varepsilon$-net for $B_{2}^{m}$. Then $N \times M$ is a $2 \varepsilon$-net for $T$ of cardinality $|N||M|$ : indeed, setting $\pi((t, s))=(\pi(t), \pi(s))$, we have
$$
d((t, s), \pi((t, s)))=\|t-\pi(t)\|+\|s-\pi(s)\| \leq 2 \varepsilon .
$$
This evidently implies that
$$
N(T, d, 2 \varepsilon) \leq N\left(B_{2}^{n},\|\cdot\|, \varepsilon\right) N\left(B_{2}^{m},\|\cdot\|, \varepsilon\right) \leq\left(\frac{3}{\varepsilon}\right)^{n+m}
$$
for $\varepsilon \leq 1$. We therefore obtain
$$
\mathbf{E}[\|M\|] \leq \inf _{\varepsilon>0} \frac{\sigma \sqrt{2}}{1-\varepsilon} \sqrt{\log N(T, d, \varepsilon)} \lesssim \sigma \sqrt{n+m} .
$$
It turns out that this crude bound already captures the correct order of magnitude of the matrix norm! In particular, for square matrices, we obtain $\mathbf{E}[\|M\|] \lesssim \sqrt{n}$ as was already alluded to in Example 2.5.

We now turn to our second example. Unlike in the previous example, where we got a sharp result with little work, we will not be so lucky here: we will derive a nontrivial bound from Lemma 5.7, but the methods we developed so far will prove to be too crude to capture the correct order of magnitude.

Example 5.15 (Wasserstein law of large numbers). Let $X_{1}, X_{2}, \ldots$ be i.i.d. random variables with values in the interval [0, 1]. We denote their distribution as $X_{i} \sim \mu$. Define the empirical measure of $X_{1}, \ldots, X_{n}$ as
$$
\mu_{n}:=\frac{1}{n} \sum_{k=1}^{n} \delta_{X_{k}} .
$$
Then it is easy to estimate
$$
\mathbf{E}\left|\mu_{n} f-\mu f\right| \leq \mathbf{E}\left[\left|\mu_{n} f-\mu f\right|^{2}\right]^{1 / 2} \leq \frac{\|f\|_{\infty}}{\sqrt{n}} .
$$
In particular, we have $\mu_{n} f \rightarrow \mu f$ in $L^{1}$ for every bounded function $f:$ this is none other than the weak law of large numbers with the optimal $n^{-1 / 2}$ rate.

At what rate does the law of large numbers $\mu_{n} \rightarrow \mu$ hold when we consider other notions of distance between probability measures? In this spirit, we will presently attempt to estimate the expected Wasserstein distance $\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right]$ between the empirical measure and the underlying distribution. Recall that
$$
W_{1}\left(\mu_{n}, \mu\right)=\sup _{f \in \operatorname{Lip}([0,1])}\left\{\mu_{n} f-\mu f\right\}=\sup _{f \in \mathcal{F}} X_{f},
$$
where we have defined
$$
X_{f}:=\mu_{n} f-\mu f, \quad \mathcal{F}:=\{f \in \operatorname{Lip}([0,1]): 0 \leq f \leq 1\} .
$$
Thus this question reduces to controlling the supremum of a random process. (Note that $|f(x)-f(y)| \leq|x-y| \leq 1$ for $f \in \operatorname{Lip}([0,1])$ and $x, y \in[0,1]$; as $X_{f}$ is invariant under adding a constant to $f$, there is no loss of generality in restricting the supremum to functions $0 \leq f \leq 1$ in the definition of $W_{1}$.)

We begin by noting the trivial estimate
$$
\left|X_{f}-X_{g}\right|=\left|\mu_{n}(f-g)-\mu(f-g)\right| \leq 2\|f-g\|_{\infty} .
$$
Thus the process $\left\{X_{f}\right\}_{f \in \mathcal{F}}$ is Lipschitz with respect to the uniform distance on $\mathcal{F}$. On the other hand, note that by definition
$$
X_{f}=\sum_{k=1}^{n} \frac{f\left(X_{k}\right)-\mu f}{n},
$$
which is a sum of i.i.d. random variables with values in the interval $\left[-\frac{1}{n}, \frac{1}{n}\right]$. Thus $X_{f}$ is $\frac{1}{n}$-subgaussian for every $f \in \mathcal{F}$ by the Azuma-Hoeffding inequality (Lemma 3.6). We can therefore estimate using Lemma 5.7
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \leq \inf _{\varepsilon>0}\left\{2 \varepsilon+\sqrt{\frac{2}{n} \log N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)}\right\} .
$$
To proceed, we must bound the covering number $N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)$.
Lemma 5.16. There is a constant $c<\infty$ such that
$$
N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) \leq e^{c / \varepsilon} \text { for } \varepsilon<\frac{1}{2}, \quad N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)=1 \text { for } \varepsilon \geq \frac{1}{2} .
$$
Remark 5.17. Note that, unlike in the case of a Euclidean ball where the covering number is polynomial in $1 / \varepsilon$, the covering number of the family $\mathcal{F}$ of Lipschitz functions is exponential in $1 / \varepsilon$. This indicates that the metric space $\left(\mathcal{F},\|\cdot\|_{\infty}\right)$ is in fact infinite-dimensional, which is not too surprising.

Proof. Fix $\varepsilon>0$. For every function $f \in \mathcal{F}$, we will construct a new function $\pi(f)$ in the manner illustrated in the following picture:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-133.jpg?height=474&width=620&top_left_y=870&top_left_x=437)
To be precise, we approximate $f:[0,1] \rightarrow[0,1]$ by $\pi(f):[0,1] \rightarrow[0,1]$ defined as follows. Partition the horizontal axis into consecutive nonoverlapping intervals $I_{1}, \ldots, I_{\lceil 2 / \varepsilon\rceil}$ of size $\varepsilon / 2$ and the vertical axis into consecutive nonoverlapping intervals $J_{1}, \ldots, J_{\lceil 1 / \varepsilon\rceil}$ of size $\varepsilon$. We then define
$$
\pi(f)(x)=\frac{\max J_{\ell}+\min J_{\ell}}{2} \quad \text { whenever } \quad x \in I_{k}, f\left(\min I_{k}\right) \in J_{\ell} .
$$
That is, in each interval on the horizontal axis, we approximate $f$ by its value at the left endpoint of the interval rounded to the center of the interval on the vertical axis to which it belongs. By construction, the set $N=\{\pi(f): f \in \mathcal{F}\}$ is an $\varepsilon$-net: indeed, note that whenever $x \in I_{k}$ and $f\left(\min I_{k}\right) \in J_{\ell}$, we have
$$
\begin{aligned}
|f(x)-\pi(f)(x)| & \leq\left|f(x)-f\left(\min I_{k}\right)\right|+\left|f\left(\min I_{k}\right)-\frac{\max J_{\ell}+\min J_{\ell}}{2}\right| \\
& \leq\left|x-\min I_{k}\right|+\frac{\max J_{\ell}-\min J_{\ell}}{2} \leq \varepsilon,
\end{aligned}
$$
where we have used the Lipschitz property of $f$ and the definition of $I_{k}, J_{\ell}$. (Note that $N \nsubseteq \mathcal{F}$ : but this is not a problem, cf. Remark 5.6.)

As we now have an $\varepsilon$-net $N$, it remains to estimate $|N|$. The most naive bound would be $|N| \leq\lceil 1 / \varepsilon\rceil^{\lceil 2 / \varepsilon\rceil}<\infty$, but we can do somewhat better by taking into account the Lipschitz property of the functions in $\mathcal{F}$. Note that
$$
\left|\pi(f)\left(\min I_{k}\right)-\pi(f)\left(\min I_{k+1}\right)\right| \leq\left|f\left(\min I_{k}\right)-f\left(\min I_{k+1}\right)\right|+\varepsilon \leq \frac{3}{2} \varepsilon ;
$$
As the possible values of $\pi(f)$ can only differ by multiples of $\varepsilon$, this implies that $\pi(f)\left(\min I_{k+1}\right)-\pi(f)\left(\min I_{k}\right) \in\{-\varepsilon, 0, \varepsilon\}$. Thus $\pi(f)(0)$ can take any of $\lceil 1 / \varepsilon\rceil$ different values, but each subsequent interval can only differ from the previous one in three different ways. This implies the bound
$$
N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) \leq|N| \leq\lceil 1 / \varepsilon\rceil 3^{\lceil 2 / \varepsilon\rceil-1} \leq e^{c / \varepsilon}
$$
for some constant $c$ and every $\varepsilon>0$. On the other hand, as $\left\|f-\frac{1}{2}\right\|_{\infty} \leq \frac{1}{2}$ for every $f \in \mathcal{F}$, we clearly have $N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)=1$ for $\varepsilon \geq \frac{1}{2}$. \(\square\)

Having estimated the covering numbers of $\mathcal{F}$, we can now readily complete our bound on the convergence rate in the Wasserstein law of large numbers:
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \leq \inf _{\varepsilon>0}\left\{2 \varepsilon+\sqrt{\frac{2 c}{\varepsilon n}}\right\} \lesssim n^{-1 / 3} .
$$
Recall that the rate of convergence in the law of large numbers for a single function is $\mathbf{E}\left|\mu_{n} f-\mu f\right| \lesssim n^{-1 / 2}$, but we have obtained a slower rate $n^{-1 / 3}$ when we consider the convergence uniformly over Lipschitz functions. Is this rate sharp? It turns out that this is not the case: in the present example, we will show in the next section that the optimal rate is actually still $\sim n^{-1 / 2}$.

Remark 5.18. There is no reason to expect, in general, the the rate of convergence uniformly over a class of functions will be the same as that for a single function. The fact that the rate still turns out to be $n^{-1 / 2}$ in the present setting is an artefact of the fact that we are working in one dimension: for random variables $X_{k} \in[0,1]^{p}$ for $p \geq 2$, the optimal rates turn out to be strictly slower than $n^{-1 / 2}$. Nonetheless, even in this case, the method we have used in this section does not capture the correct rate of convergence.

The method that we have used in this section to control the suprema or random processes is too crude to obtain sharp results in most examples of interest. While we obtained a sharp result in the random matrix example, this was not the case for the Wasserstein law of large numbers. Unfortunately, the situation encountered in the second example is the norm. It is illuminating to understand in what part of the proof we incurred the loss of precision: this will directly motivate the more powerful approach for bounding the suprema of random processes that will be developed in the next section.

The approach of Lemma 5.7 relies on two steps: the approximation of the supremum by a finite maximum, and the estimation of the finite maximum
using a suitable maximal inequlity. The key problem with this approach is that we have approximated the supremum by a maximum in an extremely inefficient manner by using an almost sure Lipschitz property of the process. Let us illustrate this in the second example. Here the Lipschitz property reads
$$
\left|X_{f}-X_{g}\right| \leq 2\|f-g\|_{\infty} \quad \text { a.s. }
$$
One cannot substantially improve on this bound if the result is required to hold almost surely. On the other hand, we can easily compute
$$
\mathbf{E}\left|X_{f}-X_{g}\right| \leq n^{-1 / 2}\|f-g\|_{\infty} .
$$
While the almost sure Lipschitz constant of the process $X_{f}$ is 2, we see that $X_{f}$ is Lipschitz on average with Lipschitz constant $n^{-1 / 2} \ll 2$ : that is, the typical behavior of the increments $\left|X_{f}-X_{g}\right|$ is much better than their worstcase behavior! One can therefore readily understand why using the almost sure Lipschitz property incurs a significant loss in our estimates. If we were to naively substitute the "typical" Lipschitz constant $n^{-1 / 2}$ rather than the "worst-case" constant 2 in the above computation, we would indeed obtain the correct $n^{-1 / 2}$ rather than $n^{-1 / 3}$ rate. However, the almost sure Lipschitz property was crucial in order to control the approximation error in Lemma 5.7, so that such a substitution is certainly unjustified at this point.

Remark 5.19. We can now also understand why the crude approach of Lemma 5.7 proves to be useful in the random matrix example: in this setting, it so happens that the almost sure Lipschitz constant is of the same order as the supremum that we are trying to compute. Therefore, even though our approximation is inefficient, this does not affect the final bound except in the numerical constant. However, this situation is essentially a coincidence. In the Wasserstein law of large numbers example, the almost sure Lipschitz constant is much larger than the supremum of interest, so that the inefficiency in our approximation swamps the final bound that we obtain.

The basic challenge we therefore face at this point in improving the approach of Lemma 5.7 is to devise a method of approximation that only uses an "in probability" version of the Lipschitz property that can capture the typical size of the increments, rather than an a.s. Lipschitz property that captures the worst case. In the next section, we will see that this goal can be accomplished by using a powerful technique known as chaining.

\section*{Problems}
5.4 (Tightness of Johnson-Lindenstrauss). The Johnson-Lindenstrauss lemma proved in Problem 5.3 shows that any $n$ points in a Hilbert space $H$ can be mapped into $\mathbb{R}^{k}$ with $k \gtrsim \log n$ while distorting the distances between them by at most a constant factor. Show that $k \gtrsim \log n$ is in fact necessary.
Hint: show that the image of $n$ orthonormal vectors $x_{1}, \ldots, x_{n}$ in $H$ under a map $T: H \rightarrow \mathbb{R}^{k}$ that nearly preserves distances is a packing of a ball in $\mathbb{R}^{k}$.
5.5 (Covering norm-balls in $\mathbb{R}^{n}$ ). The goal of this problem is to investigate Lemma 5.13 for norms other than the Euclidean norm.
\begin{itemize}
\item[a.] Show that the conclusion of Lemma 5.13 holds in any finite-dimensional Banach space: that is, if $|\cdot|$ is any norm on $\mathbb{R}^{n}$, then we have
$$
\left(\frac{1}{\varepsilon}\right)^{n} \leq N(B,|\cdot|, \varepsilon) \leq\left(\frac{3}{\varepsilon}\right)^{n} \quad \text { for } 0<\varepsilon<1,
$$
where $B$ denotes the unit norm-ball $\left\{x \in \mathbb{R}^{n}:|x| \leq 1\right\}$.
\item[b.] Show that in the special case $n=1$, we can compute exactly
$$
N(B,|\cdot|, \varepsilon)=\left\lceil\frac{1}{\varepsilon}\right\rceil .
$$
\end{itemize}
5.6 (Proper covering numbers). In our definition of an $\varepsilon$-net $N$ for $(T, d)$, we did not assume that $N \subseteq T$ (cf. Remark 5.6). It can happen quite naturally that the points that we use to approximate the set $T$ are not themselves in $T$, for example, see the proof of Lemma 5.16. On the other hand, in some applications, it may be convenient to require that $N \subseteq T$. When this is the case, the $\varepsilon$-net is said to be proper, and the proper covering number $N_{\mathrm{pr}}(T, d, \varepsilon)$ denotes the cardinality of the smallest proper $\varepsilon$-net. Show that
$$
N(T, d, \varepsilon) \leq N_{\mathrm{pr}}(T, d, \varepsilon) \leq N(T, d, \varepsilon / 2),
$$
which implies that the assumption of properness is harmless in most cases.
5.7 (Parametric classes). Consider a function $f: \Theta \times X \rightarrow \mathbb{R}$ such that
$$
\left|f_{\theta}(x)-f_{\theta^{\prime}}(x)\right| \leq C d\left(\theta, \theta^{\prime}\right) \quad \text { for all } x \in X
$$
for some metric $d$ on $\Theta$. We think of $x \mapsto f_{\theta}(x)$ as a function on $X$ that is parametrized by a parameter $\theta \in \Theta$. Thus it makes sense to define
$$
\mathcal{F}=\left\{f_{\theta}: \theta \in \Theta\right\} .
$$
Show that
$$
N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) \leq N(\Theta, d, \varepsilon / C) .
$$
Thus the covering numbers of parametrized classes of functions that are Lipschitz in the parameter can be controlled by the covering numbers of the parameter space. This is often useful, for example, in parametric statistics.
5.8 (Wasserstein LLN in higher dimension). The goal of this problem is to extend Example 5.15 to the multidimensional situation where $X_{1}, X_{2}, \ldots$ are i.i.d. random variables with values in the cube $[0,1]^{d}$.
\begin{itemize}
\item[a.] Let $\mathcal{F}_{0}:=\left\{f \in \operatorname{Lip}\left([0,1]^{d}\right): f(0)=0\right\}$. Show that
$$
N\left(\mathcal{F}_{0},\|\cdot\|_{\infty}, \varepsilon\right) \leq e^{c / \varepsilon^{d}},
$$
where the constant $c$ depends on dimension $d$ only.
\item[b.] What upper bound on the rate in the Wasserstein law of large numbers in dimension $d$ does this imply using the crude method of Lemma 5.7?
\end{itemize}

\subsection*{5.3 The chaining method}

In the previous section, we developed a simple method to bound the supremum of a random process that satisfies the Lipschitz property $X_{t}-X_{s} \lesssim d(t, s)$ in an almost sure sense. However, we have seen that this requirement is very restrictive: in many cases, the typical size of the increments $X_{t}-X_{s}$ is much smaller than in the worst case. We therefore aim to develop a method to bound the suprema of random processes that only requires the Lipschitz property $X_{t}-X_{s} \lesssim d(t, s)$ to hold in probability in a suitable sense.

To understand how one might approach this problem, let us recall the basic idea behind the proof of Lemma 5.7. If $N$ is an $\varepsilon$-net, we can estimate
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \mathbf{E}\left[\sup _{t \in T} X_{\pi(t)}\right]+\mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{\pi(t)}\right\}\right] .
$$
The first term is a finite maximum that can be controlled by the maximal inequality of Lemma 5.1. The second term is a small remainder: each variable inside the supremum has magnitude of order $\varepsilon$ by the Lipschitz property of the process. If the Lipschitz property holds in an almost sure sense, the supremum drops out and we can immediately control the remainder term.

However, if the Lipschitz property only holds in probability, we cannot directly control the remainder term. Indeed, in this case each variable inside the supremum has "typical" size $\varepsilon$; however, we have to control the supremum of many such variables, whose magnitude can be much larger than $\varepsilon$ (e.g., the maximum of $n$ independent $N\left(0, \sigma^{2}\right)$ variables is of order $\sigma \sqrt{\log n} \gg \sigma$, even though each variable is only of order $\sigma$ ). Therefore, in this case, the problem of controlling the remainder term is essentially of the same type as that of controlling the original supremum of interest. Nonetheless, we expect that the remainder term is smaller than the original supremum, as the size of each variable in the remainder term is now smaller. To shrink the remainder term further, we can approximate it once again by a finite maximum at a smaller scale. For example, if $N^{\prime}$ is an $\varepsilon / 2$-net, then we can estimate
$$
\mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{\pi(t)}\right\}\right] \leq \mathbf{E}\left[\sup _{t \in T}\left\{X_{\pi^{\prime}(t)}-X_{\pi(t)}\right\}\right]+\mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{\pi^{\prime}(t)}\right\}\right] .
$$
The first term on the right is a finite maximum that can be controlled by Lemma 5.1. The remainder term is still an infinite supremum, but now each variable inside the supremum is only of order $\varepsilon / 2$ : that is, we have cut the remainder term roughly by half. The key idea of this section is that we can repeat this procedure over and over again, each time cutting the size of the remainder term roughly by half. Let us investigate this idea a bit more systematically. For each $k \geq 0$, let $N_{k}$ be a $2^{-k}$-net and choose $\pi_{k}(t) \in N_{k}$ such that $d\left(t, \pi_{k}(t)\right) \leq 2^{-k}$. Repeating the approximation $n$ times, we obtain
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \mathbf{E}\left[\sup _{t \in T} X_{\pi_{0}(t)}\right] & +\sum_{k=1}^{n} \mathbf{E}[\sup _{t \in T}\{\overbrace{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}}^{\sim 2^{-k}}] \\
& +\mathbf{E}[\sup _{t \in T}\{\overbrace{X_{t}-X_{\pi_{n}(t)}}^{\sim 2^{-n}}] .
\end{aligned}
$$
The remainder term is now a supremum of variables of order $2^{-n}$. Under mild conditions, the remainder term will disappear if we let $n \rightarrow \infty$ without having to invoke any almost sure Lipschitz property of the process. Thus we surmount the inefficiency of Lemma 5.7 by approximating the supremum not at a single scale, but at infinitely many scales. The remaining bound is now an infinite sum: the $k$ th term in the sum is a finite maximum of random variables at the scale $2^{-k}$. To control these finite maxima, we also do not require an almost sure Lipschitz property: in view of Lemma 5.1, it suffices to assume that the Lipschitz property holds "in probability" in the following sense.

Definition 5.20 (Subgaussian process). A random process $\left\{X_{t}\right\}_{t \in T}$ on the metric space ( $T, d$ ) is called subgaussian if $\mathbf{E}\left[X_{t}\right]=0$ and
$$
\mathbf{E}\left[e^{\lambda\left\{X_{t}-X_{s}\right\}}\right] \leq e^{\lambda^{2} d(t, s)^{2} / 2} \quad \text { for all } t, s \in T, \lambda \geq 0 .
$$
Remark 5.21. The subgaussian property should indeed be interpreted as an "in probability" form of the Lipschitz property: by Problem 3.1, the subgaussian assumption is equivalent up to constants to an assumption of the form
$$
\mathbf{P}\left[\left|X_{t}-X_{s}\right| \geq x d(t, s)\right] \leq C e^{-x^{2} / C} .
$$
Note also that the assumption $\mathbf{E}\left[e^{\lambda\left\{X_{t}-X_{s}\right\}}\right] \leq e^{\lambda^{2} d(t, s)^{2} / 2}$ already implies $\mathbf{E}\left[X_{t}-X_{s}\right]=0$ (as $\lim _{\lambda \downarrow 0}\left\{e^{c \lambda^{2} / 2}-1\right\} / \lambda=0$ ), so the assumption $\mathbf{E}\left[X_{t}\right]=0$ merely imposes a convenient normalization. In section 5.4, we will see how to control the suprema of random processes with nontrivial mean $t \mapsto \mathbf{E}\left[X_{t}\right]$.

The technique that we have outlined above is known as chaining: the idea is to approximate $X_{t}$ by a "chain" $X_{\pi_{k}(t)}$ of increasingly accurate approximations (the "links" in the chain are the increments $X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}$ ). The main remaining difficulty in implementing the method is to show that the remainder term does indeed vanish as $n \rightarrow \infty$. To get around this, we will impose a very mild technical assumption that holds in almost all cases of interest.

Definition 5.22 (Separable process). A random process $\left\{X_{t}\right\}_{t \in T}$ is called separable if there is a countable set $T_{0} \subseteq T$ such that
$$
X_{t} \in \lim _{\substack{s \rightarrow t \\ s \in T_{0}}} X_{s} \quad \text { for all } t \in T \quad \text { a.s. }
$$
[Here $x \in \lim _{s \rightarrow t} x_{s}$ means that there is a sequence $s_{n} \rightarrow t$ such that $x_{s_{n}} \rightarrow x$.]

Remark 5.23. The assumption of separability is technical, and is almost always trivially satisfied. For example, if $t \mapsto X_{t}$ is continuous a.s., we can take $T_{0}$ to be any countable dense subset of $T$. At the same time, the separability assumption is in some sense intrinsic to the chaining argument. After all, the main idea of the chaining argument is to approximate $X_{t}=\lim _{k \rightarrow \infty} X_{\pi_{k}(t)}$ for every $t \in T$. If this is in fact valid, however, then the definition of a separable process will hold for the countable set $T_{0}=\left\{\pi_{k}(t): k \geq 0, t \in T\right\}$.

For completeness, let us note a somewhat esoteric point that we swept under the rug. If $T$ is uncountable, $\sup _{t \in T} X_{t}$ is the supremum of an uncountable family of random variables. In general, the supremum of uncountably many measurable functions is not even necessarily measurable. Measurability issues do arise, on occasion, in the control of suprema, but we will shamelessly ignore such problems in these notes. Under the separability assumption, however, $\sup _{t \in T} X_{t}=\sup _{t \in T_{0}} X_{t}$ a.s., and thus no measurability problems arise (as a countable supremum of measurable functions is always measurable).

We now have all the ingredients to implement the chaining argument.
Theorem 5.24 (Dudley). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on the metric space $(T, d)$. Then we have the following estimate:
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq 6 \sum_{k \in \mathbb{Z}} 2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)} .
$$
Proof. We first prove the result in the finite case $|T|<\infty$, which allows us to easily eliminate the remainder term in the chaining argument. We subsequently use the separability assumption to lift this restriction.

Let $|T|<\infty$. Let $k_{0}$ be the largest integer such that $2^{-k_{0}} \geq \operatorname{diam}(T)$. Then any singleton $N_{k_{0}}=\left\{t_{0}\right\}$ is trivially a $2^{-k_{0}}$-net. We therefore start chaining at the scale $2^{-k_{0}}$. For $k>k_{0}$, let $N_{k}$ be a $2^{-k}$-net such that $\left|N_{k}\right|=N\left(T, d, 2^{-k}\right)$. Running the chaining argument up to the scale $2^{-n}$ yields
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \mathbf{E}\left[X_{t_{0}}\right] & +\sum_{k=k_{0}+1}^{n} \mathbf{E}\left[\sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\}\right] \\
& +\mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{\pi_{n}(t)}\right\}\right] .
\end{aligned}
$$
Let us consider each of the terms. As $\mathbf{E}\left[X_{t_{0}}\right]=0$ by assumption, the first term disappears. Moreover, as $|T|<\infty$, we can choose $n$ sufficiently large so that $N_{n}=T$. Then the last term disappears. To control the terms inside the sum, note that the maximum in the $k$ th term contains at most $\left|N_{k}\right|\left|N_{k-1}\right| \leq\left|N_{k}\right|^{2}$ terms (as $\left|N_{k-1}\right| \leq\left|N_{k}\right|$ ). Moreover, we can readily estimate
$$
d\left(\pi_{k}(t), \pi_{k-1}(t)\right) \leq d\left(t, \pi_{k}(t)\right)+d\left(t, \pi_{k-1}(t)\right) \leq 3 \times 2^{-k} .
$$
As $X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}$ is $d\left(\pi_{k}(t), \pi_{k-1}(t)\right)^{2}$-subgaussian, Lemma 5.1 yields
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq 6 \sum_{k>k_{0}} 2^{-k} \sqrt{\log \left|N_{k}\right|} .
$$
But $\left|N_{k}\right|=N\left(T, d, 2^{-k}\right)$ by construction, so the proof is complete.
In the proof we have used the assumption $|T|<\infty$ to control the remainder term in the chaining argument. We now use separability to show that one can approximate the general case by the finite case. Indeed, by separability, there is a countable subset $T^{\prime} \subseteq T$ such that $\sup _{t \in T} X_{t}=\sup _{t \in T^{\prime}} X_{t}$ a.s. Denote by $T_{k}$ the first $k$ elements of $T^{\prime}$ (in arbitrary order). Then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right]=\mathbf{E}\left[\sup _{t \in T^{\prime}} X_{t}\right]=\sup _{k \geq 1} \mathbf{E}\left[\sup _{t \in T_{k}} X_{t}\right]
$$
by monotone convergence. Applying the chaining inequality to each finite maximum and using $N\left(T_{k}, d, \varepsilon\right) \leq N(T, d, \varepsilon)$ yields the general result. \(\square\)

Very often the result of Theorem 5.24 is written in a slightly different form by noting that the sum can be viewed as a Riemann sum approximation to a certain integral. There is no particular mathmatical significance to this reformulation: it is made for purely aesthetic reasons.

Corollary 5.25 (Entropy integral). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaus-sian process on the metric space $(T, d)$. Then we have the following estimate:
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq 12 \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon .
$$
Proof. We can readily estimate
$$
\begin{aligned}
\sum_{k \in \mathbb{Z}} 2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)} & =2 \sum_{k \in \mathbb{Z}} \int_{2^{-k-1}}^{2^{-k}} \sqrt{\log N\left(T, d, 2^{-k}\right)} d \varepsilon \\
& \leq 2 \sum_{k \in \mathbb{Z}} \int_{2^{-k-1}}^{2^{-k}} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \\
& =2 \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
\end{aligned}
$$
where we used that $N(T, d, \varepsilon)$ is decreasing in $\varepsilon$. \(\square\)

Remark 5.26. It is important to note that we always have $N(T, d, \varepsilon)=1$ when $\varepsilon \geq \operatorname{diam}(T)$, as in this case any singleton $N=\left\{t_{0}\right\}$ is trivially an $\varepsilon$-net. Thus it suffices to take integral in Corollary 5.25 only up to $\varepsilon=\operatorname{diam}(T)$.

Remark 5.27. The logarithm of the covering number $\log N(T, d, \varepsilon)$ is often called metric entropy in analogy with information theory: it measures the number of bits needed to specify an element of $T$ up to precision $\varepsilon$. It is customary to refer to the integral in Corollary 5.25 as the entropy integral.

To illustrate Corollary 5.25, let us revisit Example 5.15.
Example 5.28 (Wasserstein law of large numbers revisited). We adopt the same setting and notation as in Example 5.15. Recall that we want to estimate the expected Wasserstein distance between the empirical and true measures
$$
W_{1}\left(\mu_{n}, \mu\right)=\sup _{f \in \mathcal{F}} X_{f},
$$
where $X_{1}, X_{2}, \ldots$ are i.i.d. variables in [0,1] with distribution $\mu$ and
$$
X_{f}=\sum_{k=1}^{n} \frac{f\left(X_{k}\right)-\mu f}{n}, \quad \mathcal{F}=\{f \in \operatorname{Lip}([0,1]): 0 \leq f \leq 1\} .
$$
By the Azuma-Hoeffding inequality (Corollary 3.9), we have
$$
\mathbf{E}\left[e^{\lambda\left\{X_{f}-X_{g}\right\}}\right] \leq e^{\lambda^{2}\|f-g\|_{\infty}^{2} / 2 n} .
$$
The process $\left\{X_{f}\right\}_{f \in \mathcal{F}}$ is therefore subgaussian with respect to the metric $d(f, g)=n^{-1 / 2}\|f-g\|_{\infty}$. We can consequently estimate using Corollary 5.25
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \leq 12 \int_{0}^{\infty} \sqrt{\log N\left(\mathcal{F}, n^{-1 / 2}\|\cdot\|_{\infty}, \varepsilon\right)} d \varepsilon .
$$
But it is easily seen that
$$
N\left(\mathcal{F}, n^{-1 / 2}\|\cdot\|_{\infty}, \varepsilon\right)=N\left(\mathcal{F},\|\cdot\|_{\infty}, n^{1 / 2} \varepsilon\right),
$$
so that changing variables in the integral and using Lemma 5.16 yields
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \leq \frac{12}{\sqrt{n}} \int_{0}^{\infty} \sqrt{\log N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)} d \varepsilon \leq \frac{12}{\sqrt{n}} \int_{0}^{\frac{1}{2}} \sqrt{\frac{c}{\varepsilon}} d \varepsilon .
$$
As $\varepsilon^{-1 / 2}$ is integrable at the origin, we have proved
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \lesssim n^{-1 / 2},
$$
which is a huge improvement over the $n^{-1 / 3}$ rate obtained by the crude method used in Example 5.15. It is evident from the above computations that the crucial improvement is due to the fact that $\left|X_{f}-X_{g}\right| \lesssim n^{-1 / 2}\|f-g\|_{\infty}$ in probability (as is made precise by the subgaussian property), while the best almost sure Lipschitz bound one can hope for is $\left|X_{f}-X_{g}\right| \lesssim\|f-g\|_{\infty}$.

In the present example, it is rather easy to obtain a matching lower bound on the Wasserstein distance. Indeed, note that for any function $f \in \mathcal{F}$ that is not constant $\mu$-a.s., we obtain by the central limit theorem
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \geq \mathbf{E}\left[X_{f} \vee X_{1-f}\right]=\mathbf{E}\left|X_{f}\right| \sim n^{-1 / 2} .
$$
Thus the rate we obtained by chaning is sharp in the present setting.

Now that we understand the chaining principle, we can use it to obtain more sophisticated results. For example, just as we could obtain a tail bound in Lemma 5.2 corresponding to the maximal inequality of Lemma 5.1, we can obtain a tail bound counterpart to Corollary 5.25.

Theorem 5.29 (Chaining tail inequality). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on the metric space $(T, d)$. Then for all $t_{0} \in T$ and $x \geq 0$
$$
\mathbf{P}\left[\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \geq C \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon+x\right] \leq C e^{-x^{2} / C \operatorname{diam}(T)^{2}},
$$
where $C<\infty$ is a universal constant.
Proof. The beginning of the proof is identical to that of Theorem 5.24, and we adopt the notations used there. As in Theorem 5.24, it is easily seen that it suffices to consider $|T|<\infty$, as we will assume in the remainder of the proof.

The idea here is to run the chaining argument without taking the expectation. As $|T|<\infty$, we have $\pi_{n}(t)=t$ for $n$ sufficiently large. Thus
$$
X_{t}-X_{t_{0}}=\sum_{k>k_{0}}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\}
$$
by the telescoping property of the sum. This elementary chaining identity lies at the heart of the chaining argument. We immediately obtain
$$
\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \leq \sum_{k>k_{0}} \sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\} .
$$
Rather than bounding the expectation of this quantity, as we did in Theorem 5.24, we will bound the tail behavior of every term in this sum. To this end, note that the subgaussian property of $\left\{X_{t}\right\}_{t \in T}$ and Lemma 5.2 yield
$$
\mathbf{P}\left[\sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\} \geq 6 \times 2^{-k} \sqrt{\log \left|N_{k}\right|}+3 \times 2^{-k} z\right] \leq e^{-z^{2} / 2} .
$$
Thus with high probability, every link $X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}$ at the scale $k$ is small. We would like to show that all links at every scale are small simultaneously, that is, that the probability of the union over all $k$ of the events in the above bound is small. We can use a crude union bound to control the latter probability, but it is clear that we must then choose $z$ to be increasing in such a way that the probabilities of the individual events are summable: that is,
$$
\begin{aligned}
\mathbf{P}[\Omega] & :=\mathbf{P}\left[\exists k>k_{0} \text { s.t. } \sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\} \geq 62^{-k} \sqrt{\log \left|N_{k}\right|}+32^{-k} z_{k}\right] \\
& \leq \sum_{k>k_{0}} \mathbf{P}\left[\sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\} \geq 62^{-k} \sqrt{\log \left|N_{k}\right|}+32^{-k} z_{k}\right] \\
& \leq \sum_{k>k_{0}} e^{-z_{k}^{2} / 2} .
\end{aligned}
$$

How to choose $z_{k}$ is not so important. An easy choice $z_{k}=x+\sqrt{k-k_{0}}$ yields
$$
\mathbf{P}[\Omega] \leq \sum_{k>k_{0}} e^{-z_{k}^{2} / 2} \leq e^{-x^{2} / 2} \sum_{k>0} e^{-k / 2} \leq C e^{-x^{2} / 2} .
$$
Now note that on the event $\Omega^{c}$, we have
$$
\begin{aligned}
\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} & \leq \sum_{k>k_{0}} \sup _{t \in T}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\} \\
& \leq 6 \sum_{k>k_{0}} 2^{-k} \sqrt{\log \left|N_{k}\right|}+32^{-k_{0}} \sum_{k>0} 2^{-k} \sqrt{k}+32^{-k_{0}} \sum_{k>0} 2^{-k} x \\
& \leq C \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon+C \operatorname{diam}(T) x,
\end{aligned}
$$
where we have used that $2^{-k_{0}} \leq 2 \operatorname{diam}(T)$ and
$$
2^{-k_{0}} \leq C 2^{-k_{0}-1} \sqrt{\log N\left(T, d, 2^{-k_{0}-1}\right)} \leq C \sum_{k>k_{0}} 2^{-k} \sqrt{\log \left|N_{k}\right|}
$$
by the definition of $k_{0}$. Thus
$$
\mathbf{P}\left[\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \geq C \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon+C \operatorname{diam}(T) x\right] \leq \mathbf{P}[\Omega],
$$
and the proof is readily completed. \(\square\)

Remark 5.30. Note that the result of Theorem 5.29 is reminiscent of a concentration inequality. Indeed, if we could establish the concentration inequality
$$
\mathbf{P}\left[\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \geq \mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\}\right]+x\right] \leq C e^{-x^{2} / C \operatorname{diam}(T)^{2}},
$$
then the conclusion of Theorem 5.29 would follow directly by combining this inequality with the chaining bound of Corollary 5.25 for the expected supremum. Despite the similarities, however, Theorem 5.29 should not be confused with a concentration inequality. Its conclusion is both weaker and stronger: weaker, because Theorem 5.29 cannot establish a deviation inequality from the mean, but only from a particular upper bound on the mean; stronger, because the subgaussian assumption of Theorem 5.29 is much weaker than would be required to establish a concentration inequality.

The proof of Theorem 5.29 suggests that at its core, the chaining method boils down to simultaneously controlling, using a union bound, the magnitude of all the links $X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}$ in the chaining identity. We might therefore expect that chaining yields sharp results if the links $\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\}_{t \in T, k>k_{0}}$ are "nearly independent" in some sense. This is not entirely implausible, as two links are either far apart or are at a different scale. It turns out that the
chaining method that we have developed here yields sharp results in many cases, but falls short in others. In the next chapter, we will see that the chaining method can be further improved to adapt to the structure of the set $T$. The resulting method, called the generic chaining, is so efficient that it captures exactly (up to universal constants) the magnitude of the supremum of Gaussian processes! Once this has been understood, we can truly conclude that chaining is the "correct" way to think about the suprema of random processes. Nonetheless, considering that we have ultimately used no idea more sophisticated than the union bound, the remarkably far-reaching power of the chaining method remains somewhat of a miracle to this author.

\section*{Problems}
5.9 (The entropy integral and sum). Show that
$$
\int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq \sum_{k \in \mathbb{Z}} 2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)} \leq 2 \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
Thus nothing is lost in expressing the chaining bound as an integral rather than a sum, as we have done in Corollary 5.25, up to a constant factor.
5.10 (Chaining with arbitrary tails). The chaining method is not restricted to subgaussian processes: it can be developed analogously for processes that are Lipschitz "in probability" in a more general sense.

Let $\left\{X_{t}\right\}_{t \in T}$ be a separable process with $\mathbf{E}\left[X_{t}\right]=0$ and
$$
\log \mathbf{E}\left[e^{\lambda\left\{X_{t}-X_{s}\right\} / d(t, s)}\right] \leq \psi(\lambda) \quad \text { for all } t, s \in T, \lambda \geq 0 \text {, }
$$
where $\psi$ is as in Lemma 5.1. Show that
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \lesssim \int_{0}^{\infty} \psi^{*-1}(2 \log N(T, d, \varepsilon)) d \varepsilon
$$
5.11 (An improved chaining bound and Wasserstein LLN). The key improvement of the chaining bound of Corollary 5.25 over the crude approximation of Lemma 5.7 is that the former uses only an in probability Lipschitz property, while the latter uses a stronger almost sure Lipschitz property. These two ideas are not mutually exclusive, however: when the process $\left\{X_{t}\right\}_{t \in T}$ satisfies both types of Lipschitz property, we can obtain an improved chaining bound that is a sort of hybrid between Corollary 5.25 and Lemma 5.7.
\begin{itemize}
\item[a.] Prove the following theorem.
Theorem 5.31 (Improved chaining). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable process that is both subgaussian (Definition 5.20) and almost surely Lipschitz (Definition 5.4). Then we have the following estimate:
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \inf _{\delta>0}\left\{2 \delta \mathbf{E}[C]+12 \int_{\delta}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon\right\} .
$$
\end{itemize}
\begin{itemize}
\item[] Hint: run the chaining argument only up to scale $2^{-n}$ and use the almost sure Lipschitz property to estimate the remainder term.
\end{itemize}

To understand the advantage of Theorem 5.31, we first note the following.
\begin{itemize}
\item[b.] Show that $N(T, d, \varepsilon)$ diverges as $\varepsilon \downarrow 0$ whenever $|T|=\infty$.
\end{itemize}

As the covering number diverges, a nontrivial application of Corollary 5.25 requires that this divergence is sufficiently slow that $\sqrt{\log N(T, d, \varepsilon)}$ is integrable at zero. This is not always the case. On the other hand, Lemma 5.7 would give a nontrivial bound even when the covering number is not integrable, but the use of the almost sure Lipschitz property yields a very pessimistic bound. Theorem 5.31 provides the best of both worlds: it uses the "in probability" Lipschitz property as much as possible, while using the almost sure Lipschitz property to cut off the divergent part of the integral.

To illustrate the efficiency of Theorem 5.31, let us revisit once more the Wasserstein law of large numbers. We have resolved completely the rate of convergence in one dimension in Example 5.28. However, in higher dimensions, we have so far only obtained pessimistic rates in Problem 5.8.
\begin{itemize}
\item[c.] Show that we cannot obtain any nontrivial bound for the Wasserstein law of large numbers in dimensions $d \geq 2$ from Corollary 5.25.
\item[d.] Using Theorem 5.31, show that in the setting of Problem 5.8
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \lesssim \begin{cases}n^{-1 / 2} & \text { for } d=1, \\ n^{-1 / 2} \log n & \text { for } d=2, \\ n^{-1 / d} & \text { for } d \geq 3 .\end{cases}
$$
Unlike in the one-dimensional case, a lower bound (and hence the sharpness of the above estimates for the rates) is not immediately obvious in dimensions $d \geq 2$. We must work a little bit harder to obtain some insight.
\item[e.] Suppose that $\mu(d x)=\rho(x) d x$ with $\|\rho\|_{\infty}<\infty$. Show that
$$
\mathbf{E}\left[\min _{i=1, \ldots, n}\left\|x-X_{i}\right\|\right] \gtrsim n^{-1 / d} \quad \text { for all } x \in[0,1]^{d} \text {. }
$$
Hint: use $\mathbf{P}\left[\min _{i \leq n}\left\|x-X_{i}\right\| \geq t\right]=\mathbf{P}\left[\left\|x-X_{1}\right\| \geq t\right]^{n}$ and integrate.
\item[f.] Conclude that when $\mu$ has a bounded density, we have in any dimension $d$
$$
\mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \gtrsim n^{-1 / d} .
$$
Hint: consider the (random) function $f(x)=-\min _{i \leq n}\left\|x-X_{i}\right\|$.
\end{itemize}
Taking together all the upper and lower bounds that we have proved for the Wasserstein law of large numbers, we have evidently obtained sharp rates $\sim n^{-1 / 2}$ in dimension $d=1$ and $\sim n^{-1 / d}$ in dimension $d \geq 3$. The only case
still in question is dimension $d=2$, where there remains a gap between our lower and upper bounds $n^{-1 / 2} \lesssim \mathbf{E}\left[W_{1}\left(\mu_{n}, \mu\right)\right] \lesssim n^{-1 / 2} \log n$. It turns out that neither bound is sharp in this case: the correct rate is $\sim n^{-1 / 2}(\log n)^{1 / 2}$. It has been shown by Talagrand that this rather deep result, due to Ajtai, Komlós, and Tusnády, can be derived (in a nontrivial manner) using the more sophisticated generic chaining method that will be developed in Chapter 6.

\subsection*{5.4 Penalization and the slicing method}

Up to this point we have considered the suprema of subgaussian processes, which are necessarily centered $\mathbf{E}\left[X_{t}\right]=0$ (or at least $\mathbf{E}\left[X_{t}-X_{s}\right]=0$ for all $t, s$ ). It is often of interest, however, to consider random processes that have nontrivial mean behavior $t \mapsto \mathbf{E}\left[X_{t}\right]$. To this end, let us decompose
$$
X_{t}=\mathbf{E}\left[X_{t}\right]+Z_{t}
$$
in terms of its mean $\mathbf{E}\left[X_{t}\right]$ and fluctuations $Z_{t}=X_{t}-\mathbf{E}\left[X_{t}\right]$. It is natural to assume that the fluctuations $\left\{Z_{t}\right\}_{t \in T}$ form a subgaussian process. As
$$
\sup _{t \in T} X_{t}=\sup _{t \in T}\left\{Z_{t}+\mathbf{E}\left[X_{t}\right]\right\},
$$
the problem of controlling the supremum of $\left\{X_{t}\right\}_{t \in T}$ can evidently be interpreted as the problem of controlling the penalized supremum of a subgaussian process, where $\mathbf{E}\left[X_{t}\right]$ plays the role of the penalty. The chaining method is well suited to controlling the fluctuations, but not to controlling the penalty. The aim of this section is to develop a technique, called the slicing method, that reduces the problem of controlling a penalized supremum of a subgaussian process to controlling a subgaussian process without penalty. As penalized suprema arise in many settings, the slicing method is an important part of the toolbox needed to control the suprema of random processes.

There is, in fact, nothing special about the specific additive form of the penalty: the slicing method will prove to be useful in other cases as well. For example, in various situations it is of interest to control a weighted supremum
$$
\sup _{t, s \in T} \frac{X_{t}-X_{s}}{\rho(t, s)}
$$
of a subgaussian process $\left\{X_{t}\right\}_{t \in T}$ for some suitable function $\rho$ that should be viewed as a multiplicative (rather than additive) penalty. One could of course view $X_{t, s}=\left\{X_{t}-X_{s}\right\} / \rho(t, s)$ as a new stochastic process whose supremum we wish to compute, but it is generally far from clear that this process is subgaussian with respect to a natural distance. In such situations, the slicing method will once again provide an important tool to handle the penalty.

Let us illustrate the basic idea behind the slicing method in the multiplicative setting (the additive setting works much in the same way). Fix a sequence $\alpha_{k} \downarrow 0$ such that $\rho(s, t) \leq \alpha_{0}$ for all $s, t$. Then we can evidently write
$$
\mathbf{P}\left[\sup _{s, t \in T} \frac{X_{t}-X_{s}}{\rho(t, s)} \geq x\right]=\mathbf{P}\left[\sup _{k \geq 1} \sup _{\alpha_{k} \leq \rho(s, t) \leq \alpha_{k-1}} \frac{X_{t}-X_{s}}{\rho(t, s)} \geq x\right] .
$$
That is, we decompose the supremum over "slices" $\left\{(s, t): \alpha_{k} \leq \rho(s, t) \leq\right.$ $\left.\alpha_{k-1}\right\}$ of the index set $T \times T$. The key point is that on each slice, the penalty is controlled both from above and from below, so that it can be eliminated from the supremum. We can therefore estimate, using a union bound,
$$
\begin{aligned}
\mathbf{P}\left[\sup _{s, t \in T} \frac{X_{t}-X_{s}}{\rho(t, s)} \geq x\right] & \leq \sum_{k=1}^{\infty} \mathbf{P}\left[\sup _{\alpha_{k} \leq \rho(s, t) \leq \alpha_{k-1}} \frac{X_{t}-X_{s}}{\rho(t, s)} \geq x\right] \\
& \leq \sum_{k=1}^{\infty} \mathbf{P}\left[\sup _{\rho(s, t) \leq \alpha_{k-1}}\left\{X_{t}-X_{s}\right\} \geq \alpha_{k} x\right] .
\end{aligned}
$$
Each probability inside the sum on the right-hand side is the tail of the supremum of a subgaussian process without penalty. However, the penalty still appears implicitly, as it determines the subset of the index set over which the supremum is taken in each term in the sum. This subset is getting smaller as $k$ increases, which will decrease the probability; at the same time, the threshold $\alpha_{k} x$ also decreases, which will increase the probability. To be able to control the weighted supremum, we must therefore balance these competing forces: that is, the penalty must chosen in such a way that the size of the set $\left\{\rho(t, s) \leq \alpha_{k-1}\right\}$ shrinks sufficiently rapidly as compared to the level $\alpha_{k}$ to render the probabilities summable. This basic idea is common to all applications of the slicing method: however, its successful implementation requires a bit of tuning that is specific to the setting in which it is applied. Once the idea has been understood in detail in one representative example, the application of the slicing method in other situations is largely routine; several examples will be encountered in the problems at the end of this chapter.

As a nontrivial illustration of the slicing method, we will presently develop in detail a very useful general result on weighted suprema: we will control the modulus of continuity of subgaussian processes. This result is of significant interest in its own right, as it sheds new light on the meaning of the entropy integral that apprears in Corollary 5.25. An increasing function $\omega$ such that $\omega(0)=0$ is called a modulus of continuity for the random process $\left\{X_{t}\right\}_{t \in T}$ on the metric space ( $T, d$ ) if there is a random variable $K$ such that
$$
X_{t}-X_{s} \leq K \omega(d(t, s)) \quad \text { for all } t, s \in T \text {. }
$$
Evidently the function $\omega$ controls the "degree of smoothness" of $t \mapsto X_{t}$. To show that $\omega$ is a modulus of continuity, it clearly suffices to prove that
$$
K=\sup _{t, s \in T} \frac{X_{t}-X_{s}}{\omega(d(t, s))}<\infty \quad \text { a.s. }
$$
To this end, we will prove the following result.

Theorem 5.32 (Modulus of continuity). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on the metric space $(T, d)$. Assume that $N(T, d, \epsilon) \geq(c / \varepsilon)^{q}$ for some constants $c, q>0$ and all $\varepsilon>0$. Then the function
$$
\omega(\delta)=\int_{0}^{\delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
is a modulus of continuity for $\left\{X_{t}\right\}_{t \in T}$. In particular, we have
$$
\mathbf{E}\left[\sup _{t, s \in T} \frac{X_{t}-X_{s}}{\omega(d(t, s))}\right]<\infty .
$$

Theorem 5.32 provides us with new insight on the relevance of the entropy integral in Corollary 5.25: the latter controls not only the magnitude of the supremum of the process, but in fact even its degree of smoothness!

Remark 5.33. An explicit tail bound on the quantity $\sup _{t, s}\left\{X_{t}-X_{s}\right\} / \omega(d(t, s))$ can be read off from the proof of Theorem 5.32.

Remark 5.34. The technical condition $N(T, d, \epsilon) \geq(c / \varepsilon)^{q}$ required by Theorem 5.32 is very mild: it states that the metric dimension of $(T, d)$ is nonzero (cf. Remark 5.14). This is the case in almost all situations of practical interest. Nonetheless, this condition proves to be purely technical, and it can be shown that $\omega$ as defined in Theorem 5.32 is still a modulus of continuity for $\left\{X_{t}\right\}_{t \in T}$ even in the absence of the technical condition. The proof of this fact is in the same spirit as that of Theorem 5.32, but requires a more delicate tuning of the slicing and chaining method that does not provide much added insight. We avoid the added complications by imposing the additional technical condition in order to provide a clean illustration of the slicing method.

To control the terms that appear in the slicing method, we need a local version of the chaining inequality of Theorem 5.29 where the supremum is taken over $t, s \in T$ such that $\omega(d(t, s)) \leq \alpha_{k}$. Such a local inequality, which is very useful in its own right, can be derived rather easily from Theorem 5.29.

Proposition 5.35 (Local chaining inequality). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on the metric space $(T, d)$. Then for all $x, \delta \geq 0$
$$
\mathbf{P}\left[\sup _{\substack{t, s \in T \\ d(t, s) \leq \delta}}\left\{X_{t}-X_{s}\right\} \geq C \int_{0}^{\delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon+x\right] \leq C e^{-x^{2} / C \delta^{2}} .
$$
Proof. Define the random process $\left\{\tilde{X}_{t, s}\right\}_{(t, s) \in \tilde{T}}$ as
$$
\tilde{X}_{t, s}=X_{t}-X_{s}, \quad \tilde{T}=\{(t, s) \in T \times T: d(t, s) \leq \delta\} .
$$
Using the subgaussian property of $\left\{X_{t}\right\}_{t \in T}$ and Cauchy-Schwarz, we estimate
$$
\begin{aligned}
\mathbf{E}\left[e^{\lambda\left\{\tilde{X}_{t, s}-\tilde{X}_{u, v}\right\}}\right] & =\mathbf{E}\left[e^{\lambda\left\{X_{t}-X_{u}\right\}} e^{\lambda\left\{X_{s}-X_{v}\right\}}\right] \\
& \leq \mathbf{E}\left[e^{2 \lambda\left\{X_{t}-X_{u}\right\}}\right]^{1 / 2} \mathbf{E}\left[e^{2 \lambda\left\{X_{s}-X_{v}\right\}}\right]^{1 / 2} \\
& \leq e^{\lambda^{2}\left\{d(t, u)^{2}+d(s, v)^{2}\right\}},
\end{aligned}
$$
and by an entirely analogous argument
$$
\mathbf{E}\left[e^{\lambda\left\{\tilde{X}_{t, s}-\tilde{X}_{u, v}\right\}}\right] \leq \mathbf{E}\left[e^{2 \lambda\left\{X_{t}-X_{s}\right\}}\right]^{1 / 2} \mathbf{E}\left[e^{2 \lambda\left\{X_{u}-X_{v}\right\}}\right]^{1 / 2} \leq e^{2 \lambda^{2} \delta^{2}}
$$
If we define the metric $\tilde{d}$ on $\tilde{T}$ as
$$
\tilde{d}((t, s),(u, v))=2^{1 / 2} \sqrt{d(t, u)^{2}+d(s, v)^{2}} \wedge 2 \delta,
$$
we see that $\left\{\tilde{X}_{t, s}\right\}_{(t, s) \in \tilde{T}}$ is a subgaussian process on the metric space $(\tilde{T}, \tilde{d})$. As $\operatorname{diam}(\tilde{T}) \leq 2 \delta$ (and thus $N(\tilde{T}, \tilde{d}, \varepsilon)=1$ for $\varepsilon>2 \delta$ ), we obtain
$$
\mathbf{P}\left[\sup _{(t, s) \in \tilde{T}} \tilde{X}_{t, s} \geq C \int_{0}^{2 \delta} \sqrt{\log N(\tilde{T}, \tilde{d}, \varepsilon)} d \varepsilon+x\right] \leq C e^{-x^{2} / C \delta^{2}}
$$
by Theorem 5.29. Note that if $N$ is an $\varepsilon$-net for ( $T, d$ ), then $N \times N$ is a $2 \varepsilon$-net for $(\tilde{T}, \tilde{d})$. As $|N \times N|=|N|^{2}$, we obtain $N(\tilde{T}, \tilde{d}, 2 \varepsilon) \leq N(T, d, \varepsilon)^{2}$. Thus
$$
\int_{0}^{2 \delta} \sqrt{\log N(\tilde{T}, \tilde{d}, \varepsilon)} d \varepsilon \leq 2 \sqrt{2} \int_{0}^{\delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
and the proof is readily completed. \(\square\)

We can now complete the proof of Theorem 5.32.
Proof (Theorem 5.32). The slicing argument with $\alpha_{k}=\omega\left(\Delta 2^{-k}\right)$ yields
$$
\mathbf{P}\left[\sup _{s, t \in T} \frac{X_{t}-X_{s}}{\omega(d(t, s))} \geq x\right] \leq \sum_{k=1}^{\infty} \mathbf{P}\left[\sup _{d(s, t) \leq \Delta 2^{-k+1}}\left\{X_{t}-X_{s}\right\} \geq \omega\left(\Delta 2^{-k}\right) x\right],
$$
where we define $\Delta=\operatorname{diam}(T)$ for simplicity. We would like to apply Proposition 5.35 to each term in the sum. The problem is that here the integral $\omega\left(\Delta 2^{-k}\right)$ goes only up to the scale $\Delta 2^{-k}$, while the supremum is taken up to a larger scale $\Delta 2^{-k+1}$; in Proposition 5.35, the two scales must be the same. To resolve this issue, note that as $\varepsilon \mapsto N(T, d, \varepsilon)$ is a decreasing function
$$
\int_{\delta}^{2 \delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq \int_{0}^{\delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
for every $\delta>0$, so that in particular $\omega(2 \delta) \leq 2 \omega(\delta)$. Therefore
$$
\begin{aligned}
& \mathbf{P}\left[\sup _{s, t \in T} \frac{X_{t}-X_{s}}{\omega(d(t, s))} \geq 2(C+x)\right] \\
& \leq \sum_{k=1}^{\infty} \mathbf{P}\left[\sup _{d(s, t) \leq \Delta 2^{-k+1}}\left\{X_{t}-X_{s}\right\} \geq(C+x) \int_{0}^{\Delta 2^{-k+1}} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon\right] \\
& \leq \sum_{k=1}^{\infty} C e^{-\frac{x^{2}}{C}\left(\frac{1}{\Delta 2^{-k+1}} \int_{0}^{\Delta 2^{-k+1}} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon\right)^{2}} \\
& \leq \sum_{k=1}^{\infty} C e^{-x^{2} \log N\left(T, d, \Delta 2^{-k+1}\right) / C,}
\end{aligned}
$$
where we have used Proposition 5.35 and that $\varepsilon \mapsto N(T, d, \varepsilon)$ is decreasing. We now note that the technical assumption $N(T, d, \varepsilon) \geq(c / \varepsilon)^{q}$ implies that $\log N\left(T, d, \Delta 2^{-k+1}\right)$ grows at least linearly in $k$. Thus the above sum is a geometric series, and we readily obtain an estimate of the form
$$
\mathbf{P}\left[\sup _{s, t \in T} \frac{X_{t}-X_{s}}{\omega(d(t, s))} \geq 2 C+x\right] \leq A e^{-x^{2} / A} \quad \text { for all } x \geq 1,
$$
where $C$ is the universal constant from Proposition 5.35 and $A$ is a constant that depends on $c, q$ only. Integrating the tail bound yields the conclusion. \(\square\)

Remark 5.36. The proof of Theorem 5.32 highlights the competing demands on our choice of slicing sequence $\alpha_{k}$. On the one hand, we want $\alpha_{k-1}$ and $\alpha_{k}$ to be sufficiently close together that the scales at which the supremum and the tail probability are evaluated are of the same order in each term in the slicing argument. This requires that the sequence $\alpha_{k}$ converges not too quickly. On the other hand, we want $\alpha_{k-1}$ and $\alpha_{k}$ to be sufficiently far apart that the probabilities in the slicing bound are summable. This requires that the sequence $\alpha_{k}$ converges not too slowly. In the proof of Theorem 5.32, we initially chose a geometric sequence $\alpha_{k}=\omega\left(\Delta 2^{-k}\right)$ to ensure that $\alpha_{k} \leq \alpha_{k-1} \leq 2 \alpha_{k}$ are not too far apart; we subsequently imposed the technical condition on the covering numbers to ensure that the probabilities are summable.

To illustrate Theorem 5.32, let us prove a classical result in stochastic analysis due to P. Lévy on the modulus of continuity of Brownian motion.

Example 5.37 (Modulus of continuity of Brownian motion). Let $\left\{B_{t}\right\}_{t \in[0,1]}$ be standard Brownian motion. As $B_{t}-B_{s}$ is Gaussian, we compute exactly
$$
\mathbf{E}\left[e^{\lambda\left\{B_{t}-B_{s}\right\}}\right]=e^{\lambda^{2}|t-s| / 2},
$$
Thus $\left\{B_{t}\right\}_{t \in[0,1]}$ is subgaussian on ( $[0,1], d$ ) with the metric $d(t, s)=\sqrt{|t-s|}$. Moreover, by Lemma 5.13, we readily obtain the estimates
$$
\frac{1}{\varepsilon^{2}} \leq N([0,1], d, \varepsilon)=N\left([0,1],|\cdot|, \varepsilon^{2}\right) \leq \frac{3}{\varepsilon^{2}}
$$
for $\varepsilon \leq 1$. Thus Theorem 5.32 states that
$$
\left|B_{t}-B_{s}\right| \lesssim \omega(\sqrt{|t-s|}) \quad \text { for all } t, s \in[0,1] \quad \text { a.s., }
$$
where
$$
\omega(\delta)=\int_{0}^{\delta} \sqrt{\log \frac{3}{\varepsilon^{2}}} d \varepsilon \lesssim \delta \sqrt{\log \frac{1}{\delta}} .
$$
That is, the sample paths of Brownian motion are slightly less smooth than Hölder- $\frac{1}{2}$ by a logarithmic factor. It is easy to see that this result is sharp! Indeed, note that as Brownian motion has independent increments,
$$
\sup _{|t-s| \leq \varepsilon} \frac{\left|B_{t}-B_{s}\right|}{\omega(\sqrt{|t-s|})} \geq \max _{n \leq \varepsilon^{-1}} \frac{B_{n \varepsilon}-B_{(n-1) \varepsilon}}{\omega(\sqrt{\varepsilon})} \gtrsim \frac{\max _{n \leq N} X_{n}}{\sqrt{\log N}},
$$
where $N=\varepsilon^{-1}$ and $X_{n}=\varepsilon^{-1 / 2}\left\{B_{n \varepsilon}-B_{(n-1) \varepsilon}\right\}$ are i.i.d. $\sim N(0,1)$. Thus
$$
\mathbf{E}\left[\limsup _{|t-s| \downarrow 0} \frac{\left|B_{t}-B_{s}\right|}{\omega(\sqrt{|t-s|})}\right] \gtrsim \limsup _{N \rightarrow \infty} \frac{\mathbf{E}\left[\max _{n \leq N} X_{n}\right]}{\sqrt{\log N}}>0
$$
by Problem 5.1, so the modulus of continuity $\omega(\sqrt{|t-s|})$ is evidently sharp.

\section*{Problems}
5.12 (Empirical risk minimization I: slicing). Empirical risk minimization is a simple but fundamental idea that arises throughout machine learning, statistics (where it is often called $M$-estimation), and stochastic programming (where it is called sample average approximation). The basic problem can be phrased as follows. Let $(T, d)$ be a metric space, and consider a given family of functions $\left\{f_{t}: t \in T\right\}$ on some probability space $(\mathbb{X}, \mu)$. We define the risk of $t \in T$ as $R(t):=\mu f_{t}$. Our goal is to select $t^{*} \in T$ that minimizes the risk:
$$
t^{*}:=\underset{t \in T}{\arg \min } R(t):=\underset{t \in T}{\arg \min } \mu f_{t} .
$$
However, it may be impossible to do this directly: either because the measure $\mu$ is unknown (in machine learning and statistics), or because computing integrals with respect to $\mu$ is intractable (in stochastic programming). Instead, we assume that we have access to $n$ i.i.d. samples $X_{1}, \ldots, X_{n} \sim \mu$. By the law of large numbers, the risk should be well approximated by the empirical risk
$$
R(t) \approx \mu_{n} f_{t}:=\frac{1}{n} \sum_{k=1}^{n} f_{t}\left(X_{k}\right)
$$
when the sample size $n$ is large. The empirical risk minimizer
$$
\hat{t}_{n}:=\underset{t \in T}{\arg \min } \mu_{n} f_{t}
$$
should therefore be a good approximation of the optimum $t^{*}$. We would like to find out how good of an approximation this is: that is, we would like to bound the excess risk $R\left(\hat{t}_{n}\right)-R\left(t^{*}\right)$ of the empirical risk minimizer.
\begin{itemize}
\item[a.] Argue that
$$
\mathbf{P}\left[R\left(\hat{t}_{n}\right)-R\left(t^{*}\right) \geq \delta\right] \leq \mathbf{P}\left[\sup _{\substack{t \in T \\ R(t)-R\left(t^{*}\right) \geq \delta}} \mu_{n}\left(f_{t^{*}}-f_{t}\right) \geq 0\right] .
$$
Hint: use that $\mu_{n}\left(f_{t^{*}}-f_{\hat{t}_{n}}\right) \geq 0$ by construction.
\item[b.] Define the random process $X_{t}:=\mu_{n}\left(f_{t^{*}}-f_{t}\right)$. Note that $X_{t}$ is not centered, so that we cannot apply chaining directly. However, show that
$$
Z_{t}:=n^{1 / 2}\left\{X_{t}+R(t)-R\left(t^{*}\right)\right\}
$$
is subgaussian on $(T, d)$ with the metric $d(t, s):=\left\|f_{t}-f_{s}\right\|_{\infty}$.
\item[c.] Use the slicing argument to show that
$$
\mathbf{P}\left[R\left(\hat{t}_{n}\right)-R\left(t^{*}\right) \geq \delta\right] \leq \sum_{k=1}^{\infty} \mathbf{P}\left[\sup _{R(t)-R\left(t^{*}\right) \leq \delta 2^{k}} Z_{t} \geq \delta 2^{k-1} n^{1 / 2}\right] .
$$
\item[d.] The bound we have obtained already suffices to obtain a crude upper bound on the magnitude of the excess risk: show that if
$$
\int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon<\infty
$$
(and assuming $\left\{Z_{t}\right\}_{t \in T}$ is separable), we have
$$
R\left(\hat{t}_{n}\right)-R\left(t^{*}\right)=O_{P}\left(n^{-1 / 2}\right) .
$$
Hint: set $\delta=n^{-1 / 2}(K+x)$ for a sufficiently large constant $K$, and replace the supremum in the slicing bound by the supremum over the entire set $T$.
\end{itemize}

The above bound on the excess risk is exceedingly pessimistic. Indeed, if we set $\delta=K n^{-1 / 2}$, then the suprema in the slicing bound are taken over the sets $T_{k, n}=\left\{t \in T: R(t)-R\left(t^{*}\right) \leq K 2^{k} n^{-1 / 2}\right\}$ which shrink rapidly as $n$ increases. Thus these suprema should be much smaller than is captured by our crude estimate on the excess risk, where we have entirely ignored this effect. However, we cannot obtain more precise rates unless we are able to control the sizes of the sets $T_{k}$, and this requires to impose a suitable assumption on the risk $R(t)$. To this end, it is common to assume that a margin condition
$$
R(t)-R\left(t^{*}\right) \geq\left(d\left(t, t^{*}\right) / c_{1}\right)^{\alpha} \quad \text { for all } t \in T
$$
holds for some constants $c_{1}>0$ and $\alpha>1$.
\begin{itemize}
\item[e.] Assume that the margin condition holds and that
\end{itemize}
$$
\int_{0}^{\delta} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq c_{2} \delta^{\beta}
$$
for some $c_{2}>0$ and $0<\beta<1$. Show that
$$
R\left(\hat{t}_{n}\right)-R\left(t^{*}\right)=o_{P}\left(n^{-\alpha / 2(\alpha-\beta)}\right) .
$$
Hint: choose $\delta=c_{3} n^{-\alpha / 2(\alpha-\beta)}$ in the slicing bound for a sufficiently large constant $c_{3}$ (depending on $c_{1}, c_{2}, \alpha, \beta$ ). Then we can estimate
$$
C \int_{0}^{c_{1} \delta^{1 / \alpha} 2^{k / \alpha}} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq \delta 2^{k-2} n^{1 / 2}
$$
and thus it is possible to apply Proposition 5.35.
Remark 5.38. The bounds obtained in the previous problem are often unsatisfactory in practice. The reason is that we have endowed $T$ with the uniform norm $d(t, s):=\left\|f_{t}-f_{s}\right\|_{\infty}$, which is too stringent in most applications: it difficult both to satisfy the margin condition and to control the covering numbers for such a strong norm. The uniform norm is the best we can hope for, however, if we use only the subgaussian property of $\left\{Z_{t}\right\}_{t \in T}$ (Azuma-Hoeffding). Later in this course, we will develop new tools from empirical process theory that make it possible to obtain uniform bounds on the supremum of empirical averages $\mu_{n} f-\mu f$ under much weaker norms. With this machinery in place, however, the slicing argument will go through precisely as we used it above.
5.13 (Empirical risk minimization II: modulus of continuity). The goal of this problem is to outline an alternative proof of the results obtained in the previous problem: rather than employing the slicing argument directly, we will deduce the bound on the excess risk from the modulus of continuity of the process $\left\{Z_{t}\right\}_{t \in T}$. This is not really different, of course, as one must still use slicing (in the form of Theorem 5.32) to control the modulus of continuity. The main point of the present problem, however, is to emphasize that the modulus of continuity arises naturally in the empirical risk minimization problems.

In the sequel, we work in the same setting as in the previous problem.
\begin{itemize}
\item[a.] Show that
$$
R\left(\hat{t}_{n}\right)-R\left(t^{*}\right) \leq \mu_{n}\left(f_{t^{*}}-f_{\hat{t}_{n}}\right)-\mu\left(f_{t^{*}}-f_{\hat{t}_{n}}\right)=n^{-1 / 2} Z_{\hat{t}_{n}} .
$$
Hint: use that $\mu_{n}\left(f_{t^{*}}-f_{\hat{t}_{n}}\right) \geq 0$ by construction.
\item[b.] Show directly (without slicing) that if
$$
\int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon<\infty,
$$
then we have
$$
\mathbf{E}\left[R\left(\hat{t}_{n}\right)-R\left(t^{*}\right)\right] \lesssim n^{-1 / 2} .
$$
\end{itemize}
\begin{itemize}
\item[c.] The reason that the above bound is pessimistic is that $\hat{t}_{n} \rightarrow t^{*}$, so we expect that $Z_{\hat{t}_{n}}-Z_{t^{*}} \ll \sup _{t \in T}\left\{Z_{t}-Z_{t^{*}}\right\}$. To capture this behavior, suppose that $\omega(\delta)=\delta^{\beta}$ is a modulus of continuity for $\left\{Z_{t}\right\}_{t \in T}$, so $Z_{\hat{t}_{n}}-Z_{t^{*}} \lesssim d\left(\hat{t}_{n}, t^{*}\right)^{\beta}$ a.s. If in addition the margin condition holds, show that this implies
$$
R\left(\hat{t}_{n}\right)-R\left(t^{*}\right) \lesssim n^{-\alpha / 2(\alpha-\beta)} \quad \text { a.s. }
$$
\item[d.] Deduce the conclusion of the previous problem from the off-the-shelf modulus of continuity result obtained in Theorem 5.32.
\end{itemize}
5.14 (Law of iterated logarithm). A classical application of the slicing method in probability theory is the proof of the law of iterated logarithm. In this problem, we will prove the simplest form of such a result.

Let $X_{1}, X_{2}, \ldots$ be i.i.d. Gaussian random variables with zero mean and unit variance. We aim to show the law of iterated logarithm
$$
\limsup _{n \rightarrow \infty} \frac{1}{\sqrt{2 n \log \log n}} \sum_{k=1}^{n} X_{k} \leq 1 \quad \text { a.s. }
$$
(in fact, with a bit more work one can prove that equality holds a.s.)
\begin{itemize}
\item[a.] Use the slicing method to show that for $\beta>1$ and $m \in \mathbb{N}$
$$
\begin{aligned}
& \mathbf{P}\left[\sup _{n \geq \beta^{m}} \frac{1}{\sqrt{2 n \log \log n}} \sum_{k=1}^{n} X_{k} \geq x\right] \\
& \leq \sum_{\ell=m}^{\infty} \mathbf{P}\left[\max _{n \leq \beta^{\ell+1}} \sum_{k=1}^{n} X_{k} \geq x \sqrt{2 \beta^{\ell}\{\log \ell+\log \log \beta\}}\right] .
\end{aligned}
$$
\item[b.] Prove the following maximal inequality:
$$
\mathbf{P}\left[\sup _{n \leq N} \sum_{k=1}^{n} X_{k} \geq x\right] \leq e^{-x^{2} / 2 N} .
$$
Hint: without the sup, this is the Chernoff bound for Gaussian variables. Now note that $M_{n}=\sum_{k=1}^{n} X_{k}$ is a martingale, so $e^{\lambda M_{n}}$ is a submartingale. Improve the Chernoff bound using Doob's submartingale inequality.
\item[c.] Show that whenever $x^{2}>\beta$
$$
\lim _{m \rightarrow \infty} \mathbf{P}\left[\sup _{n \geq \beta^{m}} \frac{1}{\sqrt{2 n \log \log n}} \sum_{k=1}^{n} X_{k} \geq x\right]=0,
$$
and conclude the form of the law of iterated logarithm stated above.
\end{itemize}
5.15 (Maxima of independent Gaussians). Let $\left\{X_{n}\right\}_{n \geq 0}$ be i.i.d. $N(0,1)$ random variables. Of course, it is trivially seen that $\sup _{n} X_{n}=\infty$ a.s., so there is nothing interesting to be said about the supremum of the process $\left\{X_{n}\right\}_{n \geq 0}$ itself. However, even when the supremum of a process is infinite, the penalized supremum can still be finite if the penalty is chosen appropriately.
\begin{itemize}
\item[a.] Let $a_{n} \uparrow \infty$. Show that $\sup _{n} X_{n} / a_{n}<\infty$ if and only if $a_{n} \gtrsim \sqrt{\log n}$.
\item[b.] Let $b_{n} \uparrow \infty$. Show that $\sup _{n}\left\{X_{n}-b_{n}\right\}<\infty$ if and only if $b_{n} \gtrsim \sqrt{\log n}$.
\end{itemize}

\section*{Notes}
§5.1. The use of union bounds to estimate maxima of independent random variables is classical. The proof of Lemma 5.1 arises naturally from the development of maximal inequalities in terms of Orlicz norms, cf. [107]; the present formulation is taken from [25]. Orlicz norms make it possible to define bona fide Banach spaces of random variables with given tail behavior, and are therefore particularly useful in a functional-analytic setting. The Johnson-Lindenstrauss lemma (Problem 5.3) can be found, for example, in [92].
§5.2. Covering and packing numbers were first studied systematically in the beautiful paper of Kolmogorov and Tikhomirov [80], which remains surprisingly modern. The covering number estimates of finite-dimensional balls and of Lipschitz functions are already obtained there. The application of Lemma 5.7 is often referred to as "an $\varepsilon$-net argument"; it is the simplest and most classical method to bound the supremum of a random process. Much more on estimating the norm of a random matrix can be found in [146].
§5.3. The chaining method appears in any first course on stochastic processes in the form of the Kolmogorov continuity theorem [79, Theorem 2.2.8]. It was developed by Kolmogorov in 1934 but apparently never published by him (see [40]). The general formulation for (sub)gaussian processes in terms of covering numbers is due to Dudley [52]. A method of chaining using Orlicz norms due to Pisier [107] has become popular as it yields tail bounds without any additional effort. The tail bound of Theorem 5.29 (whose proof was inspired by [148]) is much sharper, however, and we have therefore avoided chaining with Orlicz norms. A different approach to deriving sharp chaining tail bounds can be found in [85, section 11.1]. The sharp rates of convergence for the Wasserstein LLN stated in Problem 5.11 can be found in [4] (see also [137]).
§5.4. The idea behind the slicing (also known as peeling or stratification) method already arises in the classical proof of the law of iterated logarithm (Problem 5.14) and has a long history of applications to empirical processes. Theorem 5.32 appears, without the additional technical condition, in [53]. Problems 5.12 and 5.13 only give a flavor of numerous applications of these ideas in mathematical statistics; see [68,67] for much more on this topic.

\section*{Gaussian processes}

In the previous chapter, we developed the chaining method to bound the suprema of subgaussian processes. This provides a powerful tool that is useful in many applications. However, at this point in the course, it is not entirely clear why this method is so effective: at first sight the method appears quite crude, being at its core little more than a conveniently organized union bound. It is therefore a remarkable fact that some form of the chaining method suffices in many situations (in some cases in a more sophisticated form than was developed in the previous chapter) to obtain sharp results.

To understand when the chaining method is sharp, we must supplement our chaining upper bounds in terms of corresponding lower bounds. It is clear that we cannot expect to obtain sharp lower bounds at the level of generality of subgaussian processes; even in the case of finite maxima, we have seen that we need the additional assumption of independence to obtain lower bounds. In the case of general suprema, a more specific structure is needed. In this chapter we will investigate the case of Gaussian processes, for which a very precise understanding of these questions can be obtained.

Definition 6.1 (Gaussian process). The random process $\left\{X_{t}\right\}_{t \in T}$ is called a (centered) Gaussian process if the random variables $\left\{X_{t_{1}}, \cdots, X_{t_{n}}\right\}$ are centered and jointly Gaussian for all $n \geq 1, t_{1}, \cdots, t_{n} \in T$.

There are several reasons to concentrate on Gaussian processes:
\begin{itemize}
\item[1.] Gaussian processes arise naturally in many important applications, both explicitly and implicitly as a mathematical tool in proofs.
\item[2.] Gaussian processes provide us with the simplest prototypical setting in which to investigate and understand chaining lower bounds.
\item[3.] Our investigation of Gaussian processes will give rise to new ideas and methods that are applicable far beyond the Gaussian setting.
\end{itemize}

Remark 6.2. In the sequel, all Gaussian processes will be assumed to be centered (that is, $\mathbf{E}\left[X_{t}\right]=0$ ) unless stated otherwise. Some methods to deal with non-centered processes were discussed in section 5.4.

Let us remark at the outset that for a Gaussian process $\left\{X_{t}\right\}_{t \in T}$, we have
$$
\mathbf{E}\left[e^{\lambda\left\{X_{t}-X_{s}\right\}}\right]=e^{\lambda^{2} \mathbf{E}\left[\left|X_{t}-X_{s}\right|^{2}\right] / 2} .
$$
Thus a Gaussian process determines a canonical metric on the index set $T$.
Definition 6.3 (Natural distance). A Gaussian process $\left\{X_{t}\right\}_{t \in T}$ is subgaussian on $(T, d)$ for the natural distance $d(t, s):=\mathbf{E}\left[\left|X_{t}-X_{s}\right|^{2}\right]^{1 / 2}$.

Gaussian processes $\left\{X_{t}\right\}_{t \in T}$ will always be considered as being defined on ( $T, d$ ) endowed with the natural distance $d$. As we will see in the sequel, the magnitude of the suprema of Gaussian processes can be understood completely (up to universal constants) in terms of chaining under the natural distance. Once this has been understood, we can truly conclude that chaining is the "right" way to think about the suprema of random processes.

\subsection*{6.1 Comparison inequalities}

How can we obtain a lower bound on the expected supremum of a Gaussian processes? The simplest possible situation is one that was already developed in Problem 5.1: if $X_{1}, \ldots, X_{n}$ are i.i.d. Gaussians, the maximal inequalities of section 5.1 are sharp. As this elementary fact will form the basis for all further developments, let us begin by giving a complete proof.

Lemma 6.4. If $X_{1}, \ldots, X_{n}$ are i.i.d. $N\left(0, \sigma^{2}\right)$ random variables, then
$$
c \sigma \sqrt{\log n} \leq \mathbf{E}\left[\max _{i \leq n} X_{i}\right] \leq \sigma \sqrt{2 \log n}
$$
for a universal constant $c$.
Proof. The upper bound follows immediately from Lemma 5.1 (and does not require independence). To prove the lower bound, note that for any $\delta>0$
$$
\begin{aligned}
\mathbf{E}\left[\max _{i \leq n} X_{i}\right] & =\int_{0}^{\infty} \mathbf{P}\left[\max _{i \leq n} X_{i} \geq t\right] d t+\mathbf{E}\left[\max _{i \leq n} X_{i} \wedge 0\right] \\
& \geq \delta \mathbf{P}\left[\max _{i \leq n} X_{i} \geq \delta\right]+\mathbf{E}\left[X_{1} \wedge 0\right] \\
& =\delta\left\{1-\left(1-\mathbf{P}\left[X_{1} \geq \delta\right]\right)^{n}\right\}+\mathbf{E}\left[X_{1} \wedge 0\right]
\end{aligned}
$$
as $\mathbf{P}\left[\max _{i \leq n} X_{i} \geq t\right]$ is decreasing in $t$ and as $\left\{X_{i}\right\}$ are i.i.d. Now note that
$$
\mathbf{P}\left[X_{1} \geq \delta\right]=\int_{\delta}^{\infty} \frac{e^{-x^{2} / 2 \sigma^{2}}}{\sqrt{2 \pi \sigma^{2}}} d x \geq \frac{e^{-\delta^{2} / \sigma^{2}}}{c_{1}}
$$
for a universal constant $c_{1}$, where we used $x^{2}=(x-\delta+\delta)^{2} \leq 2(x-\delta)^{2}+2 \delta^{2}$. Thus if we choose the parameter $\delta$ as
$$
\delta=\sigma \sqrt{\log n}-\sigma \sqrt{\log c_{1}},
$$
we have $\mathbf{P}\left[X_{1} \geq \delta\right] \geq 1 / n$. This implies
$$
\mathbf{E}\left[\max _{i \leq n} X_{i}\right] \geq\left(1-e^{-1}\right) \sigma \sqrt{\log n}-c_{2} \sigma
$$
for a universal constant $c_{2}$. Thus the result follows when $n \geq e^{4 c_{2}^{2} /\left(1-e^{-1}\right)^{2}}$. On the other hand, as there are only a finite number of values $n<e^{4 c_{2}^{2} /\left(1-e^{-1}\right)^{2}}$, the lower bound trivially holds with some universal constant in this case. \(\square\)

Let $\left\{X_{t}\right\}_{t \in T}$ be a random process on a general index set $T$. The intuition behind the upper bounds developed in the previous chapter was that while $X_{t}$ and $X_{s}$ will be strongly dependent when $t$ and $s$ are close together, $X_{t}$ and $X_{s}$ can be nearly independent when $t$ and $s$ are far apart. This motivated the approximation of the supremum by finite maxima over well separated points, for which the result of Lemma 5.1 might reasonably be expected to be sharp. However, we never actually used any form of independence in the proofs: our upper bounds still work even if the intuition fails. On the other hand, we can only expect these bounds to be sharp if the intuition does in fact hold. The first challenge that we face in proving lower bounds is therefore to make mathematical sense of the above intuition that was only used as a guiding heuristic for obtaining upper bounds in the previous chapter. This is precisely what will be done in this section in the setting of Gaussian processes.

What should such a result look like? Let $N$ be a maximal $\varepsilon$-packing of $T$. If $\left\{X_{t}: t \in N\right\}$ behave in some sense like independent Gaussians, then we would expect by Lemma 6.4 that $\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \mathbf{E}\left[\max _{t \in N} X_{t}\right] \gtrsim \sqrt{\log |N|}$. In view of the duality between packing and covering numbers (Lemma 5.12), this is precisely the content of the following result.

Theorem 6.5 (Sudakov). For a Gaussian process $\left\{X_{t}\right\}_{t \in T}$, we have
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \sup _{\varepsilon>0} \varepsilon \sqrt{\log N(T, d, \varepsilon)}
$$
for a universal constant $c$.
Remark 6.6. Combining Sudakov's lower bound with the upper bound obtained in the previous chapter by chaining, we have evidently shown that
$$
\sup _{\varepsilon>0} \varepsilon \sqrt{\log N(T, d, \varepsilon)} \lesssim \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \lesssim \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon,
$$
or, equivalently up to universal constants,
$$
\sup _{k \in \mathbb{Z}} 2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)} \lesssim \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \lesssim \sum_{k \in \mathbb{Z}} 2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)} .
$$
Thus the upper bound and the lower bound we have obtained contain precisely the same terms at every scale; however, the upper bound is a multiscale bound (a sum over all scales), while the lower bound is a single scale bound (a maximum over all scales). These two bounds are not as far apart as may appear at first sight: in many situations the terms $2^{-k} \sqrt{\log N\left(T, d, 2^{-k}\right)}$ behave like a geometric series, so that their sum is of the same order as the largest term. There are also many cases, however, where there is indeed a gap between these two bounds. The main objective in the remainder of this chapter will be to close the gap between these upper and lower bounds.

Remark 6.7. We have phrased Theorem 6.5 in terms of the covering numbers $N(T, d, \varepsilon)$ to bring out the similarity between the upper and lower bounds. It should be emphasized, however, that upper and lower bounds require in principle fundamentally different ingredients. Upper bounds, which require approximation of every point in the index set $T$, are naturally obtained in terms of a covering of $T$. On the other hand, lower bounds, which require a subset of $T$ that is well separated, are naturally obtained in terms of a packing of $T$ (indeed, it is in fact the packing number $D(T, d, \varepsilon)$ and not the covering number that arises in the proof of Theorem 6.5). The duality of packing and covering, while somewhat hidden in the statement of our results, therefore lies at the heart of the development of matching upper and lower bounds. While the duality between packing an covering numbers (Lemma 5.12) is elementary, the development of a more sophisticated form of this duality will prove to be one of the challenges that we must surmount in our quest to develop matching chaining upper and lower bounds for Gaussian processes.

We now turn to the proof of Theorem 6.5. The key idea that we aim to make precise is that if $N$ is an $\varepsilon$-packing, then the Gaussian vector $\left\{X_{t}\right\}_{t \in N}$ behaves in some sense like a collection $\left\{Y_{t}\right\}_{t \in N}$ of i.i.d. Gaussians, so that we can apply Lemma 6.4. We therefore need a tool that allows us to compare the maxima of two different Gaussian vectors. To this end, we will use the following classical comparison inequality for Gaussian vectors.

Theorem 6.8 (Slepian-Fernique). Let $X \sim N\left(0, \Sigma^{X}\right)$ and $Y \sim N\left(0, \Sigma^{Y}\right)$ be $n$-dimensional Gaussian vectors. Suppose that we have
$$
\mathbf{E}\left|X_{i}-X_{j}\right|^{2} \geq \mathbf{E}\left|Y_{i}-Y_{j}\right|^{2} \quad \text { for all } i, j=1, \ldots, n .
$$
Then
$$
\mathbf{E}\left[\max _{i \leq n} X_{i}\right] \geq \mathbf{E}\left[\max _{i \leq n} Y_{i}\right] .
$$

Using this comparison inequality, we can now easily complete the proof of Sudakov's inequality by comparing with the independent case.

Proof (Theorem 6.5). Fix $\varepsilon>0$ and an $\varepsilon$-packing $N$ of $T$ for the time being. Define $X=\left\{X_{t}\right\}_{t \in N}$, and let $Y=\left\{Y_{t}\right\}_{t \in N}$ be i.i.d. $N\left(0, \varepsilon^{2} / 2\right)$ variables. Then
$$
\mathbf{E}\left|X_{t}-X_{s}\right|^{2}=d(t, s)^{2} \geq \varepsilon^{2}=\mathbf{E}\left|Y_{t}-Y_{s}\right|^{2} \quad \text { for all } t, s \in N, t \neq s .
$$
Therefore, we obtain using Theorem 6.8 and Lemma 6.4
$$
\mathbf{E}\left[\max _{t \in T} X_{t}\right] \geq \mathbf{E}\left[\max _{t \in N} X_{t}\right] \geq \mathbf{E}\left[\max _{t \in N} Y_{t}\right] \geq c \varepsilon \sqrt{\log |N|} .
$$
We now optimize over $\varepsilon>0$ and $\varepsilon$-packings $N$ to obtain
$$
\mathbf{E}\left[\max _{t \in T} X_{t}\right] \geq c \sup _{\varepsilon>0} \varepsilon \sqrt{\log D(T, d, \varepsilon)} \geq c \sup _{\varepsilon>0} \varepsilon \sqrt{\log N(T, d, \varepsilon)},
$$
where we have used Lemma 5.12 in the last inequality. \(\square\)

We now turn to the proof of Theorem 6.8. Let us note that up to this point, we have not used any properties that are particularly specific to Gaussian processes. Indeed, in Lemma 6.4 we used only a subgaussian-type lower bound on the tail probabilities, and the conclusions of Theorems 6.5 and 6.8 can certainly hold also for other types of processes. In the proof of Theorem 6.8, however, we will perform computations that exploit the specific form of the Gaussian distribution. This is the only point in this chapter we will use the full strength of the Gaussian assumption. The Gaussian interpolation technique that will be used in the proof is of interest in its own right, and proves to be useful in many other interesting problems involving Gaussian variables.

The idea behind the proof of Theorem 6.8 is as follows. We would like to prove that the expected maximum of the vector $Y$ is smaller than that of the vector $X$. Rather than proving this directly, we will define a family of Gaussian vectors $\{Z(t)\}_{t \in[0,1]}$ that interpolate between $Z(0)=Y$ and $Z(1)=X$. To establish Theorem 6.8, it then suffices to show that the expected maximum of $Z(t)$ is increasing in $t$. The beauty of this approach is that the latter problem can be investigated "locally" by considering the derivative with respect to $t$.

Lemma 6.9 (Interpolation). Let $X \sim N\left(0, \Sigma^{X}\right)$ and $Y \sim N\left(0, \Sigma^{Y}\right)$ be independent $n$-dimensional Gaussian vectors, and define
$$
Z(t)=\sqrt{t} X+\sqrt{1-t} Y, \quad t \in[0,1] .
$$
Then we have for every smooth function $f$
$$
\frac{d}{d t} \mathbf{E}[f(Z(t))]=\frac{1}{2} \sum_{i, j=1}^{n}\left(\Sigma_{i j}^{X}-\Sigma_{i j}^{Y}\right) \mathbf{E}\left[\frac{\partial^{2} f}{\partial x_{i} \partial x_{j}}(Z(t))\right] .
$$

The result of Lemma 6.9 is very closely related to the computations that we performed to prove the Gaussian Poincaré inequality in section 2.3.1: the second derivative appears here for precisely the same reason as it does in the generator of the Ornstein-Uhlenbeck process. To prove Lemma 6.9, we require a multidimensional version of the Gaussian integration by parts Lemma 2.23.

Lemma 6.10 (Gaussian integration by parts). Let $X \sim N(0, \Sigma)$. Then
$$
\mathbf{E}\left[X_{i} f(X)\right]=\sum_{j=1}^{n} \Sigma_{i j} \mathbf{E}\left[\frac{\partial f}{\partial x_{j}}(X)\right] .
$$
Proof. Let $Z \sim N(0, I)$. Then $X$ has the same distribution as $\Sigma^{1 / 2} Z$ Thus
$$
\mathbf{E}\left[X_{i} f(X)\right]=\sum_{k=1}^{n} \Sigma_{i k}^{1 / 2} \mathbf{E}\left[Z_{k} f\left(\Sigma^{1 / 2} Z\right)\right]=\sum_{k=1}^{n} \Sigma_{i k}^{1 / 2} \mathbf{E}\left[Z_{k} g(Z)\right],
$$
where $g(z)=f\left(\Sigma^{1 / 2} z\right)$. As $\left\{Z_{k}\right\}$ are independent, we can apply the integration by parts Lemma 2.23 conditionally on $\left\{Z_{j}\right\}_{j \neq k}$ to obtain
$$
\mathbf{E}\left[Z_{k} g(Z)\right]=\mathbf{E}\left[\frac{\partial g}{\partial z_{k}}(Z)\right]=\sum_{j=1}^{n} \Sigma_{j k}^{1 / 2} \mathbf{E}\left[\frac{\partial f}{\partial x_{j}}\left(\Sigma^{1 / 2} Z\right)\right] .
$$
The proof is easily completed as $\sum_{k} \sum_{i k}^{1 / 2} \sum_{j k}^{1 / 2}=\sum_{i j}$. \(\square\)

Using the Gaussian integration by parts property, the proof of the interpolation Lemma 6.9 is now a matter of straightforward computation.

Proof (Lemma 6.9). We readily compute
$$
\begin{aligned}
\frac{d}{d t} \mathbf{E}[f(Z(t))] & =\sum_{i=1}^{n} \mathbf{E}\left[\frac{\partial f}{\partial x_{i}}(Z(t)) \frac{d Z_{i}(t)}{d t}\right] \\
& =\frac{1}{2} \sum_{i=1}^{n} \mathbf{E}\left[\frac{\partial f}{\partial x_{i}}(Z(t))\left\{\frac{X_{i}}{\sqrt{t}}-\frac{Y_{i}}{\sqrt{1-t}}\right\}\right] .
\end{aligned}
$$
As $X$ and $Y$ are independent, we can apply Lemma 6.10 to the $2 n$-dimensional Gaussian vector $(X, Y)$ to compute the first term on the right as
$$
\mathbf{E}\left[\frac{\partial f}{\partial x_{i}}(Z(t)) \frac{X_{i}}{\sqrt{t}}\right]=\sum_{j=1}^{n} \Sigma_{i j}^{X} \mathbf{E}\left[\frac{\partial^{2} f}{\partial x_{i} \partial x_{j}}(Z(t))\right] .
$$
An identical computation for the second term completes the proof. \(\square\)

We are now ready to complete the proof of Theorem 6.8. Ideally, we would like the proof to work as follows. First, we define $f(x)=\max _{i \leq n} x_{i}$. We then use Lemma 6.9 to establish that under the assumptions of Theorem 6.8
$$
\frac{d}{d t} \mathbf{E}[f(Z(t))] \geq 0 .
$$
Then the proof is complete, as this evidently implies
$$
\mathbf{E}\left[\max _{i \leq n} X_{i}\right]=\mathbf{E}[f(Z(1))] \geq \mathbf{E}[f(Z(0))]=\mathbf{E}\left[\max _{i \leq n} Y_{i}\right] .
$$
The problem with this idea is that the function $f$ is not twice differentiable, so that we cannot apply Lemma 6.9 directly. We can nonetheless make the proof work by working with a convenient smooth approximation of the function $f$.

Proof (Theorem 6.8). Define for $\beta>0$ the function
$$
f_{\beta}(x)=\frac{1}{\beta} \log \sum_{i=1}^{n} e^{\beta x_{i}} .
$$
Then evidently (cf. Problem 5.2)
$$
\max _{i \leq n} x_{i}=\frac{1}{\beta} \log \left(\max _{i \leq n} e^{\beta x_{i}}\right) \leq f_{\beta}(x) \leq \frac{1}{\beta} \log \left(n \max _{i \leq n} e^{\beta x_{i}}\right)=\max _{i \leq n} x_{i}+\frac{\log n}{\beta} .
$$
Thus $f_{\beta}(x) \rightarrow \max _{i \leq n} x_{i}$ as $\beta \rightarrow \infty$. Moreover,
$$
\frac{\partial f_{\beta}(x)}{\partial x_{i}}=\frac{e^{\beta x_{i}}}{\sum_{j=1}^{n} e^{\beta x_{j}}}=: p_{i}(x), \quad \frac{\partial^{2} f_{\beta}(x)}{\partial x_{i} \partial x_{j}}=\beta\left\{\delta_{i j} p_{i}(x)-p_{i}(x) p_{j}(x)\right\} .
$$
Lemma 6.9 therefore yields
$$
\begin{aligned}
\frac{d}{d t} \mathbf{E}\left[f_{\beta}(Z(t))\right]= & \frac{\beta}{2} \sum_{i=1}^{n}\left(\Sigma_{i i}^{X}-\Sigma_{i i}^{Y}\right) \mathbf{E}\left[p_{i}(Z(t))\left\{1-p_{i}(Z(t))\right\}\right] \\
& -\frac{\beta}{2} \sum_{i \neq j}\left(\Sigma_{i j}^{X}-\Sigma_{i j}^{Y}\right) \mathbf{E}\left[p_{i}(Z(t)) p_{j}(Z(t))\right] .
\end{aligned}
$$
But noting that $1-p_{i}(x)=\sum_{j \neq i} p_{j}(x)$, we can write
$$
\sum_{i=1}^{n} a_{i} p_{i}(x)\left\{1-p_{i}(x)\right\}=\sum_{i \neq j} a_{i} p_{i}(x) p_{j}(x)=\sum_{i \neq j} a_{j} p_{i}(x) p_{j}(x),
$$
where we exchanged the roles of the variables $i$ and $j$. Averaging the two expressions on the right hand side and plugging into the above identity yields
$$
\frac{d}{d t} \mathbf{E}\left[f_{\beta}(Z(t))\right]=\frac{\beta}{4} \sum_{i \neq j}\left\{\mathbf{E}\left|X_{i}-X_{j}\right|^{2}-\mathbf{E}\left|Y_{i}-Y_{j}\right|^{2}\right\} \mathbf{E}\left[p_{i}(Z(t)) p_{j}(Z(t))\right]
$$
using $\mathbf{E}\left|X_{i}-X_{j}\right|^{2}=\Sigma_{i i}^{X}-2 \Sigma_{i j}^{X}+\Sigma_{j j}^{X}$ and $\mathbf{E}\left|Y_{i}-Y_{j}\right|^{2}=\Sigma_{i i}^{Y}-2 \Sigma_{i j}^{Y}+\Sigma_{j j}^{Y}$. It follows immediately from our assumptions that the right hand side of this expression is nonnegative, so that $\mathbf{E}\left[f_{\beta}(Z(t))\right]$ is increasing in $t$. Thus
$$
\mathbf{E}\left[f_{\beta}(X)\right]=\mathbf{E}\left[f_{\beta}(Z(1))\right] \geq \mathbf{E}\left[f_{\beta}(Z(0))\right]=\mathbf{E}\left[f_{\beta}(Y)\right] .
$$
Letting $\beta \rightarrow \infty$ in this expression completes the proof. \(\square\)

The conclusion of the proof of Theorem 6.8 marks the last time in this chapter that we will make explicit use of the Gaussian property of the underlying process. In the rest of this chapter, we will only make use of two facts about Gaussian processes: the validity of Sudakov's inequality (Theorem 6.5), and Gaussian concentration (Theorem 3.25). While both these properties are stronger than the subgaussian property used in the previous chapter, such properties or their variants do continue to hold in many situations where the underlying process is not actually Gaussian. For this reason, while we will concentrate our attention here on the classical setting of Gaussian processes for concreteness, the methods that we are about to develop prove to be very useful in a variety of problems that go far beyond the Gaussian setting.

\section*{Problems}
6.1 (Norm of a random matrix). Let $M$ be an $n \times m$ random matrix such that $M_{i j}$ are independent $N(0,1)$ random variables. In Example 5.10, we used an $\varepsilon$-net argument to show that $\mathbf{E}\|M\| \leq C \sqrt{n+m}$ for some universal constant $C$ (this conclusion holds even in the case where the entries $M_{i j}$ are only subgaussian). The goal of this problem is to obtain some further insight on the norm of a random matrix in the Gaussian case.
\begin{itemize}
\item[a.] The $\varepsilon$-net argument only yields an upper bound $\mathbf{E}\|M\| \leq C \sqrt{n+m}$. It is far from clear, a priori, whether this bound is sharp. Use Sudakov's inequality to show that in the Gaussian case, we have in fact a matching lower bound $\mathbf{E}\|M\| \geq C^{\prime} \sqrt{n+m}$ for some universal constant $C^{\prime}$.
Hint: consider the Gaussian process $X_{v, w}=\langle v, M w\rangle$ on $S^{n-1} \times S^{m-1}$ (where $S^{n-1}$ is the unit sphere in $\mathbb{R}^{n}$ ), and show that the corresponding natural distance satisfies $d\left((v, w),\left(v^{\prime}, w^{\prime}\right)\right) \geq\left\|v-v^{\prime}\right\| \vee\left\|w-w^{\prime}\right\|$.
\end{itemize}
While upper bounds using $\varepsilon$-net arguments or chaining often give sharp results up to universal constants, there is little hope to obtain realistic values of the constants in this manner. If one cares about the best values of the constants, one must typically resort to other techniques. In the Gaussian setting of this problem, we can use the Slepian-Fernique inequality as a replacement for the $\varepsilon$ -net argument to prove the much sharper inequality $\mathbf{E}\|M\| \leq \sqrt{n}+\sqrt{m}$. In fact, it is known from random matrix theory that this result is sharp asymptotically as $n \rightarrow \infty$ with $m \propto n$ (note that this improved estimate does not contradict our earlier bounds as $2^{-1 / 2}\{\sqrt{n}+\sqrt{m}\} \leq \sqrt{n+m} \leq \sqrt{n}+\sqrt{m}$ ).
\begin{itemize}
\item[b.] Let $Z \sim N\left(0, I_{n}\right)$ and $Z^{\prime} \sim N\left(0, I_{m}\right)$ be independent standard Gaussian vectors of dimensions $n$ and $m$, and define for $(v, w) \in S^{n-1} \times S^{m-1}$
$$
X_{v, w}=\langle v, M w\rangle, \quad Y_{v, w}=\langle v, Z\rangle+\left\langle w, Z^{\prime}\right\rangle .
$$
Show that $\mathbf{E}\left|Y_{v, w}-Y_{v^{\prime}, w^{\prime}}\right|^{2} \geq \mathbf{E}\left|X_{v, w}-X_{v^{\prime}, w^{\prime}}\right|^{2}$ for all $v, v^{\prime}, w, w^{\prime}$.
\item[c.] Conclude by the Slepian-Fernique inequality that $\mathbf{E}\|M\| \leq \sqrt{n}+\sqrt{m}$.
\end{itemize}
6.2 (Gordon's inequality and the smallest singular value). The Slepian-Fernique inequality is only one of a family of Gaussian comparison inequalities. There is nothing terribly special about the maximum function-the only important property needed to apply the interpolation Lemma 6.9 is that the second derivatives of the function have the appropriate sign.

In this problem, we will develop another Gaussian comparison inequality due to Gordon. To this end, let $X$ and $Y$ be $n \times m$ matrices with centered and jointly Gaussian (but not necessarily independent) entries. To obtain a comparison, we will assume the following inequalities between the covariances:
$$
\begin{array}{lr}
\mathbf{E}\left[X_{i j} X_{i l}\right] \leq \mathbf{E}\left[Y_{i j} Y_{i l}\right] & \text { for all } i, j, l, \\
\mathbf{E}\left[X_{i j} X_{k l}\right] \geq \mathbf{E}\left[Y_{i j} Y_{k l}\right] & \text { for all } i \neq k \text { and } j, l, \\
\mathbf{E}\left[X_{i j}^{2}\right]=\mathbf{E}\left[Y_{i j}^{2}\right] & \text { for all } i, j .
\end{array}
$$
\begin{itemize}
\item[a.] Show that for all $x \in \mathbb{R}$
$$
\mathbf{P}\left[\min _{i \leq n} \max _{j \leq m} X_{i j} \geq x\right] \geq \mathbf{P}\left[\min _{i \leq n} \max _{j \leq m} Y_{i j} \geq x\right] .
$$
Hint: let $\alpha_{k}: \mathbb{R} \rightarrow[0,1]$ be smooth and decreasing in $x$ such that $\alpha_{k}(x) \rightarrow$ $\mathbf{1}_{x<0}$ as $k \rightarrow \infty$. Apply Lemma 6.9 to $f_{k}(x)=\prod_{i=1}^{n}\left\{1-\prod_{j=1}^{m} \alpha_{k}\left(x_{i j}-x\right)\right\}$.
\item[b.] Conclude that
$$
\mathbf{E}\left[\min _{i \leq n} \max _{j \leq m} X_{i j}\right] \geq \mathbf{E}\left[\min _{i \leq n} \max _{j \leq m} Y_{i j}\right] .
$$
\end{itemize}
Let $M$ be an $n \times m$ random matrix with $n>m$, such that $M_{i j}$ are independent $N(0,1)$ random variables. The minimal and maximal singular values of $M$ are defined as the optimal constants $s_{\text {min }}(M), s_{\text {max }}(M)$ in the inequality
$$
s_{\min }(M)\|x\| \leq\|M x\| \leq s_{\max }(M)\|x\| \quad \text { for all } x \in \mathbb{R}^{m} .
$$
Evidently $s_{\text {max }}(M)=\|M\|$, and thus we obtained a sharp upper bound for $s_{\text {max }}(M)$ using Slepian's inequality in the previous problem. Using Gordon's inequality, we can obtain a sharp lower bound for $s_{\min }(M)$.
\begin{itemize}
\item[c.] Use Gordon's inequality to show that $\mathbf{E}\left[s_{\min }(M)\right] \geq \sqrt{n}-\sqrt{m}$.
Hint: If $Z_{n} \sim N\left(0, I_{n}\right)$ is $n$-dimensional standard normal, it can be verified by tedious explicit computation that $\mathbf{E}\left\|Z_{n}\right\|-\sqrt{n}$ is increasing in $n$.
\end{itemize}
6.3 (Sudakov's inequality and convex geometry). The proof of Sudakov's inequality that we have given is certainly the most intuitive. However, it relies on the Slepian-Fernique inequality, whose proof is based on explicit Gaussian computations. The goal of this problem is to give a completely different proof of Sudakov's inequality using ideas from convex geometry. The fact that Sudakov's inequality can be proved by such drastically different means
suggests that this result is more robust and less closely tied to the precise form of the Gaussian distribution than might appear from the proof using Slepian-Fernique. In any case, the connection between Sudakov's inequality and convex geometry is of significant interest in its own right.

We begin by reducing the problem to a convenient special case. Let $G=$ $\left\{g_{1}, \ldots, g_{n}\right\}$ be independent $N(0,1)$ variables, and define
$$
X_{t}=\sum_{k=1}^{n} g_{k} t_{k}, \quad t \in \mathbb{R}^{n} .
$$
Let $T \subseteq \mathbb{R}^{n}$, and consider the Gaussian process $\left\{X_{t}\right\}_{t \in T}$. The natural distance for this process is simply the Euclidean distance $d(x, y)=\|x-y\|$.
\begin{itemize}
\item[a.] Argue that to prove Theorem 6.5 in full generality, it suffices to consider the special Gaussian processes $\left\{X_{t}\right\}_{t \in T}$ as defined above.
Hint: for any Gaussian process $\left\{Z_{u}\right\}_{u \in U}$ and points $u_{1}, \ldots, u_{n} \in U$, find points $t_{1}, \ldots, t_{n} \in \mathbb{R}^{n}$ such that $\left\{Z_{u_{i}}\right\}_{i \leq n}$ has the same law as $\left\{X_{t_{i}}\right\}_{i \leq n}$.
\item[b.] Argue further that it suffices to consider only convex sets $T \subseteq \mathbb{R}^{n}$.
\item[c.] Show that for any $t_{0} \in T$
$$
\mathbf{E}\left[\sup _{t \in T}\left|X_{t}-X_{t_{0}}\right|\right] \leq 2 \mathbf{E}\left[\sup _{t \in T} X_{t}\right] .
$$
Conclude that it suffices to consider only symmetric convex sets $T \subseteq \mathbb{R}^{n}$.
\end{itemize}
We now take a rather surprising detour by proving an apparently quite different result. Given two convex sets $A$ and $B$ in $\mathbb{R}^{n}$, let $N(B, A)$ be the smallest number of translates of $A$ needed to cover $B$ : that is,
$$
N(B, A):=\min \left\{k: \exists x_{1}, \ldots, x_{k} \in \mathbb{R}^{n} \text { such that } B \subseteq \bigcup_{l=1}^{k}\left\{x_{l}+A\right\}\right\} \text {. }
$$
We are going to prove the following inequality:
$$
\mathbf{P}[G \in A] \geq \frac{2}{3} \quad \text { implies } \quad \sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(B_{2}, \varepsilon A\right)} \leq c
$$
for some universal constant $c$, where $B_{2}=\left\{x \in \mathbb{R}^{n}:\|x\| \leq 1\right\}$ is the Euclidean unit ball and $A$ is any symmetric convex set. The proof of this result is one that we are quite familiar with: we will essentially use the same volume argument as was used in the proof of Lemma 5.13, but we will use the Gaussian measure $\mathbf{P}[G \in A]$ to measure the "volume" of the set $A$ instead of the Lebesgue measure. The main difficulty is that the Gaussian measure, unlike the Lebesgue measure, is not translation-invariant, so we must first understand how to estimate the Gaussian measure of a translate of a set.
\begin{itemize}
\item[d.] Let $A$ be a symmetric set. Show that
$$
\mathbf{P}[G \in x+A] \geq e^{-\|x\|^{2} / 2} \mathbf{P}[G \in A] \quad \text { for all } x \in \mathbb{R}^{n} \text {. }
$$
Hint: write out the probability as a Gaussian integral and use Jensen.
\item[e.] Let $A$ be a symmetric set. Let $x_{1}, \ldots, x_{k} \in B_{2}$ be such that the translates $\left\{x_{i}+\varepsilon A\right\}$ are disjoint. Show that we can estimate
$$
k e^{-1 / 2 \varepsilon^{2}} \mathbf{P}[G \in A] \leq \sum_{i=1}^{k} \mathbf{P}\left[G \in \frac{x_{i}}{\varepsilon}+A\right] \leq 1
$$
\item[f.] Let $A$ be a symmetric convex set. Show that
$$
N(B, 2 A) \leq \max \left\{k: \exists x_{1}, \ldots, x_{k} \in B \text { s.t. }\left\{x_{i}+A\right\}_{i=1, \ldots, k} \text { are disjoint }\right\} \text {. }
$$
Hint: if $\{x+A\} \cap\{z+A\} \neq \varnothing$, then $z \in x+A-A$, and thus $z \in x+2 A$ as $A$ is symmetric and convex (note that $A+A \neq 2 A$ without convexity!)
\item[g.] Conclude that if $A$ is a symmetric convex set and $\mathbf{P}[G \in A] \geq 2 / 3$, then
$$
\sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(B_{2}, \varepsilon A\right)} \leq c
$$
for a universal constant $c$.
\end{itemize}

So far, the supremum of the Gaussian process does not appear. Let us correct this. Let $T$ be a symmetric convex set, and define its polar
$$
T^{\circ}:=\left\{x \in \mathbb{R}^{n}:\langle t, x\rangle \leq 1 \text { for all } t \in T\right\} .
$$
Then evidently
$$
\mathbf{P}\left[G \in a T^{\circ}\right]=\mathbf{P}\left[\sup _{t \in T} X_{t} \leq a\right] \geq 1-\frac{1}{a} \mathbf{E}\left[\sup _{t \in T} X_{t}\right]
$$
\begin{itemize}
\item[] by Markov's inequality. So if we choose $A=3 \mathbf{E}\left[\sup _{t \in T} X_{t}\right] T^{\circ}$, we obtain
$$
\sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(B_{2}, \varepsilon T^{\circ}\right)} \leq 3 c \mathbf{E}\left[\sup _{t \in T} X_{t}\right] .
$$
\end{itemize}
This result is known as the dual Sudakov inequality. The covering number on the right-hand side is not the same one that shows up in the Sudakov inequality: in Theorem 6.5, $N\left(B_{2}, \varepsilon T^{\circ}\right)$ is replaced by $N(T, d, \varepsilon)=N\left(T, \varepsilon B_{2}\right)$. To deduce the Sudakov inequality from the dual Sudakov inequality, we will use a convex duality argument to relate these two covering numbers.
\begin{itemize}
\item[h.] Show that for every $x \in \mathbb{R}^{n}$
$$
\|x\|^{2}=\langle x, x\rangle \leq \sup _{t \in T}\langle t, x\rangle \sup _{t \in T^{\circ}}\langle t, x\rangle .
$$
Hint: note that $x / \sup _{t \in T}\langle t, x\rangle \in T^{\circ}$.
\end{itemize}
\begin{itemize}
\item[i.] Conclude from the previous part that $2 T \cap \frac{\varepsilon^{2}}{2} T^{\circ} \subseteq \varepsilon B_{2}$, and therefore
$$
N\left(T, \varepsilon B_{2}\right) \leq N\left(T, 2 T \cap \frac{\varepsilon^{2}}{2} T^{\circ}\right)=N\left(T, \frac{\varepsilon^{2}}{2} T^{\circ}\right) .
$$
\item[j.] Show that
$$
N\left(T, \varepsilon B_{2}\right) \leq N\left(T, 2 \varepsilon B_{2}\right) N\left(2 \varepsilon B_{2}, \frac{\varepsilon^{2}}{2} T^{\circ}\right) .
$$
Hint: construct a cover of $T$ by translates of $\frac{\varepsilon^{2}}{2} T^{\circ}$ by first covering $T$ by translates of $2 \varepsilon B_{2}$, then covering each of the latter by translates of $\frac{\varepsilon^{2}}{2} T^{\circ}$.
\item[k.] Conclude that
$$
\sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(T, \varepsilon B_{2}\right)} \leq 8 \sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(B_{2}, \varepsilon T^{\circ}\right)},
$$
so that Theorem 6.5 follows from the dual Sudakov inequality.
\end{itemize}

\subsection*{6.2 Chaining in reverse and stationary processes}

In the previous section we made a first step towards proving lower bounds for the suprema of Gaussian processes: we showed how one can make precise the intuition that well-separated points behave like independent variables. This allows us to obtain a lower bound in terms of the covering number at a single scale. However, in the upper bound we obtained by chaining, we necessarily must deal with infinitely many scales in order to eliminate the remainder term in the chaining method. In order to close the gap between our upper and lower bounds, our second challenge is therefore to show how to obtain a multiscale lower bound. We will presently show how this can be done.

Let us recall the basic step in the chaining method: if $\operatorname{diam}(T) \leq \varepsilon$ and if $N \subseteq T$ is an $\varepsilon / 2$-net, then we have for some universal constant $c_{1}$
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c_{1} \varepsilon \sqrt{\log |N|}+\mathbf{E}\left[\sup _{t \in T}\left\{X_{t}-X_{\pi(t)}\right\}\right] .
$$
This yields the contribution at a single scale $\varepsilon$, plus a remainder term. By iterating this bound, we can eliminate the remainder term and obtain a sum at infinitely many scales. To obtain a matching lower bound, we would like to mimick this procedure in the reverse direction. In order to do this, we would like to have an inequality of the following form: if $N \subseteq T$ is an $\varepsilon$-packing, then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c_{2} \varepsilon \sqrt{\log |N|}+\text { a remainder term }
$$
for some universal constant $c_{2}$. In the absence of the remainder term, this is precisely Sudakov's inequality proved in the previous section. However, without the remainder term, our lower bound necessarily terminates at a
single scale. On the other hand, if we could prove an improvement of Sudakov's inequality that includes a remainder term (hopefully of a similar form to the one that appears in the chaining upper bound), then it becomes possible to iterate this inequality to obtain a multiscale lower bound. In essence, our aim is to develop an improved version of Sudakov's inequality that will allow us to run the chaining argument in reverse! This is the idea of the following result.

Theorem 6.11 (Super-Sudakov). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process and let $N$ be an $\varepsilon$-packing of $(T, d)$. Then we can estimate
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \varepsilon \sqrt{\log |N|}+\min _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right],
$$
where $c$ and $\alpha<\frac{1}{2}$ are universal constants and $B(s, \varepsilon):=\{t \in T: d(t, s) \leq \varepsilon\}$.
The geometry of Theorem 6.11 is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-169.jpg?height=377&width=349&top_left_y=871&top_left_x=576)
The set $T$ (large circle) is packed with points at distance $\varepsilon$; around each point in the packing, we consider the set of parameters in a ball with radius $\alpha \varepsilon$ (small circles). The supremum of the process over the entire set is estimated from below by the lower bound obtained by applying Sudakov's inequality to the $\varepsilon$-packing, plus a remainder term which corresponds to the smallest expected supremum of the process over one of the disjoint balls.

The proof of Theorem 6.11 is not difficult. It will be deduced directly from Sudakov's inequality, together with the following basic consequence of the Gaussian concentration principle (Theorem 3.25).

Lemma 6.12 (Concentration of suprema). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process. Then $\sup _{t \in T} X_{t}$ is $\sup _{t \in T} \operatorname{Var}\left[X_{t}\right]$-subgaussian.

Proof. By separability, we can approximate the supremum over $T$ by the supremum over a finite set (cf. the proof of Theorem 5.24). It therefore suffices to prove the result for the maximum $\max _{i \leq n} X_{i}$ of an $n$-dimensional Gaussian vector $X \sim N(0, \Sigma)$. It is convenient to write $X=\Sigma^{1 / 2} Z$ for $Z \in N(0, I)$. It then follows from Theorem 3.25 that $\max _{i \leq n} X_{i}$ is $\|\nabla f\|_{\infty}^{2}$-subgaussian, where we have defined the function $f(z):=\max _{i \leq n}\left(\Sigma^{1 / 2} z\right)_{i}$. Note that
$$
\frac{\partial f}{\partial z_{i}}(z)=\sum_{j=1}^{n} \mathbf{1}_{j=i^{*}(z)} \Sigma_{j i}^{1 / 2}=\Sigma_{i^{*}(z) i}^{1 / 2},
$$
where we defined $i^{*}(z):=\arg \max _{i \leq n}\left(\Sigma^{1 / 2} z\right)_{i}$. Thus
$$
\|\nabla f(z)\|^{2}=\sum_{i=1}^{n} \Sigma_{i^{*}(z) i}^{1 / 2} \Sigma_{i i^{*}(z)}^{1 / 2}=\Sigma_{i^{*}(z) i^{*}(z)} \leq \max _{i \leq n} \Sigma_{i i} .
$$
As $\Sigma_{i i}=\operatorname{Var}\left[X_{i}\right]$, the result follows immediately. \(\square\)

We now complete the proof of Theorem 6.11.
Proof (Theorem 6.11). We can evidently estimate
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] & \geq \mathbf{E}\left[\max _{s \in N} \sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right] \\
& =\mathbf{E}\left[\max _{s \in N}\left\{X_{s}+\mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right]+Y_{s}\right\}\right] \\
& \geq \mathbf{E}\left[\max _{s \in N} X_{s}\right]+\min _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right]-\mathbf{E}\left[\max _{s \in N}\left\{-Y_{s}\right\}\right],
\end{aligned}
$$
where we defined
$$
Y_{s}=\sup _{t \in B(s, \alpha \varepsilon)}\left\{X_{t}-X_{s}\right\}-\mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)}\left\{X_{t}-X_{s}\right\}\right] .
$$
By Lemma 6.12, $Y_{s}$ is $\alpha^{2} \varepsilon^{2}$-subgaussian for all $s \in N$. Thus we obtain, bounding the first term using Theorem 6.5 and the last term using Lemma 5.1,
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq\{c-\alpha \sqrt{2}\} \varepsilon \sqrt{\log |N|}+\min _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right]
$$
for some universal constant $c$. Choosing $\alpha=c / 2 \sqrt{2}$ completes the proof. \(\square\)

Let us compare the lower bound of Theorem 6.11 to the chaining upper bound. An immediate difference between the two bounds is that the former is stated in terms of an $\varepsilon$-packing, while the latter is in terms of an $\varepsilon$-net. This will be taken care of using the duality between covering and packing, however, so that this difference is not a major concern at this stage. A more pressing concern is the minimum in the bound of Theorem 6.11. To emphasize this issue, let us reformulate the chaining upper bound to bring out the similarity between the two bounds: if $\operatorname{diam}(T) \leq \varepsilon$ and $N \subseteq T$ is an $\alpha \varepsilon$-net, then
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] & \leq c_{1} \varepsilon \sqrt{\log |N|}+\mathbf{E}\left[\max _{s \in N} \sup _{t \in B(s, \alpha \varepsilon)}\left\{X_{t}-X_{s}\right\}\right] \\
& \leq c_{1}^{\prime} \varepsilon \sqrt{\log |N|}+\max _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right] .
\end{aligned}
$$

The first inequality follows trivially from the chaining upper bound as stated at the beginning of this section, while the second bound is readily obtained by using Gaussian concentration as in the proof of Theorem 6.11. In contrast, the bound of Theorem 6.11 states that if $N$ is an $\varepsilon$-packing, then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \varepsilon \sqrt{\log |N|}+\min _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right] .
$$
When phrased in this manner, the two bounds appear to be very similar, with one crucial difference: in the chaining upper bound, the remainder term is the largest expected supremum of the Gaussian process over a ball centered at one of the points in $N$, while the remainder term in Theorem 6.11 is the smallest expected supremum over such a ball. There is no reason why the supremum of the Gaussian process over two balls of the same radius should be of the same order: in general, the remainder terms in our upper and lower bounds can be of a very different order of magnitude. The major remaining question, to be addressed in the next section, is how to overcome this problem.

For the time being, however, we would like to illustrate the idea of chaining in reverse without having to cope with the complications arising from the above problem. To this end, we will investigate in the remainder of this section a special class of Gaussian processes for which this problem does not arise.

Definition 6.13 (Stationary Gaussian process). The Gaussian process $\left\{X_{t}\right\}_{t \in T}$ is called stationary if there exists a group $G$ acting on $T$ such that
1. $d(g(t), g(s))=d(t, s)$ for all $t, s \in T, g \in G$ (translation invariance).
2. For every $t, s \in T$, there exists $g \in G$ such that $t=g(s)$ (transitivity).

Of course, the key point of this definition is that for a stationary Gaussian process all balls are created equal: indeed, we have equality in distribution
$$
\left\{X_{t}-X_{s}: t \in B(s, \varepsilon)\right\} \stackrel{\mathrm{d}}{=}\left\{X_{t}-X_{s^{\prime}}: t \in B\left(s^{\prime}, \varepsilon\right)\right\} \quad \text { for all } s, s^{\prime} \in T \text {. }
$$
To see this, recall that the law of the increments of a Gaussian process is entirely determined by the natural metric $d$, and note that if $g \in G$ is such that $s^{\prime}=g(s)$, then $g$ maps $B(s, \varepsilon)$ isometrically onto $B\left(s^{\prime}, \varepsilon\right)$. Thus
$$
\max _{s \in T} \mathbf{E}\left[\sup _{t \in B(s, \varepsilon)} X_{t}\right]=\min _{s \in T} \mathbf{E}\left[\sup _{t \in B(s, \varepsilon)} X_{t}\right],
$$
so our upper and lower bounds are of the same order in this case.
Example 6.14 (Brownian motion). Let $\left\{B_{t}\right\}_{t \in \mathbb{R}}$ be two-sided Brownian motion (that is, $B_{t}=B_{t}^{\prime}$ for $t \geq 0$ and $B_{t}=B_{-t}^{\prime \prime}$ for $t<0$, where $\left\{B_{t}^{\prime}\right\}_{t \geq 0}$ and $\left\{B_{t}^{\prime \prime}\right\}_{t \geq 0}$ are independent standard Brownian motions). We can view the index set $\mathbb{R}$ itself as a group $G=(\mathbb{R},+)$ under addition. It is now easily seen that Brownian motion is a stationary Gaussian process: transitivity is obvious, while translation invariance can be read off from $d(t, s)=\sqrt{|t-s|}$.

Example 6.15 (Random Fourier series). A classical application of stationary Gaussian processes is to develop an understanding of Fourier series with random coefficients. Let $g_{k}$ and $g_{k}^{\prime}$ be i.i.d. $N(0,1)$ random variables, and let $c_{k}$ be coefficients such that $\sum_{k} c_{k}^{2}<\infty$. Define for $t \in S^{1}=[0,2 \pi[$ the process
$$
X_{t}=\sum_{k=0}^{\infty} c_{k}\left\{g_{k} \sin k t+g_{k}^{\prime} \cos k t\right\} .
$$
Then $\left\{X_{t}\right\}_{t \in S^{1}}$ is a stationary Gaussian process for the group of rotations of the circle $S^{1}$. Indeed, transitivity is obvious, and is it not difficult to compute $d(t, s)^{2}=2 \sum_{k} c_{k}^{2}\{1-\cos (k(t-s))\}$ which is evidently translation-invariant.

Under the stationarity assumption, we have seen that the upper bound we have used in a single iteration of the chaining argument is matched by an essentially equivalent lower bound. Therefore, in this setting, we expect that the chaining bound obtained in the previous chapter is tight. To prove this, little remains but to run the chaining argument in reverse.

Theorem 6.16 (Fernique). Let $\left\{X_{t}\right\}_{t \in T}$ be a stationary separable Gaussian process. Then we can estimate for some universal constants $c_{1}, c_{2}$
$$
c_{1} \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c_{2} \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon .
$$
Proof. As the Gaussian process is stationary, all balls behave in the same way. Thus we will lighten our notation by defining $B(\varepsilon)=B\left(t_{0}, \varepsilon\right)$ for some fixed by arbitrary point $t_{0} \in T$. This will play the role of our "representative ball".

Let us begin by applying Theorem 6.11 at the scale $\alpha^{n}$. Choose $N_{n}$ to be a maximal $\alpha^{n+2}$-packing of the ball $B\left(\alpha^{n+1}\right)$. Then we have
$$
\bigcup_{s \in N_{n}} B\left(s, \alpha^{n+3}\right) \subseteq B\left(\alpha^{n}\right),
$$
as $d\left(t_{0}, t\right) \leq d\left(t_{0}, s\right)+d(s, t) \leq \alpha^{n+1}+\alpha^{n+3} \leq \alpha^{n}$ for every $s \in N_{n}$ and $t \in B\left(s, \alpha^{n+3}\right)$. This situation is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-172.jpg?height=445&width=445&top_left_y=1640&top_left_x=527)

By the maximality of the packing $N_{n}$, the duality between packing and covering numbers yields $\left|N_{n}\right| \geq N\left(B\left(\alpha^{n+1}\right), d, \alpha^{n+2}\right)$. Thus Theorem 6.11 yields
$$
\mathbf{E}\left[\sup _{t \in B\left(\alpha^{n}\right)} X_{t}\right] \geq c \alpha^{n+2} \sqrt{\log N\left(B\left(\alpha^{n+1}\right), d, \alpha^{n+2}\right)}+\mathbf{E}\left[\sup _{t \in B\left(\alpha^{n+3}\right)} X_{t}\right],
$$
where we have used stationarity and $B\left(s, \alpha^{n+3}\right) \subset B\left(\alpha^{n}\right)$ to conclude that
$$
\min _{s \in N_{n}} \mathbf{E}\left[\sup _{t \in B\left(\alpha^{n}\right) \cap B\left(s, \alpha^{n+3}\right)} X_{t}\right]=\mathbf{E}\left[\sup _{t \in B\left(\alpha^{n+3}\right)} X_{t}\right] .
$$
(the term on the left being the one that arises in Theorem 6.11).
We now iterate this bound. Let $k_{0}$ be the largest integer such that $\alpha^{k_{0}} \geq$ $\operatorname{diam}(T)$. If we start the iteration at any $n \leq k_{0}$, then we obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \sum_{k \geq 0} \alpha^{n+3 k+2} \sqrt{\log N\left(B\left(\alpha^{n+3 k+1}\right), d, \alpha^{n+3 k+2}\right)} .
$$
This completes the core part of the proof of Theorem 6.16: we have obtained a multiscale lower bound on the supremum of the Gaussian process by "chaining in reverse". However, at first sight the lower bound looks a little different than the upper bound of Theorem 5.24. The difference proves to be cosmetic, and we will presently "fix" the discrepancy between the two bounds.

First, note that the terms in the above sum "skip" from scale $\alpha^{k}$ to $\alpha^{k+3}$, rather than summing over all $k \in \mathbb{Z}$. As the starting point $n$ is arbitrary, however, we can fix this by averaging over $n=k_{0}, k_{0}-1, k_{0}-2$. This yields
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \frac{c}{3} \sum_{k \in \mathbb{Z}} \alpha^{k+1} \sqrt{\log N\left(B\left(\alpha^{k}\right), d, \alpha^{k+1}\right)} .
$$
The remaining problem with this lower bound is that it contains covering numbers of the form $N\left(B\left(\alpha^{k}\right), d, \alpha^{k+1}\right)$, while our upper bound is phrased in terms of covering numbers of the entire set $N\left(T, d, \alpha^{k+1}\right)$. To fix this, let us do some covering number gymnastics. Suppose we can cover $T$ by $m$ balls of radius $\alpha^{k}$, and that each ball of radius $\alpha^{k}$ can be covered by $m^{\prime}$ balls of radius $\alpha^{k+1}$. Then clearly $T$ can be covered by $m m^{\prime}$ balls of radius $\alpha^{k+1}$. We can choose $m=N\left(T, d, \alpha^{k}\right)$ and $m^{\prime}=N\left(B\left(\alpha^{k}\right), d, \alpha^{k+1}\right)$ (using stationarity to argue that the covering number of any ball $B\left(s, \alpha^{k}\right)$ is equal to that of our representative ball $B\left(\alpha^{k}\right)$ ). A moment's reflection will show that we proved
$$
N\left(T, d, \alpha^{k+1}\right) \leq N\left(T, d, \alpha^{k}\right) N\left(B\left(\alpha^{k}\right), d, \alpha^{k+1}\right) .
$$
This sort of reasoning is useful in many problems involving covering numbers. In the present setting, plugging this identity into the above bound yields
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] & \geq \frac{c}{3} \sum_{k \in \mathbb{Z}} \alpha^{k+1} \sqrt{\log N\left(T, d, \alpha^{k+1}\right)}-\frac{c}{3} \sum_{k \in \mathbb{Z}} \alpha^{k+1} \sqrt{\log N\left(T, d, \alpha^{k}\right)} \\
& =\frac{c(1-\alpha)}{3} \sum_{k \in \mathbb{Z}} \alpha^{k+1} \sqrt{\log N\left(T, d, \alpha^{k+1}\right)} \\
& \geq c^{\prime} \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
\end{aligned}
$$
for some universal constant $c^{\prime}$, where we estimated the sum by an integral in the usual manner (cf. Problem 5.9). Note that in order to prove that the two terms in the first inequality are of the same order, we used the fact that the sum runs over all $k \in \mathbb{Z}$ and not just over multiples of three. This minor annoyance in the proof therefore does serve a purpose.

We have now proved the lower bound. The corresponding upper bound follows immediately from the previous chapter (Corollary 5.25). \(\square\)

\section*{Problems}
6.4 (An alternative proof of super-Sudakov). We deduced the super-Sudakov inequality from the ordinary Sudakov inequality together with Gaussian concentration. It is also possible, however, to obtain Theorem 6.11 directly from the Slepian-Fernique inequality by modifying the proof of the Sudakov inequality. The advantage of this is that it yields somewhat sharper constants. The aim of this problem is to develop this alternative proof.

For simplicity, let $\left\{X_{t}\right\}_{t \in T}$ be a Gaussian process on a finite index set $T$ (the extension to the case of a separable Gaussian process follows readily as in the proof of Theorem 5.24). Let $N$ be an $\varepsilon$-packing of $(T, d)$.
\begin{itemize}
\item[a.] For every $s \in N$, let $T_{s}:=\left\{t \in T: d(t, s) \leq \frac{1}{4} \varepsilon\right\}$ and
$$
Z_{t}=X_{t}^{(s)}-X_{s}^{(s)}+\frac{1}{4} \varepsilon g_{s} \quad \text { for } t \in T_{s}, s \in N,
$$
where $\left\{X_{t}^{(s)}\right\}_{t \in T}$ are independent copies of $\left\{X_{t}\right\}_{t \in T}$ and $g_{s}$ are independent $N(0,1)$ random variables for $s \in N$. Show that we have
$$
\mathbf{E}\left|X_{t}-X_{t^{\prime}}\right|^{2} \geq \mathbf{E}\left|Z_{t}-Z_{t^{\prime}}\right|^{2} \quad \text { for all } t, t^{\prime} \in \bigcup_{s \in N} T_{s} .
$$
\item[b.] Conclude from Theorem 6.8 that
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \mathbf{E}\left[\max _{s \in N}\left\{\frac{\varepsilon}{4} g_{s}+\sup _{t \in T_{s}}\left\{X_{t}^{(s)}-X_{s}^{(s)}\right\}\right\}\right] .
$$
\item[c.] Use Jensen's inequality conditionally on $\left\{g_{s}\right\}_{s \in N}$ to conclude that
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \frac{\varepsilon}{4} \mathbf{E}\left[\max _{s \in N} g_{s}\right]+\min _{s \in N} \mathbf{E}\left[\sup _{t \in T_{s}} X_{t}\right],
$$
and conclude that Theorem 6.11 holds for $\alpha=\frac{1}{4}$.
\end{itemize}
6.5 (Rectangles). Consider the Gaussian process $\left\{X_{t}\right\}_{t \in\{-1,1\}^{n}}$ of the form
$$
X_{t}=\sum_{k=1}^{n} g_{k} t_{k} a_{k},
$$
where $a_{1}>\cdots>a_{n}>0$ are given constants and $g_{1}, \ldots, g_{n}$ are i.i.d. $N(0,1)$. Such a process is called a rectangle (as the index set $\left(\{-1,1\}^{n}, d\right)$ has the same geometry as the corners of a rectangle in $\left(\mathbb{R}^{n},\|\cdot\|\right)$ ).
\begin{itemize}
\item[a.] Show that
$$
\mathbf{E}\left[\sup _{t \in\{-1,1\}^{n}} X_{t}\right]=\sqrt{\frac{2}{\pi}} \sum_{k=1}^{n} a_{k} .
$$
\item[b.] Argue that $\left\{X_{t}\right\}_{t \in\{-1,1\}^{n}}$ is a stationary Gaussian process, so that
$$
\int_{0}^{\infty} \sqrt{\log N\left(\{-1,1\}^{n}, d, \varepsilon\right)} d \varepsilon \asymp \sum_{k=1}^{n} a_{k} .
$$
\item[c.] Attempt to verify this conclusion by estimating covering numbers and computing the entropy integral directly. (This is surprisingly hard!)
\item[d.] Let $a_{k}=1 / k$. Show that for every $n \geq 1$
$$
\sup _{\varepsilon>0} \varepsilon \sqrt{\log N\left(\{-1,1\}^{n}, d, \varepsilon\right)} \leq c \quad \text { and } \quad \sum_{k=1}^{n} a_{k} \gtrsim \log n
$$
for some universal constant $c$. Therefore, while the chaining bound of Theorem 5.24 is sharp, Sudakov's inequality is far from sharp in this example.
\end{itemize}
6.6 (A nonstationary process). Consider the Gaussian process $\left\{X_{n}\right\}_{n \in \mathbb{N}}$
$$
X_{n}=\frac{g_{n}}{\sqrt{1+\log n}},
$$
where $\left\{g_{n}\right\}_{n \in \mathbb{N}}$ are i.i.d. $N(0,1)$. This process is most definitely not stationary.
\begin{itemize}
\item[a.] Show that
$$
\mathbf{E}\left[\sup _{n \in \mathbb{N}} X_{n}\right]<\infty .
$$
\item[b.] Show that
$$
\int_{0}^{\infty} \sqrt{\log N(\mathbb{N}, d, \varepsilon)} d \varepsilon=\infty,
$$
so the conclusion of Theorem 6.16 can indeed fail in the nonstationary case.
\end{itemize}
\begin{itemize}
\item[c.] To gain some insight into the problem, compute the quantity
$$
\mathbf{E}\left[\sup _{d(n, m) \leq \varepsilon} X_{n}\right]
$$
for different $m \in \mathbb{N}$. Conclude that while one needs $N(\mathbb{N}, d, \varepsilon)$ balls of radius $\varepsilon$ to cover $\mathbb{N}$ (and $N(\mathbb{N}, d, \varepsilon) \uparrow \infty$ as $\varepsilon \downarrow 0$ ), the expected supremum of the Gaussian process over all but one of these balls vanishes. Thus the remainder terms in our chaining upper and lower bounds are not comparable (in fact, in this case it is clearly the upper bound that is inefficient).
\end{itemize}
6.7 (An improved chaining argument). Let $\left\{X_{t}\right\}_{t \in T}$ be a (nonstationary) Gaussian process. In order to compare the super-Sudakov inequality to the chaining upper bound, we used Gaussian concentration to reformulate the upper bound as follows: if $\operatorname{diam}(T) \leq \varepsilon$ and $N \subseteq T$ is an $\alpha \varepsilon$-net, then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c \varepsilon \sqrt{\log |N|}+\max _{s \in N} \mathbf{E}\left[\sup _{t \in B(s, \alpha \varepsilon)} X_{t}\right] .
$$
The goal of this problem is to note that chaining using this improved inequality will in fact yield a slightly improved version of Corollary 5.25:
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c_{1} \sup _{t \in T} \int_{0}^{\infty} \sqrt{\log N\left(B\left(t, c_{2} \varepsilon\right), d, \varepsilon\right)} d \varepsilon
$$
for universal constants $c_{1}, c_{2}>1$.
\begin{itemize}
\item[a.] Prove the above inequality.
\item[b.] Find an example where this inequality is sharp, but Corollary 5.25 is not.
Hint: let $\mathbb{T}$ be a (not necessarily regular) finite rooted tree with root $t_{0} \in \mathbb{T}$ and leaves $T \subseteq \mathbb{T}$. Assume that all leaves have the same depth $n$. For every leaf $t \in T$, denote by $\pi_{0}(t), \pi_{1}(t), \ldots, \pi_{n}(t)$ the unique path in the tree from the root $\pi_{0}(t)=t_{0}$ to the leaf $\pi_{n}(t)=t$. Attach to each vertex $s \in \mathbb{T}$ an i.i.d. $N(0,1)$ random variable $\xi_{s}$, and define $\left\{X_{t}\right\}_{t \in T}$ as $X_{t}=\sum_{k=0}^{n} \beta^{k} \xi_{\pi_{k}(t)}$. Choose $\beta<1$ and an irregular tree $\mathbb{T}$ carefully to construct the example.
\item[c.] Find an example where also the present inequality is not sharp.
Hint: consider Problem 6.6.
\end{itemize}

\subsection*{6.3 The majorizing measure theorem}

In the previous section we developed the machinery needed to run the chaining argument in reverse. However, our upper bound involved a maximum over the expected supremum of different balls, while our lower bound involved a minimum over the expected supremum of different balls. In the stationary case,
these quantities are of the same order and we were able to run the chaining argument to its completion. In the general case, however, the supremum over different balls of the same radius can be of a very different order of magnitude, and thus our upper and lower bounds do not match. To close this gap, it will be essential to take the inhomogeneity of the process into account.

In this section, we will develop our most efficient incarnation of the chaining method that achieves precisely this goal. There are two problems to be overcome. First, we must understand how to obtain matching upper and lower bounds at the level of a single iteration of the chaining argument. This will prove to be surprisingly straightforward: we have already encountered most of the ideas in the previous section, and it remains to note that they can be implemented more efficiently. Next, we must understand how to iterate these inequalities so that we ultimately obtain matching upper and lower bounds. This will prove to be the most clever part of the argument, and we will see that we must organize the chaining argument carefully in order to retain the duality between packing and covering at different scales. The payoff, however, will be a remarkable achievement: a complete understanding of the expected supremum of a Gaussian process in terms of chaining! With that accomplishment to look forward to, let us proceed to making it happen.

Our first step is a seemingly innocuous observation. In the super-Sudakov inequality of Theorem 6.11, we could choose $N$ to be any $\varepsilon$-packing. If we did not have the remainder term, then the best possible bound would be obtained by choosing a maximal packing, as we did in the Sudakov inequality of Theorem 6.5. However, in the super-Sudakov inequality, this is not necessarily the best idea: if we increase the size of the packing, then evidently the size of the remainder term will decrease, and thus we could "miss" important parts of the index set that will arise in a later iteration of the chaining argument. By resisting the temptation to be greedy, we obtain an immediate improvement of the super-Sudakov inequality without any additional effort.

Corollary 6.17 (Super-Sudakov improved). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process and let $N=\left\{t_{1}, \ldots, t_{r}\right\}$ be an $\varepsilon$-packing of $(T, d)$. Then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \min _{\sigma} \max _{k \leq r}\left\{c \varepsilon \sqrt{\log \sigma(k)}+\mathbf{E}\left[\sup _{t \in B\left(t_{k}, \alpha \varepsilon\right)} X_{t}\right]\right\} .
$$
where the minimum is over all permutations $\sigma$ of $\{1, \ldots, r\}$.
While we have phrased this result as a minimum over permutations for aesthetic reasons, note that it is clear what is the optimal permutation: it is given by $\sigma\left(k_{i}\right)=i$ if we rank the remainder terms in decreasing order
$$
\mathbf{E}\left[\sup _{t \in B\left(t_{k_{1}}, \alpha \varepsilon\right)} X_{t}\right] \geq \mathbf{E}\left[\sup _{t \in B\left(t_{k_{2}}, \alpha \varepsilon\right)} X_{t}\right] \geq \cdots \geq \mathbf{E}\left[\sup _{t \in B\left(t_{k_{r}}, \alpha \varepsilon\right)} X_{t}\right] .
$$
Thus the permutation $\sigma$ captures precisely the inhomogeneity of the process: "fatter" balls $B\left(t_{k}, \alpha \varepsilon\right)$ end up with smaller labels $\sigma(k)$.

Proof. Sort the packing $N=\left\{t_{k_{1}}, \ldots, t_{k_{r}}\right\}$ as indicated above. If we apply Theorem 6.11 to the smaller packing $\left\{t_{k_{1}}, \ldots, t_{k_{\ell}}\right\}$ only, we evidently obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \varepsilon \sqrt{\log \ell}+\mathbf{E}\left[\sup _{t \in B\left(t_{k_{\ell}}, \alpha \varepsilon\right)} X_{t}\right] \text { for any } \ell \leq r \text {. }
$$
The result follows immediately by optimizing this bound over $\ell$. \(\square\)

It might be unclear at this point that we have made significant progress. Indeed, while we now capture the inhomogeneity of the Gaussian process in the lower bound, we have essentially just rearranged our previous lower bound without making any fundamental improvement. In particular, we are still far removed from our chaining upper bound. However, now that we have reformulated our lower bound in this illuminating manner, it will quickly become clear that it is in fact the upper bound that is inefficient and fails to capture the inhomogeneity of the process. We will presently correct this.

Proposition 6.18 (Super-chaining). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process. If $\operatorname{diam}(T) \leq \varepsilon$ and $\left\{A_{1}, \ldots, A_{r}\right\}$ is a partition of $T$, then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \min _{\sigma} \max _{k \leq r}\left\{3 \varepsilon\{1+\sqrt{\log \sigma(k)}\}+\mathbf{E}\left[\sup _{t \in A_{k}} X_{t}\right]\right\} .
$$

The improved upper bound of Proposition 6.18 captures the inhomogeneity of the Gaussian process in a completely analogous manner to the lower bound of Corollary 6.17. To prove this result, we must eliminate the inefficiency in the proof of our previous upper bound. Somewhat surprisingly, it turns out that this inefficiency arises in the very first result we proved about maxima of random variables: Lemma 5.1. The following apparently minor improvement, which is proved using a simple union bound, yields precisely what we need.

Lemma 6.19. Let $Z_{1}, \ldots, Z_{n}$ be $\sigma^{2}$-subgaussian random variables. Then
$$
\mathbf{E}\left[\max _{k \leq n}\left\{Z_{k}-\mathbf{E}\left[Z_{k}\right]-2 \sigma \sqrt{\log k}\right\}\right] \leq 3 \sigma .
$$
Proof. We can assume without loss of generality that $\mathbf{E}\left[Z_{k}\right]=0$ for all $k$. Using a union bound and the subgaussian property, we evidently have
$$
\begin{aligned}
\mathbf{P}\left[\max _{k \leq n}\left\{Z_{k}-2 \sigma \sqrt{\log k}\right\} \geq t\right] & \leq \sum_{k=1}^{n} \mathbf{P}\left[Z_{k} \geq 2 \sigma \sqrt{\log k}+t\right] \\
& \leq \sum_{k=1}^{n} e^{-(2 \sigma \sqrt{\log k}+t)^{2} / 2 \sigma^{2}} \leq e^{-t^{2} / 2 \sigma^{2}} \sum_{k=1}^{n} \frac{1}{k^{2}} .
\end{aligned}
$$
We therefore estimate
$$
\mathbf{E}\left[\max _{k \leq n}\left\{Z_{k}-2 \sigma \sqrt{\log k}\right\}\right] \leq \int_{0}^{\infty} e^{-t^{2} / 2 \sigma^{2}} d t \sum_{k=1}^{\infty} \frac{1}{k^{2}}=\frac{\pi^{5 / 2}}{6 \sqrt{2}} \sigma .
$$
For simplicity we estimate the ugly constant $\pi^{5 / 2} / 6 \sqrt{2} \approx 2.06$ by 3. \(\square\)

We can now complete the proof of Proposition 6.18.
Proof (Proposition 6.18). Fix any $t_{0} \in T$. As $\mathbf{E}\left[X_{t_{0}}\right]=0$, we can estimate
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] & =\mathbf{E}\left[\max _{k \leq r} \sup _{t \in A_{k}}\left\{X_{t}-X_{t_{0}}\right\}\right] \\
& =\mathbf{E}\left[\max _{k \leq r}\left\{2 \varepsilon \sqrt{\log k}+\mathbf{E}\left[\sup _{t \in A_{k}} X_{t}\right]+\left\{Y_{k}-2 \varepsilon \sqrt{\log k}\right\}\right\}\right],
\end{aligned}
$$
where we have defined
$$
Y_{k}=\sup _{t \in A_{k}}\left\{X_{t}-X_{t_{0}}\right\}-\mathbf{E}\left[\sup _{t \in A_{k}}\left\{X_{t}-X_{t_{0}}\right\}\right] .
$$
As $d\left(t, t_{0}\right) \leq \operatorname{diam}(T) \leq \varepsilon$, the random variables $Y_{k}$ are $\varepsilon^{2}$-subgaussian by Lemma 6.12. Thus Lemma 6.19 immediately yields
$$
\mathbf{E}\left[\max _{k \leq r}\left\{Y_{k}-2 \varepsilon \sqrt{\log k}\right\}\right] \leq 3 \varepsilon,
$$
and thus we obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \max _{k \leq r}\left\{3 \varepsilon\{1+\sqrt{\log k}\}+\mathbf{E}\left[\sup _{t \in A_{k}} X_{t}\right]\right\} .
$$
But note that this result holds for any ordering of $\left\{A_{1}, \ldots, A_{r}\right\}$. Replacing $A_{i}$ by $A_{\sigma^{-1}(i)}$ and optimizing over permutations $\sigma$ concludes the proof. \(\square\)

Up to the duality between packing and covering, we have now essentially obtained matching upper and lower bounds in Corollary 6.17 and Proposition 6.18 for a single iteration of the chaining argument. We have therefore finally reached a point at which it should no longer appear to be a major miracle that we can obtain matching upper and lower bounds on the supremum of a Gaussian process. However, these bounds will be necessarily more sophisticated than in Theorem 5.24, as we must now explicitly keep track of the inhomogeneity of the process in each iteration of the chaining argument. In particular, it is no longer enough just to choose any sequence of coverings of the index set $T$ at different scales: we must sort each of the covers in accordance with the permutations $\sigma$ in Corollary 6.17, which should be thought of as ranking the elements of the cover in order of decreasing "fatness". This requires some amount of bookkeeping, which can be done in different ways. The device that we will choose for this purpose, given in the following definition, is designed to be as close as possible to the statement of Proposition 6.18.

Recall that an increasing sequence of partitions $\left\{\mathcal{A}_{n}\right\}_{n \in \mathbb{Z}}$ is a family of partitions $\mathcal{A}_{n}$ such that every $B \in \mathcal{A}_{n+1}$ is contained in some set $A \in \mathcal{A}_{n}$. The set of children of a set $A \in \mathcal{A}_{n}$ is denoted $c(A):=\left\{B \in \mathcal{A}_{n+1}: B \subseteq A\right\}$. For any $t \in T$, we denote by $A_{n}(t)$ the unique set $A \in \mathcal{A}_{n}$ that contains $t$.

Definition 6.20 (Labelled net). A pair ( $\mathcal{A}, \ell$ ) is called a labelled net if
\begin{itemize}
\item[1.] $\mathcal{A}=\left\{\mathcal{A}_{n}\right\}_{n \in \mathbb{Z}}$ is an increasing sequence of partitions of $T$.
\item[2.] $\operatorname{diam}(A) \leq 2 \alpha^{n}$ for every $A \in \mathcal{A}_{n}, n \in \mathbb{Z}$.
\item[3.] $\ell: \mathcal{A} \rightarrow \mathbb{N}$ satisfies $\{\ell(B): B \in c(A)\}=\{1, \ldots,|c(A)|\}$ for all $A \in \mathcal{A}$.
\end{itemize}

That is, a labelled net is an increasing family of partitions $\mathcal{A}$, together with a labeling $\ell$ that defines an ordering among all elements of each partition that share the same parent. Such a construction is illustrated in the following figure.
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-180.jpg?height=202&width=785&top_left_y=583&top_left_x=349)
Each horizontal interval represents a partition of $T$, and the numbers indicate an assignment of labels to each partition element. The dotted lines indicate the children of each partition element. Note that each $t \in T$ defines a vertical slice through this picture. Listing the labels one encounters along this slice from top to bottom gives the sequence $\ell\left(A_{k_{0}}(t)\right), \ell\left(A_{k_{0}+1}(t)\right), \ldots$

We are now ready to state a form of the ultimate chaining bound for Gaussian processes due to Talagrand.

Theorem 6.21 (The majorizing measure theorem). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process. Then we have for universal constants $c_{1}, c_{2}, \alpha$
$$
c_{1} \gamma(T) \leq \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c_{2} \gamma(T) .
$$
Here we defined
$$
\gamma(T):=\inf _{(\mathcal{A}, \ell)} \sup _{t \in T} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)},
$$
where the infimum is taken over all labelled nets $(\mathcal{A}, \ell)$.
Let us take a moment to consider what we have achieved. Theorem 6.21 gives matching upper and lower bounds for the expected supremum of a Gaussian process. We can therefore conclude that we have completely understood the magnitude of the supremum of Gaussian processes in terms of chaining! On the other hand, the chaining object that arises in Theorem 6.21 is of a very sophisticated form (necessarily so, as we must account explicitly for the inhomogeneity of the Gaussian process): to find a good bound in this manner we must be able to construct a "good" labelled net. Unlike the covering numbers that arose in Theorem 5.24, which are often easy to estimate, constructing good labelled nets "by hand" in inhomogeneous situations is generally an exceedingly difficult task. It may therefore be unclear at this point that Theorem
6.21 has any practical utility. It turns out that Theorem 6.21 is a powerful tool that makes it possible to prove useful and deep results about the suprema of random processes that do not appear to be readily established by other means. We will encounter some examples of such results in the next section.

Remark 6.22. The bookkeeping in the chaining argument can be done in several different ways. We have chosen the labelled net as the basic object in our development of Theorem 6.21 as its definition is tailored to the application of Proposition 6.18. The name "majorizing measure theorem" refers to a different method of bookkeeping that was used in the original formulation of Theorem 6.21, where role of the labels $\ell$ is replaced by the definition of a measure on the index set $T$ that assigns larger mass to "fatter" partition elements. This idea will be developed in Problem 6.10 below. Yet another formulation, in terms of admissible nets, dispenses entirely of the need for explicitly labelling partition elements. This idea will be developed in the next section.

Let us turn to the proof of Theorem 6.21. We begin by proving the upper bound, which is an almost immediate consequence of Proposition 6.18.

Proof (Upper bound). As in the proof of Theorem 5.24, it suffices to consider the case that $T$ is a finite set. In the following, we fix a labelled net $(\mathcal{A}, \ell)$, and let $k_{0}$ be the largest integer such that $\mathcal{A}_{k_{0}}=\{T\}$. We aim to show that
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c^{\prime} \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} .
$$
Note that if $k_{0}=-\infty$, then the right-hand side of this inequality is infinite and the statement is trivial. We may therefore assume that $k_{0}>-\infty$.

The proof is now easily completed. By Proposition 6.18, we have
$$
\mathbf{E}\left[\sup _{t \in A} X_{t}\right] \leq \max _{B \in c(A)}\left\{6 \alpha^{k}\{1+\sqrt{\log \ell(B)}\}+\mathbf{E}\left[\sup _{t \in B} X_{t}\right]\right\}
$$
for any $A \in \mathcal{A}_{k}$. Iterating this inequality $n$ times starting at $k=k_{0}$ yields
$$
\begin{aligned}
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] & \leq \sup _{t \in T}\left\{\sum_{k=k_{0}}^{k_{0}+n-1} 6 \alpha^{k}\left\{1+\sqrt{\log \ell\left(A_{k+1}(t)\right)}\right\}+\mathbf{E}\left[\sup _{s \in A_{k_{0}+n}(t)} X_{s}\right]\right\} \\
& \leq \frac{6 \alpha^{k_{0}}}{1-\alpha}+\frac{6}{\alpha} \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)}
\end{aligned}
$$
provided that $n$ is chosen sufficiently large. Here we have used that as $T$ is assumed to be finite, the remainder term vanishes uniformly in $t$ for large $n$.

It remains to eliminate the additive constant. To this end, note that by the definition of $k_{0}$, there exists $t \in T$ such that $\ell\left(A_{k_{0}+1}(t)\right)=2$, so that
$$
\alpha^{k_{0}+1} \sqrt{\log 2} \leq \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} .
$$
The proof is now easily completed with $c_{2}=6 \alpha^{-1}\{1+1 /(1-\alpha) \sqrt{\log 2}\}$. \(\square\)

We now turn to the lower bound. The difficulty here is that the lower bound of Corollary 6.17 requires a packing, while the labelled net is defined in terms partitions. Of course, the duality between packing and covering will be essential here, but the situation proves to be somewhat more delicate than we have previously encountered. To understand the problem, let us try to apply a naive duality argument to the first chaining iteration. Assume for simplicity that $\operatorname{diam}(T)=\alpha^{k_{0}}$. To apply the lower bound, we first choose a maximal $\alpha^{k_{0}+1}$-packing $N_{k_{0}+1}=\left\{t_{1}, \ldots, t_{r}\right\}$ of $T$. Then Corollary 6.17 gives
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq \max _{k \leq r}\left\{c^{\prime} \alpha^{k_{0}+1} \sqrt{\log \sigma(k)}+\mathbf{E}\left[\sup _{t \in B\left(t_{k}, \alpha^{k_{0}+2}\right)} X_{t}\right]\right\}
$$
for a suitable choice of $\sigma$. We now define the first nontrivial partition $\mathcal{A}_{k_{0}+1}=$ $\left\{A_{1}, \ldots, A_{r}\right\}$ of our labelled net by setting $A_{k}=\left\{t \in T: \pi_{k_{0}+1}(t)=t_{k}\right\}$, and define the label $\ell\left(A_{k}\right)=\sigma(k)$. By maximality of the packing, each set $A_{k}$ has diameter at most $2 \alpha^{k_{0}+1}$ as required. Then Proposition 6.18 gives
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq \max _{k \leq r}\left\{c \alpha^{k_{0}+1} \sqrt{\log \sigma(k)}+\mathbf{E}\left[\sup _{t \in A_{k}} X_{t}\right]\right\} .
$$
Unfortunately, we are now stuck: while the primary terms in the upper and lower bounds match, the remainder terms are not necessarily comparable. Indeed, in the lower bound, we only see the supremum of the process over small balls $B\left(t_{k}, \alpha^{k_{0}+2}\right)$ centered at each point in the packing, while in the upper bound we have the supremum over every element of a partition of the set. If we attempt to iterate this procedure, we will therefore miss in the lower bound all elements of the partitions $\mathcal{A}_{n}$ in subsequent stages $n \geq k_{0}+1$ that are not included in one of the balls $B\left(t_{k}, \alpha^{k_{0}+2}\right)$.

The solution to this problem lies in a clever organization of the duality argument. Rather than choosing any maximal packing $N_{k_{0}+1}$, we will choose the points $t_{1}, \ldots, t_{r}$ in such a way that the expected supremum of the process over each of the balls $B\left(t_{k}, \alpha^{k_{0}+2}\right)$ is maximized. Because of this choice, the expected supremum of any element of a partition at a smaller scale is bounded above by the expected supremum over $B\left(t_{k}, \alpha^{k_{0}+2}\right)$, and we can therefore recover all elements of the labelled net in the lower bound. In the end, the argument is not any more difficult than the naive duality argument: the key to the proof is the insight that one must organize the duality argument at a given scale with subsequent iterations of the chaining argument in mind.

Proof (Lower bound). Define for any subset $A \subseteq T$
$$
G(A):=\mathbf{E}\left[\sup _{t \in A} X_{t}\right] .
$$

We can assume that $G(T)<\infty$, as the lower bound is trivial otherwise. This implies that $N(T, d, \varepsilon)<\infty$ for all $\varepsilon>0$ by Sudakov's inequality, and thus $\operatorname{diam}(T)<\infty$. Let $k_{0}$ be the largest integer such that $2 \alpha^{k_{0}} \geq \operatorname{diam}(T)$.

To prove the lower bound, we must construct a labelled net ( $\mathcal{A}, \ell$ ) so that
$$
G(T) \geq c_{1} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)}
$$
for every $t \in T$. To this end, we first let $\mathcal{A}_{k}=\{T\}$ for all $k \leq k_{0}$ (with $\ell(T)=1$ ). We now construct $\mathcal{A}_{k}$ for $k>k_{0}$ iteratively in the following manner.

Suppose $\mathcal{A}_{k}$ has been constructed. We will construct $\mathcal{A}_{k+1}$ by partitioning every element $A \in \mathcal{A}_{k}$ into smaller subsets as follows.
\begin{itemize}
\item[1.] Choose $t_{1} \in A$ so that $G\left(A \cap B\left(t_{1}, \alpha^{k+2}\right)\right)$ is maximized.
\item[2.] Let $A_{1}=A \cap B\left(t_{1}, \alpha^{k+1}\right)$ and $\ell\left(A_{1}\right)=1$.
\item[3.] Choose $t_{2} \in A \backslash A_{1}$ so that $G\left(A \backslash A_{1} \cap B\left(t_{2}, \alpha^{k+2}\right)\right)$ is maximized.
\item[4.] Let $A_{2}=A \backslash A_{1} \cap B\left(t_{2}, \alpha^{k+1}\right)$ and $\ell\left(A_{2}\right)=2$.
\item[5.] Choose $t_{3} \in A \backslash\left(A_{1} \cup A_{2}\right)$ so that $G\left(A \backslash\left(A_{1} \cup A_{2}\right) \cap B\left(t_{3}, \alpha^{k+2}\right)\right)$ is maximized.
\item[6.] ... etc.
\end{itemize}

This construction is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-183.jpg?height=298&width=302&top_left_y=1067&top_left_x=163)
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-183.jpg?height=303&width=293&top_left_y=1062&top_left_x=546)
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-183.jpg?height=293&width=292&top_left_y=1069&top_left_x=921)
The optimization over the choice of $t_{i}$ ensures that $G(H) \leq G\left(A_{i} \cap B\left(t_{i}, \alpha^{k+2}\right)\right)$ for any set $H \subseteq A_{i}$ that is contained in a ball of radius $\alpha^{k+2}$. This will allow us to control the remainder term in Corollary 6.17. On the other hand, in each stage we remove from the set $A$ a ball $B\left(t_{i}, \alpha^{k+1}\right)$ with a larger radius $\alpha^{k+1}$. This ensures that $d\left(t_{i}, t_{j}\right) \geq \alpha^{k+1}$, so that $\left\{t_{1}, t_{2}, \ldots\right\}$ form an $\alpha^{k+1}$-packing of $A$ as is required to apply Corollary 6.17. This also implies that the above construction must terminate after a finite number of steps, as the set $T$ has finite packing numbers (as $N(T, d, \varepsilon)<\infty$ for all $\varepsilon>0$ ).

Suppose that the above construction terminates after $r$ steps. Then \{ $A_{1}, \ldots, A_{r}$ \} must be a partition of $A$, each $A_{i}$ has a distinct label $\ell\left(A_{i}\right)=i$, and $\operatorname{diam}\left(A_{i}\right) \leq 2 \alpha^{k+1}$ by construction. By partitioning every $A \in \mathcal{A}_{k}$ in this manner, we have constructed a labelled partition $\mathcal{A}_{k+1}$ of $T$ that satisfies all the properties required of a labelled net. We now iterate this process to construct $\mathcal{A}_{k+2}, \mathcal{A}_{k+3}$, and so forth, to obtain a labelled net ( $\mathcal{A}, \ell$ ).

Now consider again $A \in \mathcal{A}_{k}$ and the partition $\left\{A_{1}, \ldots, A_{r}\right\}$ and packing $\left\{t_{1}, \ldots, t_{r}\right\}$ constructed above. As $G\left(B\left(t_{i}, \alpha^{k+2}\right)\right)$ is decreasing in $i$, we have
$$
G(A) \geq \max _{i \leq r}\left\{c \alpha^{k+1} \sqrt{\log \ell\left(A_{i}\right)}+G\left(B\left(t_{i}, \alpha^{k+2}\right)\right)\right\}
$$
by Corollary 6.17. Now note that for any $t \in A_{i}$, we have $A_{k}(t)=A, A_{k+1}(t)=$ $A_{i}, A_{k+3}(t) \subseteq A_{i}$, and $\operatorname{diam}\left(A_{k+3}(t)\right) \leq 2 \alpha^{k+3} \leq \alpha^{k+2}$. Thus $G\left(A_{k+3}(t)\right) \leq$ $G\left(B\left(t_{i}, \alpha^{k+2}\right)\right)$ by the maximality property of $t_{i}$, and we obtain
$$
G\left(A_{k}(t)\right) \geq c \alpha^{k+1} \sqrt{\log \ell\left(A_{k+1}(t)\right)}+G\left(A_{k+3}(t)\right) .
$$
This identity holds for every $t \in T$ and $k \geq k_{0}$. As in the proof of Theorem 6.16, this inequality "skips" from scale $\alpha^{k}$ to $\alpha^{k+3}$, so we can iterate starting at $k=k_{0}, k_{0}-1, k_{0}-2$ and average these lower bounds to obtain
$$
G(T) \geq \frac{c}{3} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} .
$$
As this holds for every $t \in T$, the proof is complete. \(\square\)

Remark 6.23. Throughout this section, we have fixed $\alpha$ as defined in Theorem 6.11. All our constructions, including the definition of a labelled net, were stated in terms of this universal constant. However, it should be noted that while $\alpha$ must be sufficiently small to ensure the validity of Theorem 6.11, the precise value of $\alpha$ has no particular significance: in particular, we can replace $\alpha$ by any $\beta<\alpha$ throughout at the expense only of changing the universal constants that appear in Theorem 6.21. In view of Problem 6.4, we may therefore fix an arbitrary value $\alpha \leq \frac{1}{4}$ throughout this section.

\section*{Problems}
6.8 (Classical chaining and labelled nets). As the chaining functional $\gamma(T)$ of Theorem 6.21 is equivalent to the supremum of the Gaussian process up to universal constants, any upper bound on the latter must also be an upper bound for $\gamma(T)$ up to a universal constant. This is the case, in particular, for all the chaining bounds that we constructed previously. It is straightforward but instructive, however, to give a direct proof that
$$
\gamma(T) \lesssim \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
by constructing a simple labelled net that witnesses the upper bound. Similarly, give a direct proof of the improved chaining bound
$$
\gamma(T) \lesssim \sup _{t \in T} \int_{0}^{\infty} \sqrt{\log N(B(t, c \varepsilon), d, \varepsilon)} d \varepsilon
$$
that was investigated in Problem 6.7 above.
6.9 (A nonstationary process revisited). In Problem 6.6 we considered the decidedly nonstationary Gaussian process $\left\{X_{n}\right\}_{n \in \mathbb{N}}$ defined by
$$
X_{n}=\frac{g_{n}}{\sqrt{1+\log n}},
$$
where $\left\{g_{n}\right\}_{n \in \mathbb{N}}$ are i.i.d. $N(0,1)$. The expected supremum of this process is finite, but none of the chaining bounds that we obtained previously was able to capture this fact (see Problems 6.6 and 6.7). As Theorem 6.21 is sharp, however, there must exist a labelled net that witnesses the finiteness of $\mathbf{E}\left[\sup _{n} X_{n}\right]$. Construct such a labelled net explicitly.
Hint: choose partitions of the form $\mathcal{A}_{k}=\left\{\{1\},\{2\}, \ldots,\left\{n_{k}\right\}, \mathbb{N} \cap\right] n_{k}, \infty[ \}$.
6.10 (Majorizing measures). In the original formulation of Theorem 6.21, the bookkeeping in the chaining argument was not done in terms of labelled nets but rather in terms of "majorizing measures". The goal of this problem is to develop this alternative formulation of Theorem 6.21.

We begin by proving a discrete version of the majorizing measure bound
$$
\gamma(T) \asymp \inf _{(\mathcal{A}, \mu)} \sup _{t \in T} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \frac{1}{\mu\left(A_{k}(t)\right)}}=: \tilde{\gamma}(T),
$$
where $\mathcal{A}=\left\{A_{k}\right\}_{k \in \mathbb{Z}}$ is an increasing sequence of partitions of $T$ such that $\operatorname{diam}(A) \leq 2 \alpha^{n}$ for all $A \in \mathcal{A}_{n}$, and $\mu$ is a probability measure on $T$. The majorizing measure $\mu$ here plays the role of the labels in the definition of $\gamma(T)$ : evidently $\mu$ should assign larger mass to "fatter" partition elements.
\begin{itemize}
\item[a.] Show that $\gamma(T) \leq \tilde{\gamma}(T)$.
Hint: if $p_{1} \geq p_{2} \geq \cdots \geq p_{r} \geq 0$ and $\sum_{i=1}^{r} p_{i} \leq 1$, then $p_{i} \leq 1 / i$ for every $i$.
\end{itemize}
To establish the converse inequality, we must be able to construct a majorizing measure $\mu$ from labels $\ell$. The problem here is that $1 / \mu\left(A_{k}(t)\right)$ must be increasing in $k$, while there is no ordering relation between the labels $\ell\left(A_{k}(t)\right)$. The appropriate property is easily engineered, however, by "integrating by parts".
\begin{itemize}
\item[b.] Let $\left\{b_{k}\right\}_{k \in \mathbb{Z}}$ be any sequence such that $b_{k}=0$ for all $k$ sufficiently small. Prove the elementary "integration by parts" identity
$$
\sum_{k \in \mathbb{Z}} \alpha^{k} b_{k}=(1-\alpha) \sum_{k \in \mathbb{Z}} \alpha^{k} B_{k}, \quad B_{k}:=\sum_{m \leq k} b_{m} .
$$
\item[c.] Conclude that
$$
\gamma(T) \gtrsim \inf _{(\mathcal{A}, \ell)} \sup _{t \in T} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \prod_{m \leq k} \ell\left(A_{m}(t)\right)} .
$$
\end{itemize}
\begin{itemize}
\item[d.] Let $(\mathcal{A}, \ell)$ be a labelled net, and let $k_{0}$ be the largest integer such that $\mathcal{A}_{k_{0}}=\{T\}$. Fix an arbitrary $t_{A} \in A$ for every $A \in \mathcal{A}_{n}, n \in \mathbb{Z}$. Show that
$$
\sum_{A \in \mathcal{A}_{k}} \prod_{m \leq k} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}} \leq\left(\frac{\pi^{2}}{6}\right)^{k-k_{0}} \leq 2^{k-k_{0}} .
$$
\item[e.] In the setting of the previous part, define the probability measure
$$
\mu \propto \sum_{k>k_{0}} 2^{-2\left(k-k_{0}\right)} \sum_{A \in \mathcal{A}_{k}} \delta_{t_{A}} \prod_{m \leq k} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}} .
$$
Show that for every $t \in T$ and $k \in \mathbb{Z}$
$$
\log \frac{1}{\mu\left(A_{k}(t)\right)} \leq 2\left(k-k_{0}\right) \log 2+2 \log \prod_{m \leq k} \ell\left(A_{m}(t)\right) .
$$
\item[f.] Conclude that $\gamma(T) \gtrsim \tilde{\gamma}(T)$.
\end{itemize}

The original formulation of the majorizing measure theorem was in terms of an integral rather than a sum, in analogy to Corollary 5.25:
$$
\gamma(T) \asymp \inf _{\mu} \sup _{t \in T} \int_{0}^{\infty} \sqrt{\log \frac{1}{\mu(B(t, \varepsilon))}} d \varepsilon=: \bar{\gamma}(T) .
$$
It might seem at first sight that the continuous formulation is simpler, as it does not explicitly involve a choice of partitions. However, in applications of the majorizing measure theorem, the discrete formulation is often easier to use and more natural as it is closer to the underlying chaining mechanism.

We will presently prove the continuous formulation as well.
\begin{itemize}
\item[g.] Deduce from the discrete majorizing measure bound that $\gamma(T) \gtrsim \bar{\gamma}(T)$.
\end{itemize}

The converse inequality is much more difficult, as we must now construct a sequence of partitions which was somehow lost in the continuous formulation of the majorizing measure bound. In fact, we might as well construct an entire labelled net. To this end, let us define for every $A \subseteq T$ the functional
$$
F(A):=\inf _{\mu} \sup _{t \in A} \int_{0}^{\operatorname{diam}(A)} \sqrt{\log \frac{1}{\mu(B(t, \varepsilon))}} d \varepsilon .
$$
\begin{itemize}
\item[] It turns out that $F(A)$ behaves very much like $G(A):=\mathbf{E}\left[\sup _{t \in A} X_{t}\right]$.
\item[h.] Suppose that $\alpha \leq \frac{1}{8}$. Prove the following "super-Sudakov inequality" for the functional $F$ : if $N$ is an $\varepsilon$-packing of $A \subseteq T$, then
$$
F(A) \geq c \varepsilon \sqrt{\log |N|}+\min _{s \in N} F(A \cap B(s, \alpha \varepsilon)) .
$$
Hint: use that if $B_{1}, \ldots, B_{r}$ are disjoint, then $\mu\left(B_{i}\right) \leq 1 / r$ for some $i$.
\item[i.] Repeat the proof of Theorem 6.21 to show that $\gamma(T) \lesssim F(T)=\bar{\gamma}(T)$.
\end{itemize}

\subsection*{6.4 The generic chaining, admissible nets, and trees}

The majorizing measure theorem developed in the previous section completely characterizes the supremum of Gaussian processes in terms of chaining. From the fundamental viewpoint, this provides us with substantial insight into the nature of Gaussian processes. On the other hand, it is far from clear at this point that this is a useful result: labelled nets are intricate chaining objects that are usually difficult to construct for any given problem. In this section, we will develop some alternative formulations of the majorizing measure theorem and show how they can be used to prove some highly nontrivial results about Gaussian and subgaussian processes. While we only scratch the surface of what can be done with this machinery, the results developed in this section give a flavor of the manner in which such machinery is applied.

We begin with a simple but very important extension of Theorem 6.21. In both the upper bound and lower bound of Theoren 6.21, we have used the Gaussian nature of the process $\left\{X_{t}\right\}_{t \in T}$. In the lower bound, of course, we already heavily used the Gaussian property even to prove Sudakov's inequality at a single scale. In the upper bound, however, we only used Gaussian concentration in Proposition 6.18 to handle the remainder term; the rest of the proof used a simple union bound and did not use any special properties of Gaussians. On the other hand, note that all we will do with the remainder term in Proposition 6.18 is to apply the same result to it again in the next iteration of the chaining argument. If, rather than running our chaining argument one iteration at a time, we were to bound all the links in the chain at once as we did in the proof of Theorem 5.29, then Gaussian concentration is no longer needed in the upper bound. In particular, this implies that the upper bound in Theorem 6.21 only requires that $\left\{X_{t}\right\}_{t \in T}$ is subgaussian!

Theorem 6.24 (Generic chaining). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on $(T, d)$. Then we have for a universal constant $c$
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c \gamma(T) .
$$

Proof. We begin by arguing as in the proof of Theorem 5.29. As usual, it suffices to assume that $T$ is a finite set. Let ( $\mathcal{A}, \ell$ ) be any labelled net, and let $k_{0}$ be the largest integer such that $\mathcal{A}_{k_{0}}=\{T\}$. Choose for every $A \in \mathcal{A}$ an arbitrary point $t_{A} \in A$, and define $\pi_{k}(t):=t_{A_{k}(t)}$ for every $t \in T$. As $T$ is finite and the diameter of $A_{k}(t)$ decreases to zero, we evidently have
$$
X_{t}-X_{t_{0}}=\sum_{k>k_{0}}\left\{X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)}\right\},
$$
where $t_{0}=\pi_{k_{0}}(t)$. This is the usual chaining identity.
Let us define a suitable function $\mathbf{u}: \mathcal{A} \rightarrow[1, \infty[$ to be chosen later. Then it follows immediately from the subgaussian assumption that
$$
\mathbf{P}\left[X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)} \geq x \alpha^{k-1} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)}\right] \leq \mathbf{u}\left(A_{k}(t)\right)^{-x^{2} / 8},
$$
where we have used that $d\left(\pi_{k}(t), \pi_{k-1}(t)\right) \leq \operatorname{diam}\left(A_{k-1}(t)\right) \leq 2 \alpha^{k-1}$ by the definition of a labelled net. We therefore obtain by the union bound that
$$
\begin{aligned}
\mathbf{P}\left[\Omega_{x}\right] & :=\mathbf{P}\left[\exists k>k_{0}, t \in T \text { s.t. } X_{\pi_{k}(t)}-X_{\pi_{k-1}(t)} \geq x \alpha^{k-1} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)}\right] \\
& \leq \sum_{k>k_{0}} \sum_{A \in \mathcal{A}_{k}} \mathbf{u}(A)^{-x^{2} / 8},
\end{aligned}
$$
while we evidently have on the event $\Omega_{x}^{c}$
$$
\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \leq \frac{x}{\alpha} \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)} .
$$
This simple computation contains the entire idea behind the generic chaining bound. The challenge is to choose the function u such that the bound on the supremum of the Gaussian process is as small as possible, while we can still control the probability of the bad events $\Omega_{x}$ (once we have a good bound on the probabilities, we obtain a bound on the expectation as usual by integration). In view of Theorem 6.21 we would really like to choose $\mathbf{u}(A)=\ell(A)$, but this is clearly not a good idea: there are many sets $A \in \mathcal{A}$ with label $\ell(A)=1$, and thus one cannot control our bound on $\mathbf{P}\left[\Omega_{x}\right]$ in this manner.

To get around this problem, note that we have a lot of freedom in how to arrange a geometric sum. This idea is extremely useful in chaining arguments.

Lemma 6.25. Let $\alpha<1$ and $u_{k} \geq 1$ for all $k>k_{0}$. Then
$$
(1-\alpha) \sum_{k>k_{0}} \alpha^{k} \sqrt{\log U_{k}} \leq \sum_{k>k_{0}} \alpha^{k} \sqrt{\log u_{k}} \quad \text { with } \quad U_{k}:=\prod_{k_{0}<m \leq k} u_{m} .
$$
Proof. As $U_{k}=U_{k-1} u_{k}$ for $k>k_{0}+1$, we can estimate
$$
\begin{aligned}
\sum_{k>k_{0}} \alpha^{k} \sqrt{\log U_{k}} & \leq \sum_{k>k_{0}+1} \alpha^{k} \sqrt{\log U_{k-1}}+\sum_{k>k_{0}} \alpha^{k} \sqrt{\log u_{k}} \\
& =\alpha \sum_{k>k_{0}} \alpha^{k} \sqrt{\log U_{k}}+\sum_{k>k_{0}} \alpha^{k} \sqrt{\log u_{k}} .
\end{aligned}
$$
The inequality now follows readily. \(\square\)

The advantage of this simple reformulation is that $U_{k}$ is much larger than $u_{k}$, while the geometric sum differs by at most a constant factor. To put this idea to good use, let us define for every $k>k_{0}$ and $t \in T$
$$
\mathbf{u}\left(A_{k}(t)\right)=2^{k-k_{0}} \prod_{k_{0}<m \leq k} \ell\left(A_{m}(t)\right)^{2} .
$$
Then we have on the event $\Omega_{x}^{c}$
$$
\begin{aligned}
\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} & \leq \alpha^{k_{0}-1} x \sum_{k>0} \alpha^{k} \sqrt{k \log 2}+\frac{x \sqrt{2}}{\alpha(1-\alpha)} \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} \\
& \leq c_{1} x \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)}
\end{aligned}
$$
using Lemma 6.25, where $c_{1}$ is a constant that depends on $\alpha$ only and where the second inequality follows as in the upper bound proof of Theorem 6.21. On the other hand, note that by the definition of a labelled net
$$
\sum_{B \in c(A)} \frac{1}{\ell(B)^{2}}=\sum_{m=1}^{|c(A)|} \frac{1}{m^{2}}<2
$$
for every $A \in \mathcal{A}$, so that we can estimate
$$
\begin{aligned}
\sum_{A \in \mathcal{A}_{k}} \prod_{k_{0}<m \leq k} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}} & =\sum_{A \in \mathcal{A}_{k-1}} \sum_{B \in c(A)} \frac{1}{\ell(B)^{2}} \prod_{k_{0}<m \leq k-1} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}} \\
& <2 \sum_{A \in \mathcal{A}_{k-1}} \prod_{k_{0}<m \leq k-1} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}}<\cdots<2^{k-k_{0}} .
\end{aligned}
$$
We can therefore estimate for every $x \geq 4$
$$
\mathbf{P}\left[\Omega_{x}\right] \leq \sum_{k>k_{0}} 2^{-\left(k-k_{0}\right) x^{2} / 8} \sum_{A \in \mathcal{A}_{k}} \prod_{k_{0}<m \leq k} \frac{1}{\ell\left(A_{m}\left(t_{A}\right)\right)^{2}} \leq c_{2} 2^{-x^{2} / 8},
$$
where $c_{2}$ is a universal constant. We have now finally proved that
$$
\mathbf{P}\left[\sup _{t \in T}\left\{X_{t}-X_{t_{0}}\right\} \geq c_{1} x \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)}\right] \leq c_{2} 2^{-x^{2} / 8} .
$$
for $x \geq 4$. Using $\mathbf{E}[Z] \leq \int_{0}^{\infty} \mathbf{P}[Z \geq x] d x \leq 4+\int_{4}^{\infty} \mathbf{P}[Z \geq x] d x$ and optimizing over all labelled nets ( $\mathcal{A}, \ell$ ) completes the proof of the Theorem. \(\square\)

We now immediately obtain our first nontrivial application of the majorizing measure theorem. The statement of this result is so simple that one would expect that there must be an elementary proof; but no other proof is known.

Corollary 6.26 (Subgaussian comparison theorem). Let $\left\{Y_{t}\right\}_{t \in T}$ be a separable Gaussian process with natural metric $d$, and let $\left\{X_{t}\right\}_{t \in T}$ be a separable subgaussian process on $(T, d)$. Then for a universal constant $C$
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq C \mathbf{E}\left[\sup _{t \in T} Y_{t}\right] .
$$
Proof. Combine Theorems 6.24 and 6.21. \(\square\)

Remark 6.27. A comparison theorem of this kind can be very useful in practice. In many problems, it is possible to explicitly compute the supremum of a Gaussian process by exploiting special properties of Gaussians (e.g., rotation invariance). One can then invoke Corollary 6.26 to show that the same bound applies when the Gaussian variables are replaced by subgaussian ones, even though one cannot perform explicit computations in the general setting.

While Corollary 6.26 is a trivial consequence of the generic chaining method, most applications require one to work in a nontrivial manner with the chaining bounds. So far we have taken care of the bookkeeping in the chaining argument in terms of labelled nets, as this formulation arose in the most natural manner from the investigation of Gaussian processes. A labelled net is a somewhat unwieldy object, however: not only must one construct increasing partitions, but one must also keep track of labels along the way. We will presently develop an alternative way to organize the generic chaining bounds that dispenses with the need to keep track of the labels.

The basic idea that will be used in the sequel is as follows. In all the chaining arguments that we have used above, we fixed at each scale the diameter of the sets $A \in \mathcal{A}_{k}$ but allowed an arbitrary number of such sets. An alternative way of organizing the chaining argument is to fix the number of sets in the partition $\mathcal{A}_{k}$, but to allow their diameters to vary. As a warm-up execise, let us reformulate the simple entropy integral bound from the previous chapter (Corollary 5.25) in this manner. Recall that the covering number $N(T, d, \varepsilon)$ denotes the smallest number of $\varepsilon$-balls needed to cover $T$. If we define
$$
e_{n}(T):=\inf \left\{\varepsilon: N(T, d, \varepsilon)<2^{2^{n}}\right\},
$$
then the entropy number $e_{n}(T)$ is the smallest radius $\varepsilon$ for which one can cover $T$ by less than $2^{2^{n}} \varepsilon$-balls (the mysterious $2^{2^{n}}$ will be explained shortly). To formulate the chaining bound in terms of entropy numbers, note that
$$
\int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon=\sum_{n \geq 0} \int_{e_{n+1}(T)}^{e_{n}(T)} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon
$$
Using that $2^{2^{n}} \leq N(T, d, \varepsilon)<2^{2^{n+1}}$ when $e_{n+1}(T)<\varepsilon<e_{n}(T)$, we obtain
$$
\int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \asymp \sum_{n \geq 0} 2^{n / 2}\left\{e_{n}(T)-e_{n+1}(T)\right\} \asymp \sum_{n \geq 0} 2^{n / 2} e_{n}(T) .
$$
Thus we obtain a bound in terms of entropy numbers that is entirely equivalent, up to the constants, to the entropy integral of Corollary 5.25.

Remark 6.28. Let $\left\{\beta_{n}\right\}$ be an increasing sequence with $\beta_{0}=2$, and define the $\beta$-entropy numbers $e_{n}^{\beta}=\inf \left\{\varepsilon: N(T, d, \varepsilon)<\beta_{n}\right\}$. Then we can estimate
$$
\sum_{n \geq 0} \sqrt{\log \beta_{n}}\left\{e_{n}^{\beta}-e_{n+1}^{\beta}\right\} \leq \int_{0}^{\infty} \sqrt{\log N(T, d, \varepsilon)} d \varepsilon \leq \sum_{n \geq 0} \sqrt{\log \beta_{n+1}}\left\{e_{n}^{\beta}-e_{n+1}^{\beta}\right\}
$$
by arguing as above. In order for the left- and right-hand sides to be comparable, we must have $\log \beta_{n+1} \lesssim \log \beta_{n}$, which means that $\log \beta_{n}$ should increase at most exponentially. This explains why we chose $\beta_{n}=2^{2^{n}}$ above (of course, any $a^{b^{n}}$ for $a, b>1$ would give equivalent results up to universal constants.)

We now develop a formulation of the generic chaining bound along these lines. The remarkable feature of this formulation is that, somewhat surprisingly, there is no longer a need to keep track of a label for each partition element: the labels are "hidden" in the diameters of the partition elements.

Definition 6.29 (Admissible net). An increasing sequence of partitions $\mathcal{A}=\left\{\mathcal{A}_{n}\right\}_{n \geq 0}$ of $T$ is called an admissible net if $\left|\mathcal{A}_{n}\right|<2^{2^{n}}$ for every $n \geq 0$.

Theorem 6.30 (Labelled and admissible nets). There exist universal constants $c_{1}, c_{2}$ such that $c_{1} \gamma^{\prime}(T) \leq \gamma(T) \leq c_{2} \gamma^{\prime}(T)$. Here we defined
$$
\gamma^{\prime}(T):=\inf _{\mathcal{A}} \sup _{t \in T} \sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}(t)\right),
$$
where the infimum is taken over all admissible nets $\mathcal{A}$.
To illustrate the idea of the proof, consider the upper bound $\gamma(T) \lesssim \gamma^{\prime}(T)$. For any admissible net $\mathcal{A}^{\prime}$, we must construct an labelled net $(\mathcal{A}, \ell)$ such that
$$
\sup _{t \in T} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} \lesssim \sup _{t \in T} \sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}^{\prime}(t)\right) .
$$
We can view any increasing sequence of partitions as a partition tree with a directed edge from $A$ to $B$ if $B \in c(A)$. A cut in the tree is a set of vertices $\mathcal{B}$ such that every branch of the tree contains exactly one element of $\mathcal{B}$. Clearly any cut of a partition tree is itself a partition. The idea of the proof is to define each partition $\mathcal{A}_{n}$ by taking the smallest possible cut in $\mathcal{A}^{\prime}$ such that each element of $\mathcal{A}_{n}$ has diameter at most $2 \alpha^{n}$. Then the above inequality will follow if we assign labels in order of increasing depth of the elements in the original tree $\mathcal{A}^{\prime}$. This construction is illustrated in the following figure.
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-191.jpg?height=158&width=1117&top_left_y=1613&top_left_x=181)
Proof (Upper bound). Let $\mathcal{A}^{\prime}$ be an admissible net, and define
$$
n_{k}(t)=\inf \left\{n: \operatorname{diam}\left(A_{n}^{\prime}(t)\right) \leq 2 \alpha^{k}\right\}
$$
for every $k \in \mathbb{Z}$ and $t \in T$ (we may assume that $n_{k}(t)<\infty$ for every $k, t$, as otherwise the quantity in the definition of $\gamma^{\prime}(T)$ will be infinite). Let $k_{0}$ be the largest integer such that $\operatorname{diam}(T) \leq 2 \alpha^{k_{0}}$, and define $\mathcal{A}=\left\{\mathcal{A}_{k}\right\}_{k \in \mathbb{Z}}$ as
$$
\mathcal{A}_{k}=\{T\} \quad \text { for } k \leq k_{0}, \quad \mathcal{A}_{k}=\left\{A_{n_{k}(t)}^{\prime}(t): t \in T\right\} \quad \text { for } k>k_{0} .
$$
Clearly $\mathcal{A}_{k}$ defines a cut in $\mathcal{A}^{\prime}$, and thus $\mathcal{A}$ is an increasing sequence of partitions as in the definition of a labelled net. We now assign labels such that if $A_{k-1}(t)=A_{k-1}\left(t^{\prime}\right)$, then $\ell\left(A_{k}(t)\right)>\ell\left(A_{k}\left(t^{\prime}\right)\right)$ whenever $n_{k}(t)>n_{k}\left(t^{\prime}\right)$.

Now note that we can reorganize the sum in the definition of $\gamma^{\prime}(T)$ as
$$
\begin{aligned}
\sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}^{\prime}(t)\right) & =\sum_{k>k_{0}} \sum_{n_{k-1}(t) \leq n<n_{k}(t)} 2^{n / 2} \operatorname{diam}\left(A_{n}^{\prime}(t)\right) \\
& \geq \sum_{k>k_{0}} 2 \alpha^{k} \sum_{n_{k-1}(t) \leq n<n_{k}(t)} 2^{n / 2} \\
& \geq \sqrt{2} \sum_{k>k_{0}} \alpha^{k} 2^{n_{k}(t) / 2} \mathbf{1}_{n_{k}(t) \neq n_{k-1}(t)} .
\end{aligned}
$$
We now claim that $2^{n_{k}(t) / 2} \mathbf{1}_{n_{k}(t) \neq n_{k-1}(t)} \sqrt{\log 2} \geq \sqrt{\log \ell\left(A_{k}(t)\right)}$. To see this, note that if $n_{k}(t)=n_{k-1}(t)$, then $A_{k}(t)$ is the only child of $A_{k-1}(t)$ and thus $\ell\left(A_{k}(t)\right)=1$, while we must have $\ell\left(A_{k}(t)\right) \leq\left|\mathcal{A}_{n_{k}(t)}^{\prime}\right|<2^{2^{n_{k}(t)}}$ as the labels are sorted by increasing depth in $\mathcal{A}^{\prime}$. Thus we have shown that for every admissible net $\mathcal{A}^{\prime}$, there exists a labelled net $(\mathcal{A}, \ell)$ such that
$$
\sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}^{\prime}(t)\right) \geq \sqrt{\frac{2}{\log 2}} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)}
$$
for all $t \in T$. Taking the supremum over $t$, the infimum over $(\mathcal{A}, \ell)$, and then the infimum over $\mathcal{A}$ yields $\gamma(T) \leq c_{2} \gamma^{\prime}(T)$ with $c_{2}=\sqrt{2^{-1} \log 2}$. \(\square\)

The proof of the lower bound follows along very similar lines: starting from a labelled net $(\mathcal{A}, \ell)$, we will choose cuts $\mathcal{A}_{n}^{\prime}$ such that $\left|\mathcal{A}_{n}^{\prime}\right|<2^{2^{n}}$.

Proof (Lower bound). This time we start with a labelled net $(\mathcal{A}, \ell)$. Let $k_{0}$ be the largest integer such that $\mathcal{A}_{k_{0}}=\{T\}$, and define the quantity
$$
\mathbf{u}\left(A_{k}(t)\right)=4^{k-k_{0}} \prod_{k_{0}<m \leq k} \ell\left(A_{m}(t)\right)^{2} .
$$
Then we have as in the proof of Theorem 6.24 for a universal constant $c$
$$
\sup _{t \in T} \sum_{k \in \mathbb{Z}} \alpha^{k} \sqrt{\log \ell\left(A_{k}(t)\right)} \geq c \sup _{t \in T} \sum_{k>k_{0}} \alpha^{k} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)} .
$$
We now define a cut in $\mathcal{A}$ by setting
$$
k_{n}(t)=\sup \left\{k \geq k_{0}: \mathbf{u}\left(A_{k}(t)\right)<2^{2^{n}}\right\} .
$$
Note that $k_{n}(t)<\infty$ as $\mathbf{u}\left(A_{k}(t)\right)$ increases to infinity (this is the reason why we work with the cumulative labels $\mathbf{u}\left(A_{k}(t)\right)$ rather than the labels $\left.\ell\left(A_{k}(t)\right)\right)$. Thus we can define the increasing sequence of partitions $\mathcal{A}^{\prime}=\left\{\mathcal{A}_{n}^{\prime}\right\}_{n \geq 0}$ as
$$
\mathcal{A}_{n}^{\prime}=\left\{A_{k_{n}(t)}(t): t \in T\right\} .
$$
As $\mathbf{u}\left(A_{k}(t)\right) \geq 2^{2^{n}}$ when $k>k_{n}(t)$, we can estimate
$$
\begin{aligned}
\sum_{k>k_{0}} \alpha^{k} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)} & =\sum_{n \geq 0} \sum_{k_{n}(t)<k \leq k_{n+1}(t)} \alpha^{k} \sqrt{\log \mathbf{u}\left(A_{k}(t)\right)} \\
& \geq \sqrt{\log 2} \frac{\alpha}{1-\alpha} \sum_{n \geq 0} 2^{n / 2}\left\{\alpha^{k_{n}(t)}-\alpha^{k_{n+1}(t)}\right\} \\
& \geq \sqrt{\log 2}\left(1-\frac{1}{\sqrt{2}}\right) \frac{\alpha}{1-\alpha} \sum_{n \geq 0} 2^{n / 2} \alpha^{k_{n}(t)} \\
& \geq \frac{\sqrt{\log 2}}{2}\left(1-\frac{1}{\sqrt{2}}\right) \frac{\alpha}{1-\alpha} \sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}^{\prime}(t)\right)
\end{aligned}
$$
Thus the only thing that remains to be proved is that $\mathcal{A}^{\prime}$ is an admissible net. If this is the case, then taking the supremum over $t$, the infimum over $\mathcal{A}^{\prime}$, and then the infimum over $\mathcal{A}$ yields the result $c_{1} \gamma^{\prime}(T) \leq \gamma(T)$.

It therefore remains to show that $\left|\mathcal{A}_{n}^{\prime}\right|<2^{2^{n}}$. To this end, note that by the definition of a labelled net, every partition element $A_{k}(t) \in \mathcal{A}_{k}$ gives rise to a distinct sequence of labels $\ell\left(A_{k_{0}+1}(t)\right), \ldots, \ell\left(A_{k}(t)\right)$. Thus
$$
\begin{aligned}
\left|\mathcal{A}_{n}^{\prime}\right| & \leq \sum_{k>k_{0} \ell_{k_{0}^{+1}}, \ldots, \ell_{k} \in \mathbb{N}} \mathbf{1}_{4^{k-k_{0}}} \prod_{k_{0}<m \leq k} \ell_{m}^{2}<2^{2^{n}} \\
& \leq 2^{2^{n}} \sum_{k \geq 1} 4^{-k} \sum_{\ell_{1}, \ldots, \ell_{k} \in \mathbb{N}} \prod_{1 \leq m \leq k} \frac{1}{\ell_{m}^{2}}<2^{2^{n}},
\end{aligned}
$$
as $\sum_{k} 4^{-k} \sum_{\ell_{1}, \ldots, \ell_{k}} \prod_{m} \frac{1}{\ell_{m}^{2}}=\sum_{k}\left(\frac{\pi^{2}}{24}\right)^{k} \approx 0.7$. \(\square\)

While the formulation in terms of admissible nets is entirely equivalent to the formulation in terms of labelled nets, the former can often be simpler to use in applications as there are no labels to keep track of. To illustrate a nontrivial result that can now readily be obtained, let us prove a remarkable fact about the geometry of Gaussian processes on $\mathbb{R}^{n}$.

For any subset $T \subseteq \mathbb{R}^{n}$, let us define the Gaussian width $g(T)$ as
$$
g(T):=\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} g_{i} t_{i}\right], \quad g_{1}, \ldots, g_{n} \sim \text { i.i.d. } N(0,1) .
$$
That is, $g(T)$ is the expected supremum over $T$ of the Gaussian process whose natural distance is the Euclidean distance. We begin with an easy example.

Lemma 6.31. Let $T=\left\{t_{k}: k \geq 2\right\}$ with $\sup _{k}\left\|t_{k}-s\right\| \sqrt{\log k} \leq$ a for some $s \in \mathbb{R}^{n}$. Then $g(T) \leq C a$ for a universal constant $C$.

Proof. As $X_{k}=\sum_{i=1}^{n} g_{i}\left\{t_{k i}-s_{i}\right\} \sim N\left(0,\left\|t_{k}-s\right\|^{2}\right)$, the union bound gives
$$
\mathbf{P}\left[\sup _{k \geq 2} X_{k} \geq x\right] \leq \sum_{k \geq 2} e^{-x^{2} / 2\left\|t_{k}-s\right\|^{2}} \leq \sum_{k \geq 2} k^{-x^{2} / 2 a^{2}} .
$$
For $x \geq 2 a$, the right-hand side is $\leq C^{\prime} 2^{-x^{2} / 2 a^{2}}$ for a universal constant $C^{\prime}$. Thus $g(T) \leq 2 a+C^{\prime} \int_{2 a}^{\infty} 2^{-x^{2} / 2 a^{2}} d x \leq C a$ for a universal constant $C$. \(\square\)

We now make a trivial observation: as the supremum of a linear function $L(t)$ over $T \subseteq \mathbb{R}^{n}$ equals the supremum over the closed convex hull $\overline{\operatorname{conv}} T$, we immediately obtain $g(T)=g(\overline{\operatorname{conv}} T)$ for any set $T$. This implies:

Corollary 6.32. Let $T \subseteq \overline{\operatorname{conv}}\left\{t_{k}: k \geq 2\right\}$ with $\sup _{k}\left\|t_{k}-s\right\| \sqrt{\log k} \leq a$ for some $s \in \mathbb{R}^{n}$. Then $g(T) \leq C$ a for a universal constant $C$.

This easy example gives us a simple geometric principle to control the Gaussian width: if $T$ is contained in the convex hull of a sequence of points $t_{k} \rightarrow s$ that converge at rate $a / \sqrt{\log k}$, then its Gaussian width $g(T)$ is controlled by $a$. However, this sort of principle appears to be completely arbitrary: we could have started with any example in which we can compute explicitly the Gaussian width (for example, ellipsoids or squares) and deduce an analogous geometric principle. The completely unexpected feature of Corollary 6.32, however, is that it admits a sharp converse.

Theorem 6.33. There is a universal constant $K$ such that whenever $g(T) \leq$ $K a$, there exist $s,\left\{t_{k}\right\}$ with $\sup _{k}\left\|t_{k}-s\right\| \sqrt{\log k} \leq a$ and $T \subseteq \overline{\operatorname{conv}}\left\{t_{k}: k \geq 2\right\}$.

Combining Corollary 6.32 and Theorem 6.33 immediately yields the following geometric characterization of the Gaussian width:
$$
g(T) \asymp \inf \left\{\sup _{k \geq 2}\left\|t_{k}-s\right\| \sqrt{\log k}: T \subseteq \overline{\operatorname{conv}}\left\{t_{k}: k \geq 2\right\}\right\} .
$$
This remarkable result appears as a complete mystery at this point. However, much of the mystery is about to disappear: as we will see presently, Theorem 6.33 is little more than a reformulation of the majorizing measure theorem. The key idea is that the points $t_{k}$ are none other than rescaled versions of the "links" $\pi_{n}(t)-\pi_{n-1}(t)$ that appear in the chaining argument.

Proof. By the majorizing measure theorem, there is an admissible net $\mathcal{A}$ with
$$
\sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}(t)\right) \leq c g(T)
$$
for all $t \in T$. Choose for every $A \in \mathcal{A}$ an arbitrary point $t_{A} \in A$, and define $\pi_{n}(t):=t_{A_{n}(t)}$. Fix also an arbitrary point $s \in T$ and let $\pi_{-1}(t):=s$. Define
$$
\beta_{n}(t)=\frac{2^{n / 2}\left\|\pi_{n}(t)-\pi_{n-1}(t)\right\|}{C g(T)}, \quad x_{n}(t)=\frac{C g(T)}{2^{n / 2}} \frac{\pi_{n}(t)-\pi_{n-1}(t)}{\left\|\pi_{n}(t)-\pi_{n-1}(t)\right\|}
$$
for $n \geq 0$. As $\left\|\pi_{n}(t)-t\right\| \leq \operatorname{diam}\left(A_{n}(t)\right) \rightarrow 0$, we have
$$
t=s+\sum_{n \geq 0}\left\{\pi_{n}(t)-\pi_{n-1}(t)\right\}=s+\sum_{n \geq 0} \beta_{n}(t) x_{n}(t) .
$$
As $g(T) \geq \mathbf{E}[\langle g, t\rangle \vee\langle g, s\rangle]=\mathbf{E}\left|\left\langle g, \frac{t-s}{2}\right\rangle\right|=\|t-s\| / \sqrt{2 \pi}$ for all $t \in T$,
$$
\sum_{n \geq 0} \beta_{n}(t) \leq \frac{\sqrt{2 \pi}}{C}+\frac{1}{C g(T)} \sum_{n \geq 1} 2^{n / 2} \operatorname{diam}\left(A_{n-1}(t)\right) \leq 1
$$
if we choose $C=\sqrt{2 \pi}+c \sqrt{2}$. Thus
$$
T \subseteq \overline{\operatorname{conv}}\left\{s+x_{n}(t): n \geq 0, t \in T\right\}=: \overline{\operatorname{conv}}\left\{z_{k}: k \geq 1\right\},
$$
where $z_{k}$ have been sorted such that $\left\|z_{k}-s\right\|$ is nonincreasing.
Now note that $\left\|x_{n}(t)\right\|=C g(T) 2^{-n / 2}$, while there are at most $\left|\mathcal{A}_{n}\right|\left|\mathcal{A}_{n-1}\right|$ such terms. We can therefore readily estimate
$$
\max \left\{k:\left\|z_{k}-s\right\|>C g(T) 2^{-n / 2}\right\} \leq \sum_{k=0}^{n-1} 2^{2^{k}} 2^{2^{k-1}} \leq n 2^{2^{n}} \leq 2^{2^{n+1}} .
$$
Thus we have for all $n \geq 0$ and $2^{2^{n+1}}<k \leq 2^{2^{n+2}}$
$$
\left\|z_{k}-s\right\| \leq \frac{C g(T)}{2^{n / 2}}=\frac{2 \sqrt{\log 2} C g(T)}{\sqrt{\log 2^{2^{n+2}}}} \leq \frac{2 \sqrt{\log 2} C g(T)}{\sqrt{\log k}} .
$$
Setting $t_{k+1}=z_{k}$ so that $T \subseteq \overline{\operatorname{conv}}\left\{t_{k}: k \geq 2\right\}$, we can readily choose $K$ such that $g(T) \leq K a$ implies $\left\|t_{k}-s\right\| \leq a / \sqrt{\log k}$ for all $k \geq 2$. \(\square\)

We have seen above several different but closely related formulations of the generic chaining bound: in terms of labelled nets (Theorems 6.21 and 6.24), in terms of majorizing measures (Problem 6.10), and in terms of admissible nets (Theorem 6.30). We conclude this section by developing a dual formulation of the generic chaining bound. Beside that this very useful result is of significant interest in its own right, we will isolate along the way a fundamental idea that underlies many applications of the generic chaining machinery.

Let us begin by motivating why we develop yet another formulation of the generic chaining. The definition of $\gamma(T)$ involves an infimum over labelled nets: this means that in order to obtain an upper bound on the supremum of a given Gaussian process, we only need to exhibit one particular labelled net for which the quantity in the definition of $\gamma(T)$ is small. In essence, this is what we have been doing in the previous chapter: it is easy to construct labelled nets by piecing together $\varepsilon$-nets at different scales, in which case we
recover the entropy integral of Corollary 5.25 (cf. Problem 6.8). However, to have a sharp understanding of the supremum of a given Gaussian process, we must also obtain a matching lower bound. It is very difficult to obtain lower bounds on $\gamma(T)$, as this would require us to argue that the quantity in the definition of $\gamma(T)$ is large for every possible choice of the labelled net.

One should think of a labelled or admissible net, which defines a covering of the set $T$ at many different scales, as a multiscale counterpart to the notion of an $\varepsilon$-net, which defines a covering of the set $T$ at a single scale $\varepsilon$. From this viewpoint, the majorizing measure theorem states that the expected supremum of a Gaussian process over $T$ is equivalent up to universal constants to the smallest "size" (in the $\gamma(T)$-sense) of a multiscale covering of $T$. The classical duality between packing and covering now suggests an interesting idea: is there a corresponding multiscale counterpart to the notion of an $\varepsilon$-packing, so that the supremum of a Gaussian process is equivalent up to the largest "size" of a multiscale packing? This is precisely the idea that will be developed in the remainder of this section. Such a dual formulation is precisely what one needs in order to obtain lower bounds on the supremum of a Gaussian process.

It is not difficult to find a good candidate for the notion of multiscale packing. Recall that there was no mystery in the definition of a labelled net: this notion was simply designed to obtain the best possible upper bound on the supremum of a Gaussian process using the super-chaining principle (Proposition 6.18). To obtain a notion of multiscale packing, we apply precisely the same idea in the opposite direction: we design an object that yields the best possible lower bound using the super-Sudakov inequality (Theorem 6.11). To help us with the bookkeeping, let us introduce some useful structures.

Definition 6.34 (Trees). A $T$-tree is a family $\mathcal{T}$ of nonempty subsets of $T$ such that $T \in \mathcal{T}$, and for all $C, C^{\prime} \in \mathcal{T}$ either $C \cap C^{\prime}=\varnothing, C \subseteq C^{\prime}$, or $C^{\prime} \subseteq C$.

The definition of a tree is illustrated in the following figure (the base set $T$ is duplicated several times to clarify the positions of the elements of $\mathcal{T}$ ):
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-196.jpg?height=179&width=445&top_left_y=1512&top_left_x=521)
It is not difficult to see that a $T$-tree can be thought of as a directed tree in the graph-theoretic sense. The root of the tree is $T$, and the children of a node $c(A)$ and the leaves of the tree $l(\mathcal{T})$ are defined by inclusion in the obvious fashion. For every leaf $A \in l(\mathcal{T})$, we will denote the corresponding branch of the tree as $A_{0} \subseteq A_{1} \subseteq \ldots$ (starting at the root $A_{0}=T$ ).

An increasing sequence of partitions, such as in the definition of a labelled net, naturally defines a $T$-tree with the additional property that its leaves cover $T$. In contrast, in a multiscale notion of packing, we would like the
children of each node in the tree to be well separated. The following notion is specifically designed in order to apply Theorem 6.11.

Definition 6.35 (Packing tree). A packing tree $(\mathcal{T}, \varkappa)$ is a $T$-tree $\mathcal{T}$ together with a map $\varkappa: \mathcal{T} \rightarrow \mathbb{Z}$ such that the following holds for every $A \notin l(\mathcal{T})$ :
\begin{itemize}
\item[1.] For every $C \in c(A)$, there exists $t_{C} \in T$ such that $C \subseteq B\left(t_{C}, \alpha^{\varkappa(A)+1}\right)$.
\item[2.] $d\left(t_{C}, t_{C^{\prime}}\right) \geq \alpha^{\varkappa(A)}$ for all $C, C^{\prime} \in c(A), C \neq C^{\prime}$.
\end{itemize}

We can now state a dual form of the majorizing measure theorem (where we note that the upper bound holds already when $\left\{X_{t}\right\}_{t \in T}$ is subgaussian.)

Theorem 6.36 (Dual majorizing measure theorem). Let $\left\{X_{t}\right\}_{t \in T}$ be a separable Gaussian process. Then we have for universal constants $c_{1}, c_{2}$
$$
c_{1} \gamma^{\prime \prime}(T) \leq \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq c_{2} \gamma^{\prime \prime}(T) .
$$
Here we defined
$$
\gamma^{\prime \prime}(T)=\sup _{(\mathcal{T}, \varkappa)} \inf _{A \in l(\mathcal{T})} \sum_{n \geq 0} \alpha^{\varkappa\left(A_{n}\right)} \sqrt{\log \left|c\left(A_{n}\right)\right|},
$$
where the supremum is taken over all packing trees $(\mathcal{T}, \varkappa)$.
While we only formally defined the notion of a packing tree here, this is not the first time that we have enocountered this idea: we essentially constructed a packing tree in the proof of Theorem 6.16. The special feature of the stationary case is that the packing tree is regular, so that $\gamma^{\prime \prime}(T)$ can be expressed in terms of the packing numbers of $T$. Then the equivalence between $\gamma^{\prime \prime}(T)$ and the entropy integral follows from the simple duality between packing and covering numbers each scale. Theorem 6.36 could be viewed as a generalization of this idea to the nonstationary setting. This result lies much deeper, however, as we must now run the duality argument in a multiscale fashion.

We now turn to the proof of Theorem 6.36. The lower bound is easy: it follows almost trivially, by design, from iterating the super-Sudakov inequality.

Proof (Lower bound). Given a packing tree $(\mathcal{T}, \varkappa)$, we obtain
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \geq c \inf _{A \in l(\mathcal{T})} \sum_{n \geq 0} \alpha^{\varkappa\left(A_{n}\right)} \sqrt{\log \left|c\left(A_{n}\right)\right|}
$$
by repeatedly applying Theorem 6.11 starting from the root of the tree (we do not need to worry about the remainder term at the end of the chaining argument as this is a lower bound). Now take the supremum over $(\mathcal{T}, \varkappa)$. \(\square\)

The interesting part of the proof is the upper bound $\gamma(T) \lesssim \gamma^{\prime \prime}(T)$. It turns out that we already did almost all the necessary work in the proof of the lower bound in Theorem 6.21, but this is not at all obvious at the moment. Let us therefore first give an abstract statement of what we accomplished there.

Definition 6.37 (Growth functional). A map $F: 2^{T} \rightarrow \mathbb{R}_{+}$is called a growth functional if $F(B) \leq F(A)$ whenever $B \subseteq A \subseteq T$, and
$$
F(A) \geq c \alpha^{n} \sqrt{\log |N|}+\min _{s \in N} F\left(A \cap B\left(s, \alpha^{n+1}\right)\right)
$$
whenever $N$ is an $\alpha^{n}$-packing of $A \subseteq T$ for some $n \in \mathbb{Z}$.
Theorem 6.38 (Partitioning scheme). $\gamma(T) \leq K F(T)$ for any growth functional $F$ (the constant $K$ depends only on $c, \alpha$ in the definition of $F$ ).

Proof. Repeat verbatim the proof of the lower bound of Theorem 6.21, replacing the special growth functional $G(A)$ by $F(A)$ throughout. \(\square\)

The key insight behind Theorem 6.38 is that in order to upper bound $\gamma(T)$ in the proof of the majorizing measure theorem, the only Gaussian property that we used was the super-Sudakov inequality. Thus we can use the same proof to bound $\gamma(T)$ by any other object that satisfies the super-Sudakov inequality. Theorem 6.38 turns out to be perhaps the most important tool in applications of the majorizing measure theorem: while it is exceedingly difficult to construct good labelled nets (or even admissible nets) by hand in any given situation, it is often much more promising to try to guess the form of a growth functional that captures the geometry of the problem. Thus Theorem 6.38 provides a powerful tool to obtain upper bounds on $\gamma(T)$ in different problems (supposing, of course, that the easiest entropy integral bounds from the previous chapter do not suffice). We presently give a simple illustration of this idea by completing the proof of the upper bound in Theorem 6.36.

Proof (Upper bound). It suffices by Theorem 6.24 to show that $\gamma(T) \leq$ $K \gamma^{\prime \prime}(T)$ for a universal constant $K$. To this end, we will show that $\gamma^{\prime \prime}$ is itself a growth functional, so that the proof is complete by Theorem 6.38.

Fix a set $S \subseteq T$ and an $\alpha^{n}$-packing $N$ of $S$. Let $\varepsilon>0$, and choose for every $s \in N$ a packing tree $\left(\mathcal{T}_{s}, \varkappa_{s}\right)$ of $S \cap B\left(s, \alpha^{n+1}\right)$ such that
$$
\inf _{A \in l\left(\mathcal{T}_{s}\right)} \sum_{n \geq 0} \alpha^{\varkappa_{s}\left(A_{n}\right)} \sqrt{\log \left|c\left(A_{n}\right)\right|} \geq \min _{s \in N} \gamma^{\prime \prime}\left(S \cap B\left(s, \alpha^{n+1}\right)\right)-\varepsilon .
$$
Now define a new tree $\mathcal{T}=\{S\} \cup \bigcup_{s \in N} \mathcal{T}_{s}$, and assign labels $\varkappa(A)=\varkappa_{s}(A)$ for $A \in \mathcal{T}_{s}$ and $\varkappa(S)=n$. Then clearly $(\mathcal{T}, \varkappa)$ is a packing tree of $S$ and
$$
\begin{aligned}
\gamma^{\prime \prime}(S) & \geq \inf _{A \in l(\mathcal{T})} \sum_{n \geq 0} \alpha^{\varkappa\left(A_{n}\right)} \sqrt{\log \left|c\left(A_{n}\right)\right|} \\
& \geq \alpha^{n} \sqrt{\log |N|}+\min _{s \in N} \gamma^{\prime \prime}\left(S \cap B\left(s, \alpha^{n+1}\right)\right)-\varepsilon .
\end{aligned}
$$
Letting $\varepsilon \downarrow 0$ shows that $\gamma^{\prime \prime}$ satisfies the super-Sudakov inequality. As $\gamma^{\prime \prime}$ is clearly increasing $\gamma^{\prime \prime}(A) \leq \gamma^{\prime \prime}(B)$ for $A \subseteq B$, it is a growth functional. \(\square\)

Problems
6.11 (Chaining with admissible nets). The formulation of the majorizing measure theorem in terms of admissible nets seems to be somewhat simpler than the formulation in terms of labelled nets, as there are no labels to keep track of. In fact, from the point of view of the upper bounds, chaining with admissible nets is even easier than using labelled nets.
\begin{itemize}
\item[a.] Give a direct proof, along the lines of Theorem 6.24, of the fact that if $\left\{X_{t}\right\}_{t \in T}$ is a separable subgaussian process on $(T, d)$ then
$$
\mathbf{E}\left[\sup _{t \in T} X_{t}\right] \lesssim \gamma^{\prime}(T) .
$$
\end{itemize}
It is in fact also possible to give a direct proof of the lower bound in the majorizing measure theorem in terms of admissible nets. However, this approach is less intuitive than the proof in terms of labelled nets, as we lose the natural symmetry between the upper and lower bounds in the chaining argument.

Let us now consider a less structured variant of the notion of an admissible net. Call $\mathcal{A}=\left\{\mathcal{A}_{n}\right\}_{n \geq 0}$ an admissible family if each $\mathcal{A}_{n}$ individually is a partition of $T$ with $\left|\mathcal{\mathcal { A } _ { n }}\right|<2^{2^{n}}$, but where we do not make the assumption that the sequence of partitions is increasing. Define
$$
\gamma_{0}^{\prime}(T):=\inf _{\mathcal{A}} \sup _{t \in T} \sum_{n \geq 0} 2^{n / 2} \operatorname{diam}\left(A_{n}(t)\right),
$$
with the infimum taken over all admissible families $\mathcal{A}$.
\begin{itemize}
\item[b.] Show that $\gamma_{0}^{\prime}(T) \leq \gamma^{\prime}(T) \leq K \gamma_{0}^{\prime}(T)$ for a universal constant $K$.
Hint: given an admissible family $\mathcal{A}$, define an increasing sequence of partitions $\mathcal{B}$ by letting $\mathcal{B}_{n}$ be the partition generated by $\mathcal{A}_{0}, \ldots, \mathcal{A}_{n}$.
\item[c.] Give a direct proof of the upper bound in terms of entropy numbers
$$
\gamma_{0}^{\prime}(T) \leq \sum_{n \geq 0} 2^{n / 2} e_{n}(T)
$$
that is equivalent to the simple chaining bound in the previous chapter.
\end{itemize}
6.12 (Separated trees). A separated tree $(\mathcal{T}, \varkappa)$ is a $T$-tree $\mathcal{T}$ together with a map $\varkappa: \mathcal{T} \rightarrow \mathbb{Z}$ such that for every $A \notin l(\mathcal{T})$, we have $d\left(C, C^{\prime}\right) \geq \alpha^{\varkappa(A)}$ and $\varkappa(C)>\varkappa(A)$ for all $C, C^{\prime} \in c(A), C \neq C^{\prime}$. Thus a separated tree is a less structured variant of a packing tree where we have no control of the diameters of the elements of a separated tree. Nonetheless, we will see that the quantity
$$
\gamma_{0}^{\prime \prime}(T)=\sup _{(\mathcal{T}, \varkappa)} \inf _{A \in l(\mathcal{T})} \sum_{n \geq 0} \alpha^{\varkappa\left(A_{n}\right)} \sqrt{\log \left|c\left(A_{n}\right)\right|},
$$
where the supremum is taken here over all separated trees $(\mathcal{T}, \varkappa)$, plays an equivalent role to the quantity $\gamma^{\prime \prime}(T)$. This is not at all obvious, as we cannot apply the super-Sudakov inequality without control on the diameter.
\begin{itemize}
\item[a.] Show that $\gamma^{\prime \prime}(T) \lesssim \gamma_{0}^{\prime \prime}(T)$.
\item[b.] Show that $\gamma_{0}^{\prime \prime}(T) \lesssim \gamma(T)$.
Hint: fix a separated tree $(\mathcal{T}, \varkappa)$ and labelled net $(\mathcal{A}, \ell)$. Now argue as follows starting from the root $B_{0}$ of $\mathcal{T}$ : as the children $c\left(B_{0}\right)$ are $\alpha^{\varkappa\left(B_{0}\right)}$-separated, each element of $\mathcal{A}_{\varkappa\left(B_{0}\right)+1}$ can intersect at most one element of $c\left(B_{0}\right)$. Thus we can choose $B_{1} \in c\left(B_{0}\right)$ and $A_{1} \in \mathcal{A}_{\varkappa\left(B_{0}\right)+1}$ with $\ell\left(A_{1}\right) \geq\left|c\left(B_{0}\right)\right|$. Now iterate this procedure to select a full branch $B_{0}, B_{1}, \ldots$ of $\mathcal{T}$ and a sequence $A_{i+1} \in \mathcal{A}_{\varkappa\left(B_{i}\right)+1}$ with $\ell\left(A_{i+1}\right) \geq\left|c\left(B_{i}\right)\right|$. Finally, compare the sums that appear in the definitions of $\gamma_{0}^{\prime \prime}(T)$ and $\gamma(T)$ for this selection.
\item[c.] Conclude that $\gamma^{\prime \prime}(T) \asymp \gamma_{0}^{\prime \prime}(T)$.
\end{itemize}
6.13 (Ultrametrics). A (finite) ultrametric space ( $U, d$ ) is a (finite) set $U$ together with a metric $d$ on $U$ that satisfies the ultra-triangle inequality
$$
d(u, v) \leq \max \{d(u, w), d(v, w)\} \quad \text { for all } u, v, w \in X \text {. }
$$
Ultrametric spaces play an important role in the geometry of metric spaces, where they play a role analogous to that of Hilbert spaces in functional analysis (any finite ultrametric space can be isometrically embedded in $\ell_{2}$; the proof of this fact is left to the interested reader). They also arise naturally in statistical physics, computer science, and computational biology.
\begin{itemize}
\item[a.] Let $U$ be a finite set and $\mathcal{T}$ be a $U$-tree whose leaves are the singletons $\{u\}$. Fix $\delta: \mathcal{T} \rightarrow \mathbb{R}_{+}$so that $\delta(\{u\})=0$ and $\delta(C)<\delta(A)$ if $C \in c(A)$, and let
$$
d(u, v)=\delta(A(u, v)), \quad A(u, v)=\bigcap\{C \in \mathcal{T}: C \supseteq\{u, v\}\} .
$$
Show that $(U, d)$ is an ultrametric space.
\item[b.] Let $(U, d)$ be a finite ultrametric space. Show that there is a tree $\mathcal{T}$ and assignment $\delta: \mathcal{T} \rightarrow \mathbb{R}_{+}$as in part a. such that $d(u, v)=\delta(A(u, v))$.
Hint: show that if $(U, d)$ is ultrametric, then balls $B(u, \varepsilon)$ and $B(v, \varepsilon)$ that do not coincide must be disjoint. Thus $\{B(u, \varepsilon): u \in U\}$ is a partition.
\end{itemize}
A finite metric space ( $U, d$ ) K-embeds in an ultrametric space if there is an ultrametric $d_{\mathrm{u}}$ on $U$ such that $K^{-1} d_{\mathrm{u}}(u, v) \leq d(u, v) \leq K d_{\mathrm{u}}(u, v)$ for all $u, v \in U$. This idea proves to be intimately related to Gaussian processes.
\begin{itemize}
\item[c.] Prove the following formulation of the majorizing measure theorem: there is a universal constant $K$ so that for any separable Gaussian process $\left\{X_{t}\right\}_{t \in T}$, there is a finite subset $U \subseteq T$ that $K$-embeds in an ultrametric space with
$$
\mathbf{E}\left[\sup _{u \in U} X_{u}\right] \leq \mathbf{E}\left[\sup _{t \in T} X_{t}\right] \leq K \mathbf{E}\left[\sup _{u \in U} X_{u}\right] .
$$
Hint: consider a more structured notion of packing tree with the additional requirement that each $A \in \mathcal{T}$ has diameter $\lesssim \alpha^{\varkappa(A)}$. Use a minor modification of Theorem 6.38 to show that Theorem 6.36 still holds for the modified packing tree. Finally, use the packing tree to define a suitable ultrametric.
\end{itemize}

\section*{Notes}
§6.1. The inequalities of Slepian-Fernique and Sudakov are classical results on Gaussian processes. The approach starting from Gaussian interpolation (Lemma 6.9) is due to Slepian [118]. We follow Chatterjee in using the convenient approximation of the maximum in the proof of Theorem 6.5 (see [3]). See [146] for more on applications to random matrices (Problems 6.1 and 6.2). The convex geometry proof of Problem 6.3, due to Talagrand [85], makes it possible to extend Sudakov's inequality to non-Gaussian processes [128].
§6.2. The super-Sudakov inequality is due to Talagrand [125]. The alternative proof of Problem 6.4 is taken from [88]. Theorem 6.16 is due to Fernique [62]. As is noted in [83], the super-Sudakov inequality makes it possible to give a particularly transparent proof that is almost entirely analogous to that of the chaining upper bound. Problem 6.7 is inspired by [130].
§6.3. Talagrand's majorizing measure theorem is considered to be notoriously difficult, perhaps because the complicated chaining object that arises here looks so bizarre. I have tried to tell the story in such a way that the result does not appear as a major miracle, but rather as the natural consequence of basic properties of Gaussian variables. In particular, it seems that the symmetry between Corollary 6.17 and Proposition 6.18 is the central idea in the proof; once this has been understood, it should be almost clear why the result must be true. The proof given here and the formulation in terms of labelled nets is the one developed in [125, 126]; the presentation is inspired by [83, 74] (I learned the proof from [83]). Proposition 6.18 appears in [130].

The original proof of the majorizing measure theorem [123] was very complicated, as everything was formulated directly in terms of continuous majorizing measures which are not well suited to chaining. A good exposition of it can be found in [2]. The most recent formulation in terms of admissible nets (section 6.4) is often simpler to use, but a direct proof of the majorizing measure theorem along these lines [137, 138] is in my opinion more mysterious as the natural symmetry between the upper and lower bounds is lost.

The (continuous) upper bound in the majorizing measure theorem as formulated in Problem 6.10 is much older and is due to Fernique [62]. It can even be developed pathwise as a real analysis lemma, see [15].
§6.4. The proof of Theorem 6.24 is based on [132], while the proof of Theorem 6.30 is inspired by [135]. The remaining results in this chapter are taken from [137, 138], where an exhaustive treatment of the generic chaining method and its applications is given (using exclusively the admissible net formulation). A remarkable application of the connection with separated trees can be found in [48]. The formulation in terms of ultrametric spaces (Problem 6.13) is implicit in [123]; see [95] for further developments in this direction.

\section*{Empirical processes and combinatorics}

In the previous chapter, we have developed a detailed understanding of the supremum of a Gaussian process $\left\{X_{t}\right\}_{t \in T}$ by chaining with respect to the natural metric $d(t, s)=\left\|X_{t}-X_{s}\right\|_{2}$. While Gaussian processes are important in their own right, in many applications such processes arise only in an indirect manner. Particularly in areas such as statistics and machine learning, the more fundamental object of interest is the empirical process $\left\{G_{n}(f)\right\}_{f \in \mathcal{F}}$ over a class of functions $\mathcal{F}$, defined in terms of an i.i.d. sequence $X_{1}, X_{2}, \ldots \sim \mu$ as
$$
G_{n}(f):=\sqrt{n}\left\{\mu_{n} f-\mu f\right\}, \quad \quad \mu_{n}=\frac{1}{n} \sum_{k=1}^{n} f\left(X_{k}\right) .
$$
Understanding the supremum of the empirical process determines the rate of convergence of the law of large numbers uniformly over a class of functions $\mathcal{F}$, and thereby the performance of many types of statistical estimators. Similar problems arise at a fundamental level in the geometry of Banach spaces, in combinatorial set theory, and in many other applications.

That empirical processes are closely related to Gaussian processes is expressed by the following immediate consequence of the multivariate CLT.

Lemma 7.1 (Central limit theorem). For any $f_{1}, \ldots, f_{k} \in \mathcal{F}$, we have
$$
\left(G_{n}\left(f_{1}\right), \ldots, G_{n}\left(f_{k}\right)\right) \Longrightarrow\left(Z\left(f_{1}\right), \ldots, Z\left(f_{k}\right)\right) \text { in distribution } \quad \text { as } n \rightarrow \infty,
$$
where $\{Z(f)\}_{f \in \mathcal{F}}$ is the Gaussian process with $\operatorname{Cov}[Z(f), Z(g)]=\operatorname{Cov}_{\mu}[f, g]$.
In view of the central limit theorem, we expect that the empirical process $\left\{G_{n}(f)\right\}_{f \in \mathcal{F}}$ should in some sense behave like the Gaussian process $\{Z(f)\}_{f \in \mathcal{F}}$ when $n$ is sufficiently large. In particular, as the natural metric for the Gaussian process is given by $d(f, g)=\operatorname{Var}_{\mu}[f-g]^{1 / 2}$, we might hope to control the supremum of the empirical process by chaining with respect to $d$. Of course, the empirical process is not actually Gaussian for finite $n$, but the Azuma-Hoeffding inequality (Lemma 3.6) ensures that the empirical process
is subgaussian with respect to the metric $d_{\infty}(f, g)=\|f-g\|_{\infty}$. We can therefore directly control the supremum of the empirical process by chaining with respect to the uniform metric (indeed, we have already seen this approach in action in Example 5.28!) The problem with this approach is that the uniform metric $d_{\infty}$ can be much larger than the $L^{2}(\mu)$-metric $d$ in many cases, so that we can incur an enormous loss of efficiency in controlling the empirical process as compared to the limiting Gaussian process. Let us give a simple illustration of a setting where this issue arises in a dramatic fashion.

Example 7.2. Let $X_{1}, X_{2}, \ldots$ be an i.i.d. sequence of real-valued random variables with distribution $\mu$. By the law of large numbers, the empirical distribution function $\left.\left.F_{n}(x)=\mu_{n}(]-\infty, x\right]\right)$ converges a.s. to the distribution function $F(x)=\mu(]-\infty, x])$ for every $x \in \mathbb{R}$. However, Glivenko and Cantelli proved already in 1933 that the convergence is even uniform in $x$ :
$$
\left\|F_{n}-F\right\|_{\infty} \xrightarrow{n \rightarrow \infty} 0 \quad \text { a.s. }
$$
To understand this phenomenon (as well as the rate of convergence at which this happens), we must understand the supremum of the empirical process
$$
\sup _{f \in \mathcal{F}}\left|\mu_{n} f-\mu f\right|=\frac{1}{\sqrt{n}} \sup _{f \in \mathcal{F}}\left|G_{n}(f)\right|
$$
over the class of indicators $\mathcal{F}=\left\{\mathbf{1}_{]-\infty, x]}: x \in \mathbb{R}\right\}$. Now note that
$$
\left\|\mathbf{1}_{]-\infty, x]}-\mathbf{1}_{]-\infty, x^{\prime}\right]}\right\|_{\infty}=1 \quad \text { whenever } x \neq x^{\prime} .
$$
Thus evidently $N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)=\infty$ for every $\varepsilon<1$ ! In particular, we see that no chaining argument with respect to the uniform metric can ever capture the uniform convergence of the empirical process over the class $\mathcal{F}$, or for that matter over any other infinite class of (indicators of) sets. On the other hand, it is not difficult to see that the covering numbers $N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)$ are small, and thus the Gaussian process $\{Z(f)\}_{f \in \mathcal{F}}$ is easily controlled by chaining.

It should be evident from the above discussion that a direct application of the methods that we developed so far to control the suprema of random processes fails to capture the behavior of empirical processes. In order to obtain better control of empirical processes, we must understand in what sense the behavior of such processes is similar to that of the Gaussian limit. In this chapter, we will develop methods to "bring out the Gaussian nature" of empirical processes and to control the resulting inequalities.

\subsection*{7.1 The symmetrization method}

One of the most fundamental approaches to bringing out the Gaussian nature of empirical processes is through the method of symmetrization. To understand this idea behind this method, let us begin with a (very) informal discussion of "why the central limit theorem works."

Let us fix a bounded function $f$, and consider the sum $\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}$. As this sum contains $n$ terms of order 1 each, this quantity could be as large as $\sim n$ in the worst case. However, the typical situation is quite different: the central limit theorem states that the sum is only of order $\sqrt{n}$ in probability! Of course, the reason for this is clear. In order for the sum to be of order $n$, most of the terms in the sum must have the same sign so that their contributions add up. But as the terms in the sum are independent and centered, they are highly unlikely to all be of the same sign; to the contrary, there will typically be many terms of opposite sign, so that most of the terms in the sum cancel rather than adding up. This cancellation between terms of different sign accounts for the major reduction in scale from $O(n)$ to only $O(\sqrt{n})$.

The cancellation of terms of different signs proves to be the key mechanism of the central limit theorem: it is the aggregate effect of random signs that leads to Gaussian behavior. The remaining features of the distribution $\mu$ are only relevant to the limiting behavior to the extent that they determine the scale of the Gaussian (i.e., its variance). This suggests that in order to bring out the Gaussian nature of the empirical process, we should somehow isolate the random signs in such a manner that we can apply the machinery developed in the previous chapters only to the "Gaussian part" of the empirical process. The method of symmetrization achieves precisely this aim.

Lemma 7.3 (Symmetrization). Let $X_{1}, \ldots, X_{n}$ be i.i.d. random variables in $\mathbb{X}$ with distribution $\mu$, and let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. Then
$$
\begin{aligned}
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right|\right] & \leq \mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n} \varepsilon_{k}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}\right|\right] \\
& \leq 2 \mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right|\right],
\end{aligned}
$$
where $Y_{1}, \ldots, Y_{n}$ is an independent copy of $X_{1}, \ldots, X_{n}$, and $\varepsilon_{1}, \ldots, \varepsilon_{n}$ are i.i.d. symmetric Bernoulli random variables independent of $X, Y$.

Proof. As $\mu f=\mathbf{E}\left[f\left(Y_{k}\right) \mid X_{1}, \ldots, X_{n}\right]$, Jensen's inequality yields
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right|\right] \leq \mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}\right|\right] .
$$
But note that $f\left(X_{k}\right)-f\left(Y_{k}\right)$, being a symmetric random variable (hence the name symmetrization!), has the same law as $\varepsilon_{k}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}$. This implies
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}\right|\right]=\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\sum_{k=1}^{n} \varepsilon_{k}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}\right|\right],
$$
which proves the first inequality. The second inequality follows readily using $f\left(X_{k}\right)-f\left(Y_{k}\right)=f\left(X_{k}\right)-\mu f-\left\{f\left(Y_{k}\right)-\mu f\right\}$ and the triangle inequality. \(\square\)

Let us consider what we have achieved. Define the process
$$
Z_{n}(f)=\frac{1}{\sqrt{n}} \sum_{k=1}^{n} \varepsilon_{k}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\} .
$$
At first sight, this process seems no more useful than the empirical process $G_{n}(f)$ : the best we can do is still to apply the Azuma-Hoeffding inequality, which shows that $\left\{Z_{n}(f)\right\}_{f \in \mathcal{F}}$ is subgaussian with respect to the uniform norm. However, this is not the right way to bound the supremum of $Z_{n}(f)$. What we have accomplished here is to isolate the behavior of the signs: the random signs $\varepsilon_{k}$ are independent of the remaining randomness in the problem. We should therefore apply our machinery conditionally on $X, Y$, so that only the "Gaussian part" of the process remains. If we apply the Azuma-Hoeffding inequality conditionally on $X, Y$, we find that the process $\left\{Z_{n}(f)\right\}_{f \in \mathcal{F}}$ is subgaussian with respect to the random metric $d_{n}$ on $\mathcal{F}$ defined by
$$
d_{n}(f, g):=\left[\frac{1}{n} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-g\left(X_{k}\right)-f\left(Y_{k}\right)+g\left(Y_{k}\right)\right\}^{2}\right]^{1 / 2} .
$$
To interpret this metric, note that by the law of large numbers
$$
\lim _{n \rightarrow \infty} d_{n}(f, g)=\mathbf{E}\left[\left\{f\left(X_{1}\right)-g\left(X_{1}\right)-f\left(Y_{1}\right)+g\left(Y_{1}\right)\right\}^{2}\right]^{1 / 2}=2 \operatorname{Var}_{\mu}[f-g]^{1 / 2}
$$
which is none other (up to a constant factor) than the natural metric $d$ for the limiting Gaussian process $Z(f)$ ! Thus the symmetrization method isolates precisely in what sense the empirical process approximates the Gaussian process $Z(f)$ : by Lemma 7.3, controlling the supremum of the empirical process $G_{n}(f)$ is equivalent to controlling the supremum of a process that is subgaussian for an empirical approximation to the natural metric of $Z(f)$.

Once the symmetrization argument has been understood, we can apply all the machinery developed in the previous chapters conditionally on $X, Y$. For example, applying Corollary 5.25 conditionally yields
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|G_{n}(f)\right|\right] \lesssim \mathbf{E}\left[\int_{0}^{\infty} \sqrt{\log N\left(\mathcal{F}, d_{n}, \varepsilon\right)} d \varepsilon\right] .
$$
This is a vast improvement over the analogous bound with $N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)$ that would be obtained by a direct application of Azuma-Hoeffding to $G_{n}(f)$. At the same time, the fact that we have to deal with a random metric $d_{n}$ is a nontrivial complication: to control the covering numbers $N\left(\mathcal{F}, d_{n}, \varepsilon\right)$ we must understand the random geometry of the metric space $\left(\mathcal{F}, d_{n}\right)$. In the following sections we will develop some tools to deal with this problem.

So far there has been no loss in our estimates except universal constants: Lemma 7.3 has matching upper and lower bounds. In many applications of symmetrization, however, the following bounds prove to be convenient.

Lemma 7.4 (Symmetrization II). Let $X_{1}, \ldots, X_{n}$ be i.i.d. random variables in $\mathbb{X}$ with distribution $\mu$, and let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. Then
$$
\begin{aligned}
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right] & \leq 2 \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right] \\
& \leq \sqrt{2 \pi} \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} g_{k} f\left(X_{k}\right)\right],
\end{aligned}
$$
where $\varepsilon_{1}, \ldots, \varepsilon_{n}$ are i.i.d. symmetric Bernoulli random variables and $g_{1}, \ldots, g_{n}$ are i.i.d. $N(0,1)$ random variables independent of $X$.

Remark 7.5. The symmetrization method has its origin in functional analysis, where symmetric Bernoulli random variables are often referred to as Rademacher variables. Thus the first inequality is called Rademacher symmetrization, while the second inequality is called Gaussian symmetrization.

Proof. It follows exactly as in the proof of Lemma 7.3 that
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right] \leq \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k}\left\{f\left(X_{k}\right)-f\left(Y_{k}\right)\right\}\right] .
$$
Splitting the supremum yields
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right] \leq \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right]+\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left(-\varepsilon_{k}\right) f\left(Y_{k}\right)\right] .
$$
As $\left(\varepsilon_{k}, X_{k}\right)$ has the same distribution as $\left(-\varepsilon_{k}, Y_{k}\right)$, the first inequality follows. For the second inequality, as $\mathbf{E}\left[\left|g_{k}\right| \mid \varepsilon_{1}, \ldots, \varepsilon_{n}, X_{1}, \ldots, X_{n}\right]=\sqrt{2 / \pi}$, we have
$$
\begin{aligned}
\sqrt{\frac{2}{\pi}} \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right] & =\mathbf{E}\left[\sup _{f \in \mathcal{F}} \mathbf{E}\left[\sum_{k=1}^{n} \varepsilon_{k}\left|g_{k}\right| f\left(X_{k}\right) \mid \varepsilon, X\right]\right] \\
& \leq \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k}\left|g_{k}\right| f\left(X_{k}\right)\right] .
\end{aligned}
$$
But as $g_{k}$ is symmetric, $\varepsilon_{k}\left|g_{k}\right|$ has the same law as $g_{k}$, and we are done. \(\square\)

Lemma 7.4 has two advantages. First, the natural random metric associated with the symmetrized process is the $L^{2}\left(\mu_{n}\right)$-metric
$$
\|f-g\|_{L^{2}\left(\mu_{n}\right)}=\left[\frac{1}{n} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-g\left(X_{k}\right)\right\}^{2}\right]^{1 / 2},
$$
which is often easier to control than the metric $d_{n}$ defined above (while the latter is more precise, in most applications Lemma 7.4 suffices). Second, here
we see that we can even control the supremum of the empirical process by the supremum of a true Gaussian process (conditionally on $X$ ), not just by a subgaussian process. This is conceptually pleasing, but does not make any difference in most applications: upper bounds using chaining work just as well for Gaussian processes as for subgaussian processes. We have used the Gaussian property much more heavily in deriving lower bounds; however, the Gaussian symmetrization is not necessarily sharp, so that we cannot derive lower bounds in this manner without further work (see, however, Problems 7.1 and 7.2 below for situations where one can implement this idea).

We conclude this section by noting that we can use symmetrization not only to bound the expectated supremum of the empirical process, but also its tail probabilities. The following simple tool provides one way to do this.

Lemma 7.6 (Panchenko). Let $X, Y$ be random variables such that
$$
\mathbf{E}[\Phi(X)] \leq \mathbf{E}[\Phi(Y)]
$$
for every increasing convex function $\Phi$. If
$$
\mathbf{P}[Y \geq t] \leq c_{1} e^{-c_{2} t^{\alpha}} \quad \text { for all } t \geq 0
$$
for some $c_{1}, \alpha \geq 1$ and $c_{2}>0$, then
$$
\mathbf{P}[X \geq t] \leq c_{1} e^{1-c_{2} t^{\alpha}} \quad \text { for all } t \geq 0 \text {. }
$$
Proof. As $x \mapsto \Phi\left(x_{+}^{\alpha}\right)$ is increasing and convex for every $\alpha \geq 1$, it suffices to consider the case $\alpha=1$. Applying the assumption to $\Phi(x)=(x-t)_{+}$yields
$$
\int_{t}^{\infty} \mathbf{P}[X \geq s] d s \leq \int_{t}^{\infty} \mathbf{P}[Y \geq s] d s \leq \frac{c_{1}}{c_{2}} e^{-c_{2} t} \quad \text { for all } t \geq 0
$$
Thus we have
$$
\mathbf{P}[X \geq t] \leq \frac{1}{a} \int_{t-a}^{t} \mathbf{P}[X \geq s] d s \leq \frac{e^{c_{2} a}}{c_{2} a} c_{1} e^{-c_{2} t} \quad \text { for all } t \geq a .
$$
Choosing the optimal value $a=1 / c_{2}$ yields the result for $t \geq 1 / c_{2}$, while the result holds trivially for $t \leq 1 / c_{2}$ as then $c_{1} e^{1-c_{2} t}>1 \geq \mathbf{P}[X \geq t]$. \(\square\)

Using this lemma, we readily obtain the following symmetrization bound.
Corollary 7.7 (Symmetrization tail bound). Suppose that
$$
\mathbf{P}\left[2 \sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right) \geq K+t\right] \leq c_{1} e^{-c_{2} t^{2}} \quad \text { for all } t \geq 0
$$
for some constants $c_{1} \geq 1$ and $c_{2}, K \geq 0$. Then
$$
\mathbf{P}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\} \geq K+t\right] \leq 3 c_{1} e^{-c_{2} t^{2}} \quad \text { for all } t \geq 0 .
$$

Proof. The identical proof to Lemma 7.4 shows that
$$
\mathbf{E}\left[\Phi\left(\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right)\right] \leq \mathbf{E}\left[\Phi\left(2 \sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right)\right]
$$
for any increasing convex function $\Phi$. It remains to apply Lemma 7.6. \(\square\)

Corollary 7.7 can now be used in conjunction with results such as Theorem 5.29 to obtain tail bounds for the empirical process in terms of chaining.

\section*{Problems}
7.1 (Rademacher and Gaussian processes). Let $T \subseteq \mathbb{R}^{n}$. In the proof of Lemma 7.4, we have seen that we can always bound
$$
r(T):=\mathbf{E}\left[\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k}\right] \lesssim \mathbf{E}\left[\sup _{t \in T} \sum_{k=1}^{n} g_{k} t_{k}\right]=: g(T),
$$
where $\varepsilon_{1}, \ldots, \varepsilon_{n}$ are i.i.d. symmetric Bernoulli and $g_{1}, \ldots, g_{n}$ are i.i.d. $N(0,1)$. Unfortunately, the converse inequality does not hold in general.
\begin{itemize}
\item[a.] Show for $T=\left\{t \in \mathbb{R}^{n}:\|t\|_{1} \leq 1\right\}$ that $r(T) \sim 1$ and $g(T) \sim \sqrt{2 \log n}$.
\item[b.] Evidently $r(T)$ can be small for two distinct reasons: either because $g(T)$ is small, or because the $\ell_{1}$-diameter $\sup _{t \in T}\|t\|_{1}$ is small. Combine these as follows: if $T \subseteq T_{1}+T_{2}$ with $g\left(T_{1}\right) \leq a$ and $\sup _{t \in T_{2}}\|t\|_{1} \leq a$, then $r(T) \lesssim a$.
\end{itemize}
A deep result, conjectured by Talagrand and proved by Bednorz and Latała, shows that this idea captures completely the behavior of the Rademacher process: if $r(T) \leq a$, then $T \subseteq T_{1}+T_{2}$ for some $T_{1}, T_{2}$ such that $g\left(T_{1}\right) \leq c a$ and $\sup _{t \in T_{2}}\|t\|_{1} \leq c a$. This result is proved by a very sophisticated form of the generic chaining method, and is beyond our scope.

In the example of part a., $r(T)$ and $g(T)$ are apart by a factor $\sim \sqrt{\log n}$. It turns out that this is the worst case situation: we always have
$$
r(T) \lesssim g(T) \lesssim r(T) \sqrt{\log n} .
$$
This could be deduced from Bednorz and Latała, but we give a direct proof.
\begin{itemize}
\item[c.] Show that if $\left|a_{1}\right|, \ldots,\left|a_{n}\right| \leq 1$, then
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k} a_{k}\right] \leq \mathbf{E}\left[\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k}\right] .
$$
Hint: $\left(a_{1}, \ldots, a_{n}\right) \mapsto \mathbf{E}\left[\sup _{t \in T} \sum_{k=1}^{n} \varepsilon_{k} t_{k} a_{k}\right]$ is convex.
\item[d.] Conclude that $g(T) \lesssim r(T) \sqrt{\log n}$.
\end{itemize}

We have seen above that in general, the supremum of a Rademacher process and a Gaussian process can be far apart. However, in the context of the symmetrization Lemma 7.4, the situation should be much better than in the general case: here the supremum is taken over the random set $T=\left\{\left(f\left(X_{1}\right), \ldots, f\left(X_{n}\right)\right): f \in \mathcal{F}\right\}$. Informally speaking, the typical magnitude of the $\ell_{1}$-norm of an element of this set is of order $n$, so we expect that $r(T)$ can be small only if $g(T)$ is small. Let us try to prove such a result.
\begin{itemize}
\item[e.] Provided $\left\{\varepsilon_{1}, \ldots, \varepsilon_{k}\right\},\left\{g_{1}, \ldots, g_{k}\right\},\left\{X_{1}, \ldots, X_{k}\right\}$ are independent, show
$$
\begin{aligned}
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} g_{k} f\left(X_{k}\right)\right] & \leq \int_{0}^{\infty} \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} \mathbf{1}_{\left|g_{k}\right| \geq x} f\left(X_{k}\right)\right] d x \\
& =\int_{0}^{\infty} \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{\left|\left\{k \leq n:\left|g_{k}\right| \geq x\right\}\right|} \varepsilon_{k} f\left(X_{k}\right)\right] d x .
\end{aligned}
$$
Hint: use $\left|g_{k}\right|=\int_{0}^{\infty} \mathbf{1}_{\left|g_{k}\right| \geq x} d x$.
\item[f.] Let $\varphi: \mathbb{R}_{+} \rightarrow \mathbb{R}_{+}$be a concave increasing function. Suppose that
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right] \leq \varphi(n) \quad \text { for all } n \geq 1 .
$$
Show that
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} g_{k} f\left(X_{k}\right)\right] \leq \int_{0}^{\infty} \varphi\left(n \mathbf{P}\left[\left|g_{1}\right| \geq x\right]\right) d x \quad \text { for all } n \geq 1 .
$$
In particular, if we choose $\varphi(n)=c n^{\alpha}$ for $\frac{1}{2} \leq \alpha<1$, then we can control the Gaussian and Rademacher symmetrizations by the same rate.
\end{itemize}
7.2 (The Glivenko-Cantelli theorem). Let $X_{1}, X_{2}, \ldots$ be i.i.d. random variables with distribution $\mu$ on a measurable space $\mathbb{X}$, and let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. For simplicity, we will assume throughout this problem that the class $\mathcal{F}$ is uniformly bounded (and, as we have implicitly assumed throughout these notes, that the suprema we will encounter are measurable). The class of functions $\mathcal{F}$ is said to be $\mu$-Glivenko-Cantelli if
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\frac{1}{n} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)-\mu f\right\}\right|\right] \xrightarrow{n \rightarrow \infty} 0 .
$$
Technically speaking, such a class is called weak Glivenko-Cantelli, as opposed to the strong Glivenko-Cantelli property that requires a.s. convergence.
\begin{itemize}
\item[a.] Show that the weak Glivenko-Cantelli property implies the strong Glivenko-Cantelli property in the setting of this problem (of uniformly bounded $\mathcal{F}$ ).
Hint: use a suitable concentration inequality and Borel-Cantelli.
\end{itemize}

Symmetrization is a key tool to understand Glivenko-Cantelli classes. Let $\varepsilon_{1}, \varepsilon_{2}, \ldots$ and $g_{1}, g_{2}, \ldots$ be i.i.d. Rademacher and Gaussian variables as usual.
\begin{itemize}
\item[b.] Show that $\mathcal{F}$ is Glivenko-Cantelli if and only if
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\frac{1}{n} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right|\right] \xrightarrow{n \rightarrow \infty} 0 .
$$
Hint: use $\left|\sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right| \leq\left|\sum_{k=1}^{n} \varepsilon_{k}\left\{f\left(X_{k}\right)-\mu f\right\}\right|+\|f\|_{\infty}\left|\sum_{k=1}^{n} \varepsilon_{k}\right|$.
\item[c.] In the previous problem we discussed a method to reverse the inequality between Rademacher and Gaussian symmetrization. In the present setting it will be useful to prove the following related inequality: for any $M \geq 0$
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\frac{1}{n} \sum_{k=1}^{n} g_{k} f\left(X_{k}\right)\right|\right] \leq \frac{\|\mathcal{F}\|_{\infty}}{M}+M \mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\frac{1}{n} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right|\right] .
$$
Hint: insert $1=\mathbf{1}_{\left|g_{k}\right| \leq M}+\mathbf{1}_{\left|g_{k}\right|>M}$ inside the Gaussian symmetrization.
\item[d.] Show that $\mathcal{F}$ is Glivenko-Cantelli if and only if
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}}\left|\frac{1}{n} \sum_{k=1}^{n} g_{k} f\left(X_{k}\right)\right|\right] \xrightarrow{n \rightarrow \infty} 0 .
$$
We are now ready to give a necessary and sufficient condition for the Glivenko-Cantelli propery in terms of the random geometry of the set $\mathcal{F}$ : we claim that $\mathcal{F}$ is Glivenko-Cantelli if and only if the following condition (*) holds:
$$
\frac{\log N\left(\mathcal{F},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right)}{n} \xrightarrow{n \rightarrow \infty} 0 \quad \text { in probability } \quad \text { for every } \varepsilon>0 .
$$
Here $\mu_{n}$ denotes the empirical measure of $X_{1}, \ldots, X_{n}$.
\item[e.] Show that condition $(*)$ is sufficient for the Glivenko-Cantelli property. Hint: use Lemma 5.7.
\item[f.] Show that condition (*) is necessary for the Glivenko-Cantelli property. Hint: use Sudakov's inequality.
\end{itemize}
7.3 (Self-normalized sums). Consider independent Gaussian random variables $X_{1}, \ldots, X_{n}$ with $\mathbf{E}\left[X_{i}\right]=0$ and $\operatorname{Var}\left[X_{i}\right]=\sigma_{i}^{2}$. Obviously we have
$$
\mathbf{P}\left[\sum_{i=1}^{n} X_{i} \geq t\left\{\sum_{i=1}^{n} \sigma_{i}^{2}\right\}^{1 / 2}\right] \leq e^{-t^{2} / 2} \quad \text { for all } t \geq 0 .
$$
Can one obtain similar inequalities when the variables $X_{i}$ are not Gaussian? By Azuma's inequality (Lemma 3.7), we obtain the same result if $X_{i}$ is $\sigma_{i}^{2}$ -subgaussian. However, for general random variables, there is no hope to obtain
such an inequality. Indeed, if the variables $X_{i}$ have heavy tails, for example, then clearly the sum cannot have a Gaussian tail for large $t$.

Remarkably, there is a method to obtain Gaussian inequalities of this type that works without any tail assumption on the random variables! The key idea is to choose a random normalization that plays the role of the sum of the variances in the Gaussian case. We then say the sum is self-normalized.
\begin{itemize}
\item[a.] Consider first the simplest case of independent random variables $X_{i}$ that all have symmetric distributions. Show that
$$
\mathbf{P}\left[\sum_{i=1}^{n} X_{i} \geq t\left\{\sum_{i=1}^{n} X_{i}^{2}\right\}^{1 / 2}\right] \leq e^{-t^{2} / 2} \quad \text { for all } t \geq 0 .
$$
Hint: apply Hoeffding's inequality conditionally.
\item[b.] Prove the following consequence of Lemma 7.6: if $c_{1} \geq 1, c_{2}>0$ are constants and $X, Y, Z$ are random variables such that $Y$ is nonnegative and
$$
\mathbf{P}[X \geq \sqrt{t Y}] \leq c_{1} e^{-c_{2} t} \quad \text { for all } t \geq 0,
$$
then
$$
\mathbf{P}[\mathbf{E}[X \mid Z] \geq \sqrt{t \mathbf{E}[Y \mid Z]}] \leq c_{1} e^{1-c_{2} t} \quad \text { for all } t \geq 0 .
$$
Hint: use $\sqrt{t Y}=\inf _{a>0}\{t / 2 a+a Y / 2\}$.
\item[c.] Let $X_{1}, \ldots, X_{n}$ be any independent random variables with $\mathbf{E}\left[X_{i}\right]=0$ and $\mathbf{E}\left[X_{i}^{2}\right]=\sigma_{i}^{2}$. Prove the following self-normalized inequality:
$$
\mathbf{P}\left[\sum_{i=1}^{n} X_{i} \geq t\left\{\sum_{i=1}^{n}\left(X_{i}^{2}+\sigma_{i}^{2}\right)\right\}^{1 / 2}\right] \leq e^{1-t^{2} / 2} \quad \text { for all } t \geq 0 .
$$
\end{itemize}
7.4 (The contraction principle). Let $g_{1}, \ldots, g_{n}$ be i.i.d. $N(0,1)$. Consider
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} g_{i} t_{i}\right]
$$
for a subset $T \subseteq \mathbb{R}^{n}$. In the best case $T=\{-t, t\}$, the magnitude of this quantity is of order $\sqrt{n}$. We informally view this rate as arising from cancellation of terms in the sum with opposite signs. When the set $T$ is "large," however, this quantity can be much larger than $\sqrt{n}$ as the supremum can cancel some of the signs. For example, in the extreme case that $T=\{-1,1\}^{n}$, we can cancel the signs exactly and the above quantity is of order $n$.

The above dicussion suggests that a class $T$ with "less variability" should lead to a smaller Gaussian supremum. One simple result along these lines is
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} g_{i}\left|t_{i}\right|\right] \leq \mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} g_{i} t_{i}\right] .
$$
This statment is an easy consequence of Slepian's inequality.
\begin{itemize}
\item[a.] Prove the above bound.
\end{itemize}

We now turn our attention to the Rademacher process
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} \varepsilon_{i} t_{i}\right] .
$$
Is there an analogue for the Rademacher process of the property proved in part a.? It is not immediately clear how to proceed, as there is no Slepian inequality for Rademacher processes (in fact, the absence of such an inequality presents a major challenge in the deeper understanding of such processes!) However, there is a less powerful comparison inequality for Rademacher processes, called the contraction principle, that can sometimes play an analogous role to Slepian's inequality in this setting. We develop it presently.
\begin{itemize}
\item[b.] Let $T$ be a bounded subset of $\mathbb{R}^{2}$, and let $\varphi: \mathbb{R} \rightarrow \mathbb{R}$ be 1-Lipschitz. Prove
$$
\sup _{t \in T}\left\{t_{1}+\varphi\left(t_{2}\right)\right\}+\sup _{t \in T}\left\{t_{1}-\varphi\left(t_{2}\right)\right\} \leq \sup _{t \in T}\left\{t_{1}+t_{2}\right\}+\sup _{t \in T}\left\{t_{1}-t_{2}\right\} .
$$
\item[c.] Let $\varphi_{i}: \mathbb{R} \rightarrow \mathbb{R}$ be 1-Lipschitz for $i \leq n$. Prove the contraction principle
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} \varepsilon_{i} \varphi_{i}\left(t_{i}\right)\right] \leq \mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} \varepsilon_{i} t_{i}\right] .
$$
Hint: apply the previous part conditionally on $\varepsilon_{1}, \ldots, \varepsilon_{i-1}, \varepsilon_{i+1}, \ldots, \varepsilon_{n}$.
\item[d.] Deduce the Rademacher analogue of the above Gaussian inequality:
$$
\mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} \varepsilon_{i}\left|t_{i}\right|\right] \leq \mathbf{E}\left[\sup _{t \in T} \sum_{i=1}^{n} \varepsilon_{i} t_{i}\right] .
$$
\item[e.] Let $\mathcal{F}$ be a uniformly bounded class of functions with $\|f\|_{\infty} \leq M$ for all $f \in \mathcal{F}$. In various applications, it proves to be important to control the empirical process over the family of squares $f^{2}$. Show that
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n}\left\{f\left(X_{k}\right)^{2}-\mu\left(f^{2}\right)\right\}\right] \leq 4 M \mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{k=1}^{n} \varepsilon_{k} f\left(X_{k}\right)\right],
$$
so that it is possible to control the empirical process using the covering numbers of $\mathcal{F}$ itself (rather than the covering numbers of $\mathcal{F}^{2}=\left\{f^{2}: f \in \mathcal{F}\right\}$ that would arise from a direct application of symmetrization).
\end{itemize}

Let us note that with a bit more work, we can also deduce a version of the contraction principle that makes it possible to obtain tail bounds by including a convex function as we did for symmetrization in the proof of Corollary 7.7.

\subsection*{7.2 Vapnik-Chervonenkis combinatorics}

In the previous section, we saw that we can bound using symmetrization
$$
\mathbf{E}\left[\sup _{f \in \mathcal{F}} G_{n}(f)\right] \lesssim \mathbf{E}\left[\int_{0}^{\infty} \sqrt{\log N\left(\mathcal{F},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right)} d \varepsilon\right] .
$$
This is a vast improvement over the result that we would have obtained by chaining directly using the Azuma-Hoeffding inequality, in which case the covering number would be replaced by the much larger quantity $N\left(\mathcal{F},\left\|_{\cdot} \cdot\right\|_{\infty}, \varepsilon\right)$. The difficulty in applying the above bound, however, is that we must control the random covering numbers $N\left(\mathcal{F},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right)$. Unfortunately, it is often difficult to obtain bounds that exploit the specific structure of the random geometry of $\left(\mathcal{F}, L^{2}\left(\mu_{n}\right)\right)$. We therefore concentrate on the intermediate problem of controlling the random covering numbers uniformly:
$$
N\left(\mathcal{F},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right) \leq\left\|N\left(\mathcal{F},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right)\right\|_{\infty} \leq N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) .
$$
At first sight, one might expect that uniform control of the random covering numbers would essentially reduce to covering in the uniform norm, as all the structure of the original distribution $\mu$ is lost. Surprisingly, this intuition proves to be incorrect: in many cases, the combinatorial structure of the class $\mathcal{F}$ makes it possible to control its uniform covering numbers very effectively, while covering in the uniform norm leads to useless bounds. We have seen in Example 7.2 that the latter difficulty already arises in an extreme manner for classes of indicator functions. We therefore begin in this section by investigating this situation: that is, we will assume that $\mathcal{F}=\left\{\mathbf{1}_{C}: C \in \mathcal{C}\right\}$ for a class of sets $\mathcal{C}$. Such problems are of significant interest in their own right in many applications, and also serve to illustrate the ideas that we are about to develop in the simplest possible setting. In the following section, we will extend these ideas to general classes of functions.

As we will be working exclusively with sets in this section, we will simplify our notation by implicitly identifying sets and their indicator functions; in particular, we denote by $(\mathcal{C},\|\cdot\|)$ the class of sets $\mathcal{C}$ with the metric $\left\|\mathbf{1}_{C}-\mathbf{1}_{C^{\prime}}\right\|$. Let us begin by recalling the difficulty with using the uniform norm: clearly $\left\|\mathbf{1}_{C}-\mathbf{1}_{C^{\prime}}\right\|_{\infty}=1$ whenever $C \neq C^{\prime}$, so a moment's reflection will show that
$$
N\left(\mathcal{C},\|\cdot\|_{\infty}, \varepsilon\right)=|\mathcal{C}| \quad \text { for } \varepsilon<1 .
$$
As $|\mathcal{C}|=\infty$ in most cases of interest, this is useless. How can symmetrization beat this limitation? In fact, symmetrization can help us in two distinct ways:
\begin{itemize}
\item[1.] The symmetrized bound requires covering only in $L^{2}$ rather than $L^{\infty}$.
\item[2.] The symmetrized bound involves only norms supported on the finite set $\operatorname{supp} \mu_{n}=\left\{X_{1}, \ldots, X_{n}\right\}$ rather than the entire space $\mathbb{X}$.
\end{itemize}

The combination of these two ideas will lead to a powerful machinery to control the covering numbers in the symmetrization bound. In order to gain insight into the roles played by each of these ideas, we will begin by disregarding the first point completely and see how far we can get by exploiting only the reduction in complexity provided by the second point. Once this idea has been understood, we will return to the first point and show how it can be exploited to further reduce the complexity of the problem.

In order to exploit the reduction of the underlying space to a finite set, let us bound the random covering numbers in the most naive manner possible:
$$
N\left(\mathcal{C},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right) \leq N\left(\mathcal{C},\|\cdot\|_{L^{\infty}\left(\mu_{n}\right)}, \varepsilon\right)=\left|\mathbb{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right| .
$$
As $\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}$ consists of subsets of at most $n$ points, the above quantity is bounded by at most $2^{n}$. Thus this naive bound already improves over covering in the uniform norm on the entire space $\mathbb{X}!$ Unfortunately, bounding the covering number by $2^{n}$ does not lead to any nontrivial result. Indeed, as the diameter of the set $\mathcal{C}$ is bounded by one, we can estimate
$$
\mathbf{E}\left[\sup _{C \in \mathcal{C}} G_{n}(C)\right] \lesssim \mathbf{E}\left[\sqrt{\log \left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right|}\right] \lesssim \sqrt{n},
$$
which we could have seen immediately from the definition of the empirical process (as $\left\|G_{n}(C)\right\|_{\infty} \leq \sqrt{n}$ ). Of course, we cannot expect anything better at this level of generality: if $\mathcal{C}$ is the class of all (measurable) subsets of $\mathbb{X}$, then clearly $\sup _{C \in \mathcal{C}} G_{n}(C)=\sqrt{n}$ for any nonatomic measure $\mu$. In order to obtain nontrivial result, we must exploit the structure of the set $\mathcal{C}$. Remarkably, it turns out that in many cases the quantity $\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right|$ is much smaller than $2^{n}$. Before we attempt to understand this phenomenon in a general setting, let us develop some intuition in two illuminating examples.

Example 7.8 (The empirical distribution function). Let us revisit the setting of Example 7.2 where $\mathbb{X}=\mathbb{R}$ and $\mathcal{C}=\{ ]-\infty, x]: x \in \mathbb{R}\}$. Clearly
$$
\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}=\left\{\left\{X_{(n)}, \ldots, X_{(k)}\right\}: k=1, \ldots, n\right\} \cup\{\varnothing\},
$$
where $X_{(1)} \geq \cdots \geq X_{(n)}$ is the decreasing rearrangement of $X_{1}, \ldots, X_{n}$. Thus we have shown in this case that $\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right| \leq n+1$, which is much smaller than $2^{n}$ ! In particular, this implies the nontrivial result
$$
\mathbf{E}\left\|F_{n}-F\right\|_{\infty}=\frac{1}{\sqrt{n}} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|G_{n}(C)\right|\right] \lesssim \sqrt{\frac{\log n}{n}} .
$$
It turns out that the rate that we obtained here is not optimal: we lost a logarithmic factor when we bounded the $L^{2}\left(\mu_{n}\right)$-covering number by the $L^{\infty}\left(\mu_{n}\right)$-covering number. This inefficiency will be addressed later in this section. Nonetheless, the simple argument given here already suffices to prove the classical Glivenko-Cantelli theorem discussed in Example 7.2 (it is left as an exercise to deduce a.s. convergence from convergence of the mean using McDiarmid's inequality and the Borel-Cantelli lemma).

Example 7.9 (Rectangles). Let $\mathbb{X}=\mathbb{R}^{2}$ and let
$$
\mathcal{C}=\{[a, b] \times[c, d]: a \leq b, c \leq d\}
$$
be the class of axis-parallel rectangles. We claim that in this case
$$
\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right| \leq n^{4} .
$$
To see why this is the case, let us use a simple counting argument. Fix a configuration of points $X_{1}, \ldots, X_{n}$. To every rectangle $C \in \mathcal{C}$, we can associate uniquely another rectangle $C^{\prime}$ that is the smallest rectangle such that $C \cap$ $\left\{X_{1}, \ldots, X_{n}\right\}=C^{\prime} \cap\left\{X_{1}, \ldots, X_{n}\right\}$. This is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-216.jpg?height=257&width=1060&top_left_y=716&top_left_x=212)
Note that $\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right|$ is equal to the number of minimal rectangles $C^{\prime}$. Each $C^{\prime}$ can be represented by specifying four points in $\left\{X_{1}, \ldots, X_{n}\right\}$, one for each edge. Thus there are at most $n^{4}$ such possibilities. (To be precise, we must account separately for the case $C=\varnothing$; however, as not every 4-tuple of points defines a valid rectangle, the crude upper bound $n^{4}$ is still valid.)

In view of this simple estimate, we can now bound the supremum of the empirical process over rectangles precisely as in the previous example.

It appears in these examples that the quantity $\left|\complement \cap\left\{X_{1}, \ldots, X_{n}\right\}\right|$ somehow captures the number of degrees of freedom of the class $\mathcal{C}$. In the first example there was only one parameter $x \in \mathbb{R}$, and the number of sets was $\sim n$. In the second example there were four parameters $a, b, c, d \in \mathbb{R}$, and the number of sets was $\sim n^{4}$. This is not a coincidence: it is typically the case that a class of sets $\mathcal{C}$ of "dimension" $d$ satisfies $\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right| \sim n^{d}$. To understand this phenomenon for general classes of sets, we must understand how to define an intrinsic notion of "dimension" that does not depend on a parametrization. To this end, we introduce a combinatorial notion of dimension.

Definition 7.10 (Shattering). A set $I \subseteq \mathbb{X}$ is said to be shattered by $\mathcal{C}$ if $\mathcal{C} \cap I=2^{I}$, that is, if for every $J \subseteq I$, there exists $C \in \mathcal{C}$ such that $C \cap I=J$.

Definition 7.11 (VC-dimension). The Vapnik-Chervonenkis dimension or VC-dimension of $\mathcal{C}$ is defined as $\mathrm{vc}(\mathcal{C}):=\sup \{|I|: I$ is shattered by $\mathcal{C}\}$.

In words, $\mathrm{vc}(\mathcal{C})$ is the cardinality of the largest set of points so that we can recover all possible subsets of these points by intersecting with elements of $\mathcal{C}$. Another way to view the VC-dimension $\mathrm{vc}(\mathcal{C})$ is as the largest integer
$n$ such that $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right|=2^{n}$ for some set of points $x_{1}, \ldots, x_{n} \in \mathbb{X}$. If $\mathrm{vc}(\mathcal{C})=\infty$, then it is quite possible that $\left|\mathcal{C} \cap\left\{X_{1}, \ldots, X_{n}\right\}\right| \sim 2^{n}$ for all $n$, and there is nothing nontrivial to be gained from the present approach (at least without exploiting specific properties of the random samples $X_{1}, \ldots, X_{n}$ ). It is not at all obvious at this point, however, that we are any better off in the situation where $\mathrm{vc}(\mathcal{C})<\infty$ : even if $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right|<2^{n}$ for all points $x_{1}, \ldots, x_{n}$, what is preventing us from having, say, $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right| \geq 2^{n / 2}$ ? It is a remarkable combinatorial fact that this situation cannot occur: a class of sets with $\mathrm{vc}(\mathcal{C})=d$ always satisfies $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right| \lesssim n^{d}$.

Lemma 7.12 (Sauer-Shelah). For all $n \geq 1$ and $x_{1}, \ldots, x_{n} \in \mathbb{X}$
$$
\left|\mathfrak{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right| \leq \sum_{k=0}^{\mathrm{vc}(\mathfrak{C})}\binom{n}{k} \leq\left(\frac{e n}{\operatorname{vc}(\mathfrak{C})}\right)^{\mathrm{vc}(\mathfrak{C})} .
$$

The proof of Lemma 7.12 is an exercise in combinatorics: we must find an effective way to count the subsets $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right|$. We will postpone the proof of this result until the end of this section, so that we can focus our attention on its implications for the control of empirical processes. Before we continue down this road, however, it is instructive to verify the validity of the Sauer-Shelah lemma in the two examples discussed above.

Example 7.13 (The empirical distribution function). In the setting of Example 7.8, it is easily seen that $\mathrm{vc}(\mathcal{C})=1$. Indeed, clearly any singleton $\{z\}$ is shattered, as $\{z\} \cap]-\infty, z-1]=\varnothing$ and $\{z\} \cap]-\infty, z]=\{z\}$. On the other hand, no set of two points $\left\{z_{1}, z_{2}\right\}$ is shattered: after all, if $z_{1}<z_{2}$, then the set $\left\{z_{2}\right\}$ cannot be recovered by intersecting with any set in $\mathcal{C}$.

Example 7.14 (Rectangles). In the setting of Example 7.9, we claim that $\mathrm{vc}(\mathcal{C})=4$. It is easy to construct a set of four points that is shattered (for example, $\{(0,1),(0,-1),(1,0),(-1,0)\})$. On the other hand, choose any set $I$ of five points, and let $C$ be the smallest rectangle enclosing $I$. Then at least four points in $I$ touch the boundary of $C$. But any rectangle that contains these four points must necessarily also contain the fifth, so $I$ cannot be shattered.

As can be seen in these examples, the VC-dimension of a class of sets is often easy to compute. The beauty of this notion is that shattered sets, which are "witnesses" to high-dimensional behavior, are very rigid objects, and it is therefore often straightforward to rule out their existence in specific situations. The combinatorial principle expressed by the Sauer-Shelah lemma is consequently a powerful tool not just in theory but also in practice.

Let us now return to the control of the empirical process. By combining the Sauer-Shelah lemma with our symmetrization bound, we immediately obtain
$$
\sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left\{\mu_{n}(C)-\mu(C)\right\}\right] \lesssim \sqrt{\operatorname{vc}(\mathcal{C})} \sqrt{\frac{\log n}{n}},
$$
where the supremum is taken over all probability measures $\mu$ on $\mathbb{X}$. This result shows not only that the law of large numbers holds uniformly over classes of sets $\mathcal{C}$ with finite VC-dimension-a far-reaching generalization of the original result of Glivenko and Cantelli discussed in Example 7.2-but we even obtain a bound on the rate of convergence that is completely independent of the distribution of the underlying independent variables! Classes $\mathcal{C}$ that satisfy this property are called uniform Glivenko-Cantelli classes.

Remark 7.15. The independence of our bounds of the distribution $\mu$ can be both a positive and negative feature. In applications in statistics or machine learning, where only independent samples are available and the underlying distribution $\mu$ is unknown, distribution-free estimates make it possible to evaluate the error of statistical procedures without making any assumptions on the data-generating mechanism. On the other hand, it is certainly possible for a class $\mathcal{C}$ to satisfy the $\mu$-Glivenko-Cantelli property for some distributions $\mu$ and not for others, and the VC-dimension cannot capture this behavior. In such situations, we cannot ignore the law of the samples $X_{1}, \ldots, X_{n}$ : the random geometry must be genuinely understood to obtain nontrivial results. We will encounter an example in which this can be done in Problem 7.10.

Despite that we have obtained a decidedly nontrivial result from a direct application of the Sauer-Shelah lemma, it turns out that this result is not sharp: the optimal rate in the uniform law of large numbers for classes of finite VC-dimension is in fact the usual $1 / \sqrt{n}$ central limit theorem rate! Thus we have apparently picked up an extra factor of order $\sqrt{\log n}$. This origin of this inefficiency does not lie in the Sauer-Shelah lemma: our combinatorial bound
$$
N\left(\mathcal{C},\|\cdot\|_{L^{\infty}\left(\mu_{n}\right)}, \varepsilon\right) \lesssim n^{\mathrm{vc}(\mathcal{C})}
$$
is sharp, as can be seen in Examples 7.8 and 7.9. The problem lies in the very first step of our analysis, where is applied the crude estimate
$$
N\left(\mathcal{C},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right) \leq N\left(\mathcal{C},\|\cdot\|_{L^{\infty}\left(\mu_{n}\right)}, \varepsilon\right) .
$$
The $L^{2}$-covering numbers prove to be much smaller than the $L^{\infty}$-covering numbers: while the latter must necessarily grow with $n$, the former do not depend on $n$ at all! In fact, it turns out that the space ( $\mathcal{C},\|\cdot\|_{L^{2}(\mu)}$ ) has metric dimension $\propto \mathrm{vc}(\mathcal{C})$, uniformly over all probability measures $\mu$.

Theorem 7.16 (Dudley). There is a universal constant $K$ such that
$$
\sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq\left(\frac{K}{\varepsilon}\right)^{K \mathrm{vc}(\mathfrak{C})} \quad \text { for all } \varepsilon<1 .
$$

Where did the dependence on $n$ disappear to? The idea is suprisingly simple. Suppose that $\left\{C_{1}, \ldots, C_{m}\right\}$ is a maximal $\varepsilon$-packing of $\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}\right)$ :
that is, $\left\|\mathbf{1}_{C_{i}}-\mathbf{1}_{C_{j}}\right\|_{L^{2}(\mu)}>\varepsilon$ for all $i \neq j$. If we draw $r$ random samples from $\mu$, then the law of large numbers ensures that we have
$$
\left\|1_{C_{i}}-1_{C_{j}}\right\|_{L^{2}(\mu)} \approx\left\|1_{C_{i}}-1_{C_{j}}\right\|_{L^{2}\left(\mu_{r}\right)} .
$$
Thus if we choose $r$ large enough, then we can ensure that $\left\{C_{1}, \ldots, C_{m}\right\}$ is still an $\varepsilon / 2$-packing of ( $\mathcal{C},\|\cdot\|_{L^{2}\left(\mu_{r}\right)}$ ), and in this case we obtain
$$
N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq N\left(\mathcal{C},\|\cdot\|_{L^{2}\left(\mu_{r}\right)}, \varepsilon / 4\right) \leq N\left(\mathcal{C},\|\cdot\|_{L^{\infty}\left(\mu_{r}\right)}, \varepsilon / 4\right) \lesssim r^{\mathrm{vc}(\mathbb{C})} .
$$
The key insight is now that the number of samples $r$ that we need to draw in order to ensure that this estimate holds depends only on $\varepsilon$ and $m$-the original sample size $n$ of the empirical process is completely irrelevant! In particular, just as we previously exploited the fact that symmetrization reduces the space $\mathbb{X}$ to a finite set $\left\{X_{1}, \ldots, X_{n}\right\}$ of cardinality $n$, we now reduce the size of the space even further by throwing out those points that are not needed to maintain the separation between the sets $C_{i}$. The gain obtained from this reduction accounts precisely for the improvement in Theorem 7.16. This idea, called probabilistic extraction, is made precise by the following lemma. For future reference, we formulate it for general functions rather than sets (see Problem 7.6 for a somewhat sharper bound that is specific to sets).

Lemma 7.17 (Extraction). Let $f_{1}, \ldots, f_{m}$ be functions on $\mathbb{X}$ such that
$$
\left\|f_{i}\right\|_{\infty} \leq 1, \quad\left\|f_{i}-f_{j}\right\|_{L^{2}(\mu)}>\varepsilon \quad \text { for all } 1 \leq i<j \leq m .
$$
Then there exist $r \leq c \varepsilon^{-4} \log m$ points $x_{1}, \ldots, x_{r} \in \mathbb{X}$ such that
$$
\left\|f_{i}-f_{j}\right\|_{L^{2}\left(\mu^{x}\right)}>\varepsilon / 2 \quad \text { for all } 1 \leq i<j \leq m,
$$
where $\mu^{x}:=\frac{1}{r} \sum_{k=1}^{r} \delta_{x_{k}}$ and $c$ is a universal constant.
Proof. Let $X_{1}, \ldots, X_{r} \sim \mu$ be i.i.d., and denote by $\mu_{r}$ their empirical measure. Then we can estimate using the Azuma-Hoeffding inequality
$$
\mathbf{P}\left[\left\|f_{i}-f_{j}\right\|_{L^{2}\left(\mu_{r}\right)}^{2} \leq \frac{\varepsilon^{2}}{4}\right] \leq \mathbf{P}\left[\left\|f_{i}-f_{j}\right\|_{L^{2}\left(\mu_{r}\right)}^{2} \leq\left\|f_{i}-f_{j}\right\|_{L^{2}(\mu)}^{2}-\frac{3 \varepsilon^{2}}{4}\right] \leq e^{-r \varepsilon^{4} / 15}
$$
for every $i \neq j$. A union bound now gives
$$
\mathbf{P}\left[\left\|f_{i}-f_{j}\right\|_{L^{2}\left(\mu_{r}\right)}>\frac{\varepsilon}{2} \text { for all } i \neq j\right] \geq 1-m^{2} e^{-r \varepsilon^{4} / 15}>0
$$
for $r>30 \varepsilon^{-4} \log m$, and the result follows readily. \(\square\)

We can now easily complete the proof of Theorem 7.16.

Proof (Theorem 7.16). Let $\mu$ be any probability on $\mathbb{X}$, and let $C_{1}, \ldots, C_{m}$ be a maximal $\varepsilon$-packing of $\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}\right)$. By Lemma 7.17, there exist $r \leq c \varepsilon^{-4} \log m$ points $x_{1}, \ldots, x_{r}$ so that $C_{1}, \ldots, C_{m}$ is still a packing of ( $\mathcal{C},\|\cdot\|_{L^{2}\left(\mu^{x}\right)}$ ). Thus
$$
m \leq\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{r}\right\}\right| \leq\left(\frac{e r}{\mathrm{vc}(\mathcal{C})}\right)^{\mathrm{vc}(\mathfrak{e})} \leq\left(\frac{\log m}{\mathrm{vc}(\mathcal{C})} \frac{(e c)^{1 / 4}}{\varepsilon}\right)^{4 \mathrm{vc}(\mathfrak{e})}
$$
by the Sauer-Shelah lemma. But using $\alpha \log m \leq m^{\alpha}$, we obtain
$$
m^{1 / 2} \leq\left(\frac{2(e c)^{1 / 4}}{\varepsilon}\right)^{4 \mathrm{vc}(\mathrm{e})},
$$
and the proof is complete as $m \geq N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)$ by Lemma 5.12. \(\square\)

With the proof of Theorem 7.16 being complete, we have now accomplished what we set out to do at the beginning of this section: we obtained uniform control over the $L^{2}$-covering numbers of a class of sets $\mathcal{C}$ in terms of its combinatorial structure. In particular, we can now obtain the optimal rate in the uniform law of large numbers for classes of finite VC-dimension.

Corollary 7.18 (Uniform Glivenko-Cantelli classes). There is a universal constant $L$ such that for any class $\mathcal{C}$ of measurable subsets of $\mathbb{X}$ and $n \geq 1$
$$
\sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|\mu_{n}(C)-\mu(C)\right|\right] \leq L \sqrt{\frac{\mathrm{vc}(\mathcal{C})}{n}},
$$
where the supremum is taken over all probability measures $\mu$ on $\mathbb{X}$.
Proof. Using symmetrization and Theorem 7.16 we obtain
$$
\begin{aligned}
\mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|\mu_{n}(C)-\mu(C)\right|\right] & \leq \frac{K^{\prime}}{\sqrt{n}} \mathbf{E}\left[\int_{0}^{1} \sqrt{\log N\left(\mathcal{C},\|\cdot\|_{L^{2}\left(\mu_{n}\right)}, \varepsilon\right)} d \varepsilon\right] \\
& \leq \sqrt{\frac{\operatorname{vc}(\mathcal{C})}{n}} K^{\prime} \sqrt{K} \int_{0}^{1} \sqrt{\log \frac{K}{\varepsilon}} d \varepsilon
\end{aligned}
$$
where $K^{\prime}$ is the universal constant that arises in Corollary 5.25 and we have used that the diameter of $\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}\right)$ is at most one. \(\square\)

It remains to take care of unfinished business: we must still prove the Sauer-Shelah lemma. The remainder of the section will be devoted to this task. There are in fact a number of different proofs of the Sauer-Shelah lemma, each of which is interesting in its own right. We will develop in some detail a proof that is loosely reminiscent of the lower bound construction in the proof of the majorizing measure theorem. In the case of classes of sets, this proof is somewhat pedantic; the same basic step can be used to give a shorter proof by induction on the dimension (Problem 7.7). However, the ideas that we will develop will prove to be particularly useful in the next section when we attempt to extend the conclusion of Theorem 7.16 to classes of functions.

The conclusion of the Sauer-Shelah lemma is in fact an immediate consequence of the following more precise combinatorial principle.

Theorem 7.19 (Pajor). For any class $\mathcal{C}$ of subsets of $\mathbb{X}$, we have
$$
|\mathcal{C}| \leq \mid\{I \subseteq \mathbb{X}: I \text { is shattered by } \mathcal{C}\} \mid .
$$

Let us see why Lemma 7.12 follows.
Proof (Lemma 7.12). By the definition of the VC-dimension, every shattered set $I$ must satisfy $|I| \leq \mathrm{vc}(\mathcal{C})$. Thus Theorem 7.19 implies
$$
\begin{aligned}
\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{n}\right\}\right| & \leq \mid\left\{I \subseteq\left\{x_{1}, \ldots, x_{n}\right\}: I \text { is shattered by } \mathcal{C}\right\} \mid \\
& \leq\left|\left\{I \subseteq\left\{x_{1}, \ldots, x_{n}\right\}:|I| \leq \operatorname{vc}(\mathcal{C})\right\}\right|=\sum_{k=0}^{\operatorname{vc}(\mathcal{C})}\binom{n}{k} .
\end{aligned}
$$
The remaining bound in Lemma 7.12 is an elementary consequence of the binomial theorem: for any $d \leq n$ we can estimate
$$
\left(\frac{d}{n}\right)^{d} \sum_{k=0}^{d}\binom{n}{k} \leq \sum_{k=0}^{d}\binom{n}{k}\left(\frac{d}{n}\right)^{k}=\left(1+\frac{d}{n}\right)^{n} \leq e^{d} .
$$
Thus the proof of Lemma 7.12 is hereby complete. \(\square\)

Remark 7.20. It is not difficult to see that Theorem 7.19 and Lemma 7.12 are sharp. Indeed, consider the class $\mathcal{C}=\{I \subseteq\{1, \ldots, n\}:|I| \leq d\}$. Then every subset of cardinality $d$ is shattered, and clearly no set of cardinality greater than $d$ can be shattered. Thus $\mathrm{vc}(\mathcal{C})=d$, and in this example the result of Theorem 7.19 and the first inequality in Lemma 7.12 hold with equality.

We now finally turn to the heart of the matter, which is to prove Theorem 7.19. The essential difficulty that we face is to devise an efficient way to organize our counting of the number of shattered sets. This requires some form of bookkeeping. To this end, we will build a tree (cf. Definition 6.34) of subsets of $\mathcal{C}$-that is, each node of the tree represents a family of sets in $\mathcal{C}$-that encodes information about what points are shattered.

Definition 7.21 (Splitting tree). Let $\mathcal{C}$ be a class of subsets of $\mathbb{X}$. A $\mathcal{C}$-tree A is called a splitting tree if every node $\mathcal{A} \in \mathrm{A}$ that is not a leaf satisfies:
1. $\mathcal{A}$ has exactly two children $\mathcal{A}_{+}$and $\mathcal{A}_{-}$;
2. There exists $x_{\mathcal{A}} \in \mathbb{X}$ so that $x_{\mathcal{A}} \in C$ for $C \in \mathcal{A}_{+}$and $x_{\mathcal{A}} \notin C$ for $C \in \mathcal{A}_{-}$.

The motivation for this definition is that a set $I=\left\{x_{1}, \ldots, x_{n}\right\}$ is shattered if and only if there exists a splitting tree A with the following properties:
1. A is a complete binary tree of depth $n$.
2. $\left\{x_{\mathcal{A}}: \mathcal{A} \in \mathrm{A}\right\}=\left\{x_{1}, \ldots, x_{n}\right\}$.

Indeed, suppose such a tree exists. Then for any $J \subseteq I$, we can find a set $C \in \mathcal{C}$ such that $C \cap I=J$ (thereby verifying that $I$ is shattered) by using the tree as a lookup table: starting at the root $\mathcal{C}$, traverse down the unique path in the tree such that at every node $\mathcal{A}$, we move to $\mathcal{A}_{+}$if $x_{\mathcal{A}} \in J$ and to $\mathcal{A}_{-}$otherwise. We end up at a leaf $\mathcal{A}_{J}$ of the tree, and by construction any $C \in \mathcal{A}_{J}$ satisfies $C \cap I=J$. Conversely, if $I$ is shattered, then
$$
\mathrm{A}=\left\{\left\{C \in \mathcal{C}: C \cap\left\{x_{1}, \ldots, x_{i}\right\}=J\right\}: 0 \leq i \leq n, J \subseteq\left\{x_{1}, \ldots, x_{i}\right\}\right\}
$$
evidently defines a splitting tree with the above two special properties.
In view of the above discussion, finding shattered sets is equivalent to finding complete splitting trees. The difficulty is that complete splitting trees are hard to find. However, it is very easy to construct a splitting tree without the above special properties by repeatedly splitting each node of the tree into two subsets in a "greedy" fashion starting at the root. The idea behind the proof of Theorem 7.19 is to show that any large splitting tree must contain many subtrees that are complete. This is a simple example of the Ramsey phenomenon that arises in many combinatorial problems, which states that that any "large" system must contain large "highly structured" subsystems.

Lemma 7.22. Let $\mathcal{C}$ be a class of subsets of $\mathbb{X}$. Then for any splitting tree A
$$
\mid\{\text { leaves of } \mathrm{A}\}|\leq|\{I \subseteq \mathbb{X}: I \text { is shattered by } \mathcal{C}\} \mid \text {. }
$$

Proof. It is convenient to define for $\mathcal{A} \subseteq \mathcal{C}$
$$
\mathcal{S}(\mathcal{A}):=\{I \subseteq \mathbb{X}: I \text { is shattered by } \mathcal{A}\},
$$
where we note that $\varnothing \in \mathcal{S}(\mathcal{A})$ for any $\mathcal{A}$. The key point of the proof is that
$$
|\mathcal{S}(\mathcal{A})| \geq\left|\mathcal{S}\left(\mathcal{A}_{+}\right)\right|+\left|\mathcal{S}\left(\mathcal{A}_{-}\right)\right|
$$
holds for every node $\mathcal{A} \in \mathrm{A}$ that is not a leaf. To see this, note that if a set $I$ is shattered by a subfamily of $\mathcal{A}$, then it is shattered by $\mathcal{A}$ as well by definition. Thus the only issue we have to address is that sets $I$ that are shattered both by $\mathcal{A}_{+}$and $\mathcal{A}_{-}$are double-counted in the lower bound. On the other hand, if $I$ is shattered by both $\mathcal{A}_{+}$and $\mathcal{A}_{-}$, then it is easily verified that both $I$ and $I \cup\left\{x_{\mathcal{A}}\right\}$ are shattered by $\mathcal{A}$. Thus the claim is valid. To complete the proof, it remains to iterate the above inequality starting from the root. This yields
$$
|\mathcal{S}(\mathcal{C})| \geq \sum_{\mathcal{A} \text { is a leaf }}|\mathcal{S}(A)| \geq \mid\{\text { leaves of } \mathrm{A}\} \mid,
$$
where we have used that $|\mathcal{S}(\mathcal{A})| \geq 1$ (because $\varnothing \in \mathcal{S}(\mathcal{A})$ ). \(\square\)

To complete the proof of Theorem 7.19, it remains to construct a splitting tree with $|\mathcal{C}|$ leaves. But this is trivial: the most naive construction works.

Lemma 7.23. For any class of sets $\mathcal{C}$, there exists a splitting tree A with
$$
\mid\{\text { leaves of } \mathrm{A}\}|=|\mathcal{C}| .
$$

Proof. It is trivial that for any subset $\mathcal{A} \subseteq \mathcal{C}$ with $|\mathcal{A}| \geq 2$, we can choose $x_{\mathcal{A}} \in \mathbb{X}$ such that $\mathcal{A}_{+}=\left\{C \in \mathcal{A}: x_{\mathcal{A}} \in C\right\}$ and $\mathcal{A}_{-}=\left\{C \in \mathcal{A}: x_{\mathcal{A}} \notin C\right\}$ are nonempty: indeed, it suffices to choose any $x_{\mathcal{A}} \in C \triangle C^{\prime}$ for distinct elements $C, C^{\prime} \in \mathcal{A}$. Thus we can grow a splitting tree by starting at the root $\mathcal{C}$ and repeatedly splitting the leaves of the tree into two subsets until all the leaves are singletons. As we have not thrown out any elements of $\mathcal{C}$, the leaves form a partition of $\mathcal{C}$, and as each leaf is a singleton the conclusion follows. \(\square\)

Combining Lemmas 7.22 and 7.23 concludes the proof of Theorem 7.19.

\section*{Problems}
7.5 (Computing the VC-dimension). The aim of this problem is to compute the VC-dimension of various classes of sets $\mathcal{C}$. We begin with a simple observation that is useful in many geometric situations.
\begin{itemize}
\item[a.] Let $\mathcal{C}$ be a class of convex subsets of $\mathbb{R}^{d}$. Show that if $I \subset \mathbb{R}^{d}$ is shattered by $\mathcal{C}$, then every $x \in I$ must be an extreme point of the convex hull conv $I$.
\end{itemize}

We now consider several interesting examples of classes of convex sets.
\begin{itemize}
\item[b.] Show that $\mathrm{vc}(\mathcal{C})=3$ for the class of discs in the plane
$$
\mathcal{C}=\left\{\left\{x \in \mathbb{R}^{2}:\|x-z\| \leq r\right\}: z \in \mathbb{R}^{2}, r \in \mathbb{R}_{+}\right\} .
$$
Hint: suppose that $\left\{x_{1}, x_{2}, x_{3}, x_{4}\right\}$ are the corners of a convex polygon, listed in clockwise order. Show that if there is a disc that contains only $\left\{x_{1}, x_{3}\right\}$ and a disc that contains only $\left\{x_{2}, x_{4}\right\}$, the symmetric difference of these discs must consist of four disjoint regions, which is impossible.
\item[c.] Show that $\mathrm{vc}(\mathcal{C})=d+1$ for the class of $d$-dimensional halfspaces
$$
\mathcal{C}=\left\{\left\{x \in \mathbb{R}^{d}:\langle z, x\rangle \geq a\right\}: z \in \mathbb{R}^{d}, a \in \mathbb{R}\right\} .
$$
Hint: consider $\left\{0, e_{1}, \ldots, e_{d}\right\}$ (where $\left\{e_{i}\right\}$ denotes the unit basis in $\mathbb{R}^{d}$ ). On the other hand, for any $\left\{x_{1}, \ldots, x_{d+2}\right\}$, one can find $b \in \mathbb{R}^{d+2} \backslash\{0\}$ such that $b_{1} x_{1}+\cdots+b_{d+2} x_{d+2}=0$ and $b_{1}+\cdots+b_{d+2}=0$.
\item[d.] Show that $\mathrm{vc}(\mathcal{C})=7$ for the class of all triangles
$$
\mathcal{C}=\left\{\operatorname{conv}\left\{x_{1}, x_{2}, x_{3}\right\}: x_{1}, x_{2}, x_{3} \in \mathbb{R}^{2}\right\} .
$$
Hint: consider 7 points lying on a circle. On the other hand, let $\left\{x_{1}, \ldots, x_{8}\right\}$ be the corners of a convex polygon, listed in clockwise order. Show that no triangle can contain $x_{1}, x_{3}, x_{5}, x_{7}$ but exclude $x_{2}, x_{4}, x_{6}, x_{8}$, as every pair $x_{i}, x_{i+2}$ must be separated from $x_{i+1}$ by an edge of the triangle.
\end{itemize}

Let us note that triangles are naturally described by 6 parameters, while the VC-dimension is 7. Similarly, halfspaces can be described by $d$ parameters (as we may assume without loss of generality that $\|z\|=1$ ), while the VC-dimension is $d+1$. Thus it is not always the case that the VC-dimension of a parametrized family of sets equals the number of parameters.

The following construction provides a useful method to generate classes of sets with small VC-dimension that can have complicated structure.
\begin{itemize}
\item[e.] Let $\mathbb{X}$ be any set, and let $g_{1}, \ldots, g_{d}: \mathbb{X} \rightarrow \mathbb{R}$ be arbitrary functions. Show that $\mathrm{vc}(\mathcal{C}) \leq d$ if we define the class of upper level sets
$$
\mathcal{C}=\left\{\left\{x \in \mathbb{X}: b_{1} g_{1}(x)+\cdots+b_{d} g_{d}(x) \geq 0\right\}: b_{1}, \ldots, b_{d} \in \mathbb{R}\right\} .
$$
Use this to give another proof of the VC-dimension of discs in part b.
\end{itemize}
Finally, we note that even "nice" sets can have infinite VC-dimension.
\begin{itemize}
\item[f.] Show that $\mathrm{vc}(\mathcal{C})=\infty$ for
$$
\mathcal{C}=\left\{C \subset \mathbb{R}^{2}: C \text { is compact and convex }\right\} .
$$
Hint: consider $n$ points on a circle.
\end{itemize}
7.6 (A sharper uniform covering bound). Theorem 7.16, as we have stated it, implies that the metric dimension of $\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}\right)$ is at most $K \mathrm{vc}(\mathcal{C})$ uniformly over all probability measures $\mu$. The constant $K$ that we obtained in not sharp. The reason for this is that we have used a very general probabilistic extraction principle in the form of Lemma 7.17. For classes of sets, we can get away with a more elementary approach that leads to a better constant.

The problem with Lemma 7.17 is that it insists that the $\varepsilon$-packing $\left\{C_{1}, \ldots, C_{m}\right\}$ in $L^{2}(\mu)$ remains a $\varepsilon / 2$-packing in $L^{2}\left(\mu^{x}\right)$. This strong separation will be needed when we extend to classes of functions in the next section. Here, however, we are only interested in counting $\left|\mathcal{C} \cap\left\{x_{1}, \ldots, x_{r}\right\}\right| \geq m$. Therefore, to ensure that this is the case, we only need to ensure that the sets $C_{1}, \ldots, C_{m}$ remain distinct when they are intersected with $\left\{x_{1}, \ldots, x_{r}\right\}$.
\begin{itemize}
\item[a.] Let $X_{1}, \ldots, X_{r} \sim \mu$ be i.i.d. Show that
$$
\mathbf{P}\left[C \cap\left\{X_{1}, \ldots, X_{r}\right\}=C^{\prime} \cap\left\{X_{1}, \ldots, X_{r}\right\}\right]=\left\{1-\left\|\mathbf{1}_{C}-\mathbf{1}_{C^{\prime}}\right\|_{L^{2}(\mu)}^{2}\right\}^{r} .
$$
\item[b.] Conclude that if $C_{1}, \ldots, C_{m}$ is an $\varepsilon$-packing in $L^{2}(\mu)$, then
$$
\mathbf{P}\left[C_{i} \cap\left\{X_{1}, \ldots, X_{r}\right\} \neq C_{j} \cap\left\{X_{1}, \ldots, X_{r}\right\} \text { for all } i \neq j\right] \geq 1-m^{2}\left\{1-\varepsilon^{2}\right\}^{r}>0
$$
for $r>2 \varepsilon^{-2} \log m$ (compare with $r \gtrsim \varepsilon^{-4} \log m$ in Lemma 7.17!)
\item[c.] Deduce the following improved form of Theorem 7.16:
$$
\sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq\left(\frac{K_{\delta}}{\varepsilon}\right)^{(2+\delta) \operatorname{vc}(\mathcal{C})} \quad \text { for all } \varepsilon<1, \delta>0,
$$
where $K_{\delta}$ is a universal constant that depends on $\delta$.
\end{itemize}
\begin{itemize}
\item[d.] The last bound is sharp in the following sense. Let $\mathcal{C}=\{I \subset \mathbb{N}:|I| \leq d\}$, so that $\mathrm{vc}(\mathcal{C})=d$. Show that for a universal constant $K_{\delta}^{\prime}$ depending on $\delta$
$$
\sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \geq\left(\frac{K_{\delta}^{\prime}}{\varepsilon}\right)^{(2-\delta) \operatorname{vc}(\mathfrak{C})} \quad \text { for all } \varepsilon<1, \delta>0 .
$$
Hint: consider probability measures $\mu(\{n\}) \propto n^{-(1+\alpha)}$.
\end{itemize}

Evidently $2 \mathrm{vc}(\mathcal{C})$ is the optimal value of the exponent in the behavior of the uniform covering numbers of a class of sets. In the above bounds, however, $K_{\delta} \rightarrow \infty$ and $K_{\delta}^{\prime} \rightarrow 0$ as $\delta \rightarrow 0$. A delicate analysis due to Haussler shows that it is in fact possible to attain the exponent $2 \mathrm{vc}(\mathcal{C})$ with a finite constant.
7.7 (A short induction proof of Pajor's theorem). Our proof of Theorem 7.19 introduced splitting trees as a bookkeeping device. The insight gained from this idea will pay off in the next section. In the case of sets, however, one can rewrite the proof in a much more efficient manner without any reference to splitting trees. This yields perhaps the shortest and cleanest approach.
\begin{itemize}
\item[a.] Suppose that the conclusion of Theorem 7.19 holds for any class $\mathcal{C}$ of subsets of $\mathbb{X}$ with $|\mathbb{X}|=m$. Show that the conclusion also follows when $|\mathbb{X}|=m+1$. Hint: let $|\mathbb{X}|=m+1$ and choose any $x \in \mathbb{X}$. Define $\mathcal{C}_{+}=\{C \in \mathcal{C}: x \in C\}$ and $\mathcal{C}_{-}=\{C \in \mathcal{C}: x \notin C\}$, and apply the basic argument of Lemma 7.22.
\item[b.] Conclude the proof of Theorem 7.19 by induction on $|\mathbb{X}|$.
\end{itemize}

Let us emphasize that this proof is essentially identical to the proof we have given. Here we have simply merged the construction of the splitting tree with the proof of Lemma 7.22, so that no additional bookkeeping is needed.
7.8 (A rearrangement proof of Pajor's theorem). The goal of this problem is to give an entirely different proof of Theorem 7.19 in the spirit of extremal combinatorics. This elegant method is useful in many other problems.

Let us begin by gaining some intuition. A class $\mathcal{C}$ of subsets of a set $\mathbb{X}$ is called hereditary if $C \in \mathcal{C}$ implies $C^{\prime} \in \mathcal{C}$ for all $C^{\prime} \subseteq C$.
\begin{itemize}
\item[a.] Show that Theorem 7.19 holds with equality for hereditary $\mathcal{C}$.
\end{itemize}

Evidently hereditary classes are extremal with respect to shattering. The idea we will now pursue is that an arbitrary class $\mathcal{C}$ can be transformed into a hereditary class without changing its cardinality or increasing the number of shattered sets. This will be done by a form of rearrangement (in analogy with the proof of the classical isoperimetric inequality by Steiner symmetrization).

Consider a class $\mathcal{C}$ of subsets of a finite set $\mathbb{X}$. The basic step that we consider is as follows. Given a point $x \in \mathbb{X}$, define $\mathscr{S}_{x} \mathcal{C}=\left\{\mathscr{S}_{x} C: C \in \mathcal{C}\right\}$ such that $\mathscr{S}_{x} C=C \backslash\{x\}$ if $C \backslash\{x\} \notin \mathcal{C}$, and $\mathscr{S}_{x} C=C$ otherwise. This operation is called shifting: it tries to "remove the holes" in the class $\mathcal{C}$ that prevent it from being hereditary, one coordinate at a time. Let us investigate its consequences.
\begin{itemize}
\item[b.] Show that $\left|\mathscr{S}_{x} \mathcal{C}\right|=|\mathcal{C}|$.
\item[c.] Show that if $I \subseteq \mathbb{X}$ is shattered by $\mathscr{S}_{x} \mathcal{C}$, then it is also shattered by $\mathcal{C}$.
\item[d.] Show that if $\mathscr{S}_{x} \mathcal{C}=\mathcal{C}$ for all $x \in \mathbb{X}$, then $\mathcal{C}$ is hereditary.
\item[e.] Now starting from any class $\mathcal{C}$, repeatedly apply the operation $\mathscr{S}_{x}$ by cycling through the points $x \in \mathbb{X}$. Show that the transformed set $\mathscr{S}_{x_{q}} \cdots \mathscr{S}_{x_{1}} \mathcal{C}$ becomes hereditary after a finite number $q$ of such operations.
\item[f.] Show that the conclusion of Theorem 7.19 follows readily (while we assumed here that $\mathbb{X}$ is finite, argue that this entails no loss of generality).
\end{itemize}
7.9 (Necessity of finite VC-dimension). We have seen that classes $\mathcal{C}$ with $\mathrm{vc}(\mathcal{C})<\infty$ have many nice properties. In particular, such classes admit distribution-free bounds. The aim of this problem is to show that the condition $\mathrm{vc}(\mathcal{C})<\infty$ is often also necessary to obtain distribution-free results.

Let us begin by considering the uniform covering number. We have seen
$$
\operatorname{vc}(\mathcal{C})<\infty \quad \text { implies } \quad \sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)<\infty
$$
by Theorem 7.16. Let us show, conversely, that for $\varepsilon<1 / 2$
$$
\mathrm{vc}(\mathcal{C})=\infty \quad \text { implies } \quad \sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)=\infty .
$$
\begin{itemize}
\item[a.] Prove the following basic result.
Lemma 7.24 (Gilbert-Varshamov). Let $\mathcal{C}=2^{\mathbb{X}}$ be the class of all subsets of $\mathbb{X}=\{1, \ldots, n\}$ and let $d(C, D)=|C \triangle D|$. Then $N(\mathcal{C}, d, n / 4) \geq e^{n / 8}$.
Hint: use a "volume argument" with the uniform measure on $\mathcal{C}$ in the role of the volume, and use Azuma-Hoeffding to estimate the volume of $d$-balls.
\item[b.] Conclude that $\mathrm{vc}(\mathcal{C})=\infty$ implies $\sup _{\mu} N\left(\mathcal{C},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)=\infty$ for $\varepsilon<1 / 2$. Hint: let $\mu$ be the uniform distribution on a shattered set $I \subseteq \mathbb{X}$.
\end{itemize}
Let us now consider the uniform law of large numbers. We have seen that
$$
\mathrm{vc}(\mathcal{C})<\infty \quad \text { implies } \quad \limsup _{n \rightarrow \infty} \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|\mu_{n}(C)-\mu(C)\right|\right]=0
$$
by Corollary 7.18. Let us show, conversely, that
$$
\mathrm{vc}(\mathcal{C})=\infty \quad \text { implies } \quad \liminf _{n \rightarrow \infty} \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|\mu_{n}(C)-\mu(C)\right|\right]>0 .
$$
Thus $\mathrm{vc}(\mathcal{C})<\infty$ is sufficient and necessary to obtain a distribution-free rate in the uniform law of large numbers (the uniform Glivenko-Cantelli property).
\begin{itemize}
\item[c.] Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be i.i.d. symmetric Bernoulli. Show that $\mathrm{vc}(\mathcal{C})=\infty$ implies
$$
\sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|\frac{1}{n} \sum_{k=1}^{n} \varepsilon_{k} \mathbf{1}_{C}\left(X_{k}\right)\right|\right] \geq \frac{1}{2} .
$$
Hint: let $\mu$ be the uniform distribution on a shattered set of cardinality $N \gg n$, and show that $\left\{X_{1}, \ldots, X_{n}\right\}$ is shattered with high probability.
\item[d.] Conclude that the uniform Glivenko-Cantelli property fails if $\mathrm{vc}(\mathcal{C})=\infty$.
Hint: see Problem 7.2.
\end{itemize}
Finally, we argue that the distribution-free rate obtained in Corollary 7.18 is even quantitatively correct up to universal constants. That is, let us show that
$$
\begin{aligned}
K \sqrt{\mathrm{vc}(\mathcal{C})} & \leq \liminf _{n \rightarrow \infty} \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}} \sqrt{n}\left|\mu_{n}(C)-\mu(C)\right|\right] \\
& \leq \limsup _{n \rightarrow \infty} \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}} \sqrt{n}\left|\mu_{n}(C)-\mu(C)\right|\right] \leq L \sqrt{\mathrm{vc}(\mathcal{C})} .
\end{aligned}
$$
In view of Corollary 7.18, we must only prove the lower bound.
\begin{itemize}
\item[e.] Denote by $\left\{Z_{\mu}(C)\right\}_{C \in \mathcal{C}}$ be the centered Gaussian process whose covariance function is given by $\operatorname{Cov}\left[Z_{\mu}(C), Z_{\mu}\left(C^{\prime}\right)\right]=\operatorname{Cov}_{\mu}\left[\mathbf{1}_{C}, \mathbf{1}_{C^{\prime}}\right]$. Show that
$$
\liminf _{n \rightarrow \infty} \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathfrak{C}} \sqrt{n}\left|\mu_{n}(C)-\mu(C)\right|\right] \geq \sup _{\mu} \mathbf{E}\left[\sup _{C \in \mathcal{C}}\left|Z_{\mu}(C)\right|\right] .
$$
\item[f.] Show that the right-hand side in the last inequality is $\gtrsim \sqrt{\mathrm{vc}(\mathcal{C})}$.
Hint: choose $\mu$ to be uniformly distributed on a shattered set $I$, and represent $Z_{\mu}(C)=|I|^{-1 / 2} \sum_{x \in I} g_{x}\left\{\mathbf{1}_{C}(x)-\mu(C)\right\}$ with $\left\{g_{x}\right\}_{x \in I}$ i.i.d. $N(0,1)$.
\end{itemize}
7.10 (Glivenko-Cantelli theorem and convex sets). We have seen in the previous problem that $\mathrm{vc}(\mathcal{C})<\infty$ is necessary and sufficient in order for the law of large numbers to hold uniformly over $\mathcal{C}$ with a distribution-free rate. However, when $\mathrm{vc}(\mathcal{C})=\infty$, it can still be the case that the law of large numbers holds uniformly over $\mathcal{C}$ for any given distribution $\mu$. We characterized such classes in Problem 7.2 in terms of a random entropy condition. It turns out that in the case of sets, the entropy condition can be replaced by a random combinatorial condition: $\mathcal{C}$ is a $\mu$-Glivenko-Cantelli class if and only if
$$
\frac{\mathrm{vc}\left(\complement \cap\left\{X_{1}, \ldots, X_{n}\right\}\right)}{n} \xrightarrow{n \rightarrow \infty} 0 \quad \text { in probability, }
$$
where $X_{1}, X_{2}, \ldots$ is an i.i.d. sequence of variables with distribution $\mu$. Note that this condition can clearly hold even when $\mathrm{vc}(\mathcal{C})=\infty$.
\begin{itemize}
\item[a.] Show that the above condition implies the $\mu$-Glivenko-Cantelli property.
Hint: use the random entropy condition of Problem 7.2.
\end{itemize}
\begin{itemize}
\item[b.] Show that the $\mu$-Glivenko-Cantelli property implies the above condition.
Hint: start with the symmetrized formulation from Problem 7.2, and use that $\mathbf{E}\left[\sup _{t \in T} \sum_{k \in I} \varepsilon_{k} t_{k}\right] \geq \mathbf{E}\left[\sup _{t \in T} \sum_{k \in J} \varepsilon_{k} t_{k}\right]$ when $J \subseteq I$.
\end{itemize}
The advantage of the combinatorial formulation is that shattered sets are very rigid structures that are often easy to detect. Nonetheless, in the present setting we must understand what random combinatorial structures can arise in a sample $X_{1}, \ldots, X_{n}$ from a given distribution $\mu$, which may not be a trivial matter. Let us develop in detail one example in which this can be done.

Let $\mathcal{C}$ be the class of all compact and convex subsets of $\mathbb{X}=[0,1]^{d}$ (we can easily extend the following arguments to the case $\mathbb{X}=\mathbb{R}^{d}$ by a straightforward truncation, but this provides no additional insight). It was shown in Problem 7.5 above that $\mathrm{vc}(\mathcal{C})=\infty$. Nonetheless, we will show that $\mathcal{C}$ is $\mu$-Glivenko-Cantelli whenever $\mu$ has a density with respect to Lebesgue measure.
\begin{itemize}
\item[c.] Find an example of a measure $\mu$ such that $\mathcal{C}$ fails to be $\mu$-Glivenko-Cantelli. Thus the assumption that $\mu$ has a density is not superfluous.
\item[d.] Show that a set $I$ is shattered by $\mathcal{C}$ if and only if none of the points $x \in I$ is a convex combination of the others $I \backslash\{x\}$ (that is, $I$ is in convex position).
\item[e.] Show that if $\mu$ has a density with respect to Lebesgue measure, then the boundary $\partial C$ of every convex set $C \in \mathcal{C}$ has zero measure $\mu(\partial C)=0$.
Hint: if $0 \in \operatorname{int} C$, then $\partial C \subset(1+\varepsilon) C \backslash(1-\varepsilon) C$.
\end{itemize}
The heuristic idea behind the proof is now as follows. By the combinatorial formulation developed in the first part of this problem, we must show that among $n$ random points $X_{1}, \ldots, X_{n}$, the maximal size of a subset that is in convex position is sublinear in $n$. Suppose, to the contrary, that there is a subset $I \subseteq\left\{X_{1}, \ldots, X_{n}\right\}$ with $|I| \geq \alpha n$ that is in convex position. Then the boundary of the convex set $C=\operatorname{conv} I$ has empirical measure $\mu_{n}(\partial C) \geq \alpha$. If we could argue $\mu_{n}(\partial C) \approx \mu(\partial C)$ for all $C \in \mathcal{C}$, we would have a contradiction. At first sight, it seems like this got us nowhere: we must now prove that the class $\partial \mathcal{C}$ of boundaries of convex sets is $\mu$-Glivenko-Cantelli! But the latter problem can be addressed by exploiting the geometry of convex sets.
\begin{itemize}
\item[f.] Let $X_{m}$ be the partition of $\mathbb{X}=[0,1]^{d}$ into $m^{d}$ cubes of side length $1 / m$. Define the discretized boundary $\partial_{m} C=\bigcup\left\{B \in \mathcal{X}_{m}: B \cap \partial C \neq \varnothing\right\}$. Prove
$$
\limsup _{n \rightarrow \infty} \sup _{C \in \mathcal{C}} \mu_{n}(\partial C) \leq \inf _{m \geq 1} \sup _{C \in \mathcal{C}} \mu\left(\partial_{m} C\right) .
$$
\item[g.] Clearly $\inf _{m \geq 1} \mu\left(\partial_{m} C\right)=\mu(\partial C)=0$, but we need this conclusion to hold uniformly over $C \in \mathcal{C}$. Show that if $\mu$ is the Lebesgue measure on $\mathbb{X}$, then
$$
\sup _{C \in \mathcal{C}} \mu\left(\partial_{3^{m}} C\right) \leq\left(1-3^{-d}\right)^{m} \quad \text { for all } m \geq 1 \text {. }
$$
Hint: for $m=1$, the partition $\mathfrak{X}_{3}$ consists of one cube in the center of $\mathbb{X}$ surrounded by $3^{d}-1$ cubes along the sides of $\mathbb{X}$. Show that if all the cubes
\end{itemize}
\begin{itemize}
\item[] along the sides contain a point in $\partial C$, then the middle cube cannot intersect $\partial C$. Thus $\mu\left(\partial_{3} C\right) \leq\left(1-3^{-d}\right) \mu\left(\partial_{1} C\right)$. Now iterate this argument.
\item[h.] Deduce that if $\mu$ has a density with respect to Lebesgue measure, then
$$
\inf _{m \geq 1} \sup _{C \in \mathcal{C}} \mu\left(\partial_{m} C\right)=0 .
$$
\item[i.] Conclude that the combinatorial condition formulated at the beginning of this problem holds for $\mathcal{C}$ whenever $\mu$ has a density with respect to Lebesgue measure by carefully making precise the reasoning given above.
\end{itemize}
7.11 (Kolmogorov, Smirnov, and Donsker). Let $X_{1}, X_{2}, \ldots$ be i.i.d. realvalued variables with distribution function $F(x)=\mu(]-\infty, x])$, and define the empirical distribution function $\left.\left.F_{n}(x)=\mu_{n}(]-\infty, x\right]\right)$. The classical Glivenko-Cantelli theorem states that $\left\|F_{n}-F\right\|_{\infty} \rightarrow 0$. By Corollary 7.18, the convergence even takes place at the central limit theorem rate $\left\|F_{n}-F\right\|_{\infty} \lesssim n^{-1 / 2}$. We might therefore wonder whether one can go one step further and show that $\sqrt{n}\left\|F_{n}-F\right\|_{\infty}$ converges weakly to some limiting distribution.
\begin{itemize}
\item[a.] Let $G_{n}(x):=\sqrt{n}\left\{F_{n}(x)-F(x)\right\}$. Show that for any $x_{1}, \ldots, x_{k} \in \mathbb{R}$
$$
\left(G_{n}\left(x_{1}\right), \ldots, G_{n}\left(x_{k}\right)\right) \Longrightarrow\left(B\left(F\left(x_{1}\right)\right), \ldots, B\left(F\left(x_{k}\right)\right)\right) \text { in distribution. }
$$
Here $\{B(t)\}_{t \in[0,1]}$ is the Brownian bridge defined by $B(t)=W(t)-t W(1)$, where $\{W(t)\}_{t \in[0,1]}$ is standard Brownian motion.
\end{itemize}

In view of this computation, it is natural to conjecture that $\sqrt{n}\left\|F_{n}-F\right\|_{\infty}$ converges in distribution to $\|B\|_{\infty}$, the supremum of a Brownian bridge (note that this limiting distribution does not depend on the law $\mu$ !) This is indeed the case, as was proved by Kolmogorov and Smirnov in the 1930s, and is of significant importance in classical nonparametric statistics.

It is obvious from the central limit theorem that if $I \subset \mathbb{R}$ is a finite set, then $\max _{x \in I} \sqrt{n}\left|F_{n}(x)-F(x)\right|$ converges in distribution to $\max _{x \in I}|B(F(x))|$. It is not at all clear, however, that this is still the case for $I=\mathbb{R}$. To prove this, we must establish that $\sqrt{n}\left\|F_{n}-F\right\|_{\infty}$ can be approximated uniformly in $n$ by $\max _{x \in I} \sqrt{n}\left|F_{n}(x)-F(x)\right|$ for sufficiently large finite sets $I$. It is here that the empirical process machinery that we have developed enters the picture.
\begin{itemize}
\item[b.] Let $Q \subseteq \mathbb{R}^{2}$. Show that
$$
\mathbf{E}\left[\sup _{\left(x, x^{\prime}\right) \in Q}\left|G_{n}(x)-G_{n}\left(x^{\prime}\right)\right|\right] \lesssim \mathbf{E}\left[\omega\left(\sup _{\left(x, x^{\prime}\right) \in Q}\left|F_{n}(x)-F_{n}\left(x^{\prime}\right)\right|\right)\right],
$$
where $\omega(u):=\int_{0}^{\sqrt{u}} \sqrt{\log \frac{1}{\varepsilon}} d \varepsilon \lesssim \sqrt{u \log (1 / u)}$.
\item[c.] Let $Q_{\delta}=\left\{\left(x, x^{\prime}\right):\left|F(x)-F\left(x^{\prime}\right)\right| \leq \delta\right\}$. Prove asymptotic equicontinuity
$$
\lim _{\delta \downarrow 0} \limsup _{n \rightarrow \infty} \mathbf{E}\left[\sup _{\left(x, x^{\prime}\right) \in Q_{\delta}}\left|G_{n}(x)-G_{n}\left(x^{\prime}\right)\right|\right]=0 .
$$
\end{itemize}
\begin{itemize}
\item[d.] Show that there exist finite sets $I_{k} \subset \mathbb{R}$ such that
$$
\lim _{k \rightarrow \infty} \limsup _{n \rightarrow \infty} \mathbf{E}\left[\sqrt{n}\left|\left\|F_{n}-F\right\|_{\infty}-\max _{x \in I_{k}}\right| F_{n}(x)-F(x)| |\right]=0,
$$
and conclude that
$$
\sqrt{n}\left\|F_{n}-F\right\|_{\infty} \Longrightarrow\|B\|_{\infty} \quad \text { in distribution. }
$$
\end{itemize}
From the asymptotic equicontinuity result obtained above, we can in fact derive a much more general statement of the idea that the empirical process $G_{k}$ converges weakly to the Brownian bridge $B \circ F$. This result, originally due to Donsker, can be viewed as a uniform central limit theorem.
\begin{itemize}
\item[e.] View the empirical process $x \mapsto G_{n}(x)$ as a random path with values in $\mathcal{L}^{\infty}(\mathbb{R})$. Show that for any functional $\mathbf{H}: \mathcal{L}^{\infty}(\mathbb{R}) \rightarrow \mathbb{R}$ that is Lipschitz in the sense $\left|\mathbf{H}[G]-\mathbf{H}\left[G^{\prime}\right]\right| \leq L\left\|G-G^{\prime}\right\|_{\infty}$ for all $G, G^{\prime} \in \mathcal{L}^{\infty}(\mathbb{R})$, we have
$$
\mathbf{E}\left[\mathbf{H}\left[G_{n}\right]\right] \rightarrow \mathbf{E}[\mathbf{H}[B \circ F]] \quad \text { as } n \rightarrow \infty .
$$
(Assume for simplicity that $\mathbf{H}\left[G_{n}\right]$ and $\mathbf{H}[B \circ F]$ are measurable, though this is neither obvious nor always true; measurability issues of this kind arise often in the development of uniform central limit theorems.)
\end{itemize}

While we have considered the example of empirical distribution functions for sake of illustration, uniform central limit theorems can be developed in considerable generality. A class of functions $\mathcal{F}$ for which the empirical process satisfies the central limit theorem in $\mathcal{L}^{\infty}(\mathcal{F})$ is called a Donsker class. The characterization of such classes, as well as closely related questions concerning central limit theorems in Banach spaces, have historically motivated the development of many of the tools that are used to control empirical processes.

\subsection*{7.3 Combinatorial dimension and uniform covering}

In the previous section we developed, in the special case of classes of sets, a combinatorial method to control uniformly the random covering numbers that appear in symmetrization bounds. In a sense, is not surprising that combinatorics enters the picture in this setting: as the empirical measure $\mu_{n}$ that arises in the symmetrization process is supported on a finite set, it is natural that our bounds for classes of sets will essentially reduce to the combinatorial problem of counting induced subsets. Whether such ideas are still useful in the general setting of classes of functions is far from clear at this point: even when restricted to a finite set, a class of functions is still a continuous object (with a potentially nontrivial geometric structure) and is not, a priori, combinatorial in nature. Nonetheless, the theory of previous section admits a very natural generalization to classes of functions, which we develop presently.

To gain some intuition, let us begin by reconsidering a class of sets $\mathcal{C}$ in terms of the corresponding class of indicator functions $\mathcal{F}=\left\{\mathbf{1}_{C}: C \in \mathcal{C}\right\}$. As indicator functions only take the values zero and one, the restricted class
$$
\left.\mathcal{F}\right|_{x_{1}, \ldots, x_{n}}=\left\{\left(f\left(x_{1}\right), \ldots, f\left(x_{n}\right)\right): f \in \mathcal{F}\right\} \subseteq \mathbb{R}^{n}
$$
is a subset of the hypercube $\{0,1\}^{n}$. In particular, a set $\left\{x_{1}, \ldots, x_{n}\right\}$ is said to be shattered by $\mathcal{C}$ precisely when $\left.\mathcal{F}\right|_{x_{1}, \ldots, x_{n}}=\{0,1\}^{n}$ is the full hypercube. Thus we can interpret $\mathrm{vc}(\mathcal{C})$ geometrically as the largest dimension of a hypercube that is contained in a coordinate projection of $\mathcal{C}$. This idea is illustrated in the following figure for different classes of subsets of $\left\{x_{1}, x_{2}\right\}$ :
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-231.jpg?height=292&width=1086&top_left_y=688&top_left_x=208)
In contrast to the special case of indicator functions, for a general class of functions $\mathcal{F}$ the restricted class $\left.\mathcal{F}\right|_{x_{1}, \ldots, x_{n}}$ can be an arbitrary subset of $\mathbb{R}^{n}$. In analogy with the combinatorial theory of the previous section, we might try to define the VC-dimension of $\mathcal{F}$ as the largest dimension of a cube that is contained in a coordinate projection of $\mathcal{F}$. However, unlike in the case of indicator functions, there is some ambiguity in this definition in the general setting: the notion of dimension we obtain will depend on the size of the cubes that we consider and not just on their dimension. For example, it is perfectly possible that $\mathcal{F}$ contains only low-dimensional cubes of the form $\{0,1\}^{n}$, but contains high-dimensional cubes of the form $\{0, \varepsilon\}^{n}$ for $\varepsilon \ll 1$. To emphasize this point, consider a simple example that is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-231.jpg?height=465&width=887&top_left_y=1497&top_left_x=305)
The projection $\left.\mathcal{F}\right|_{x_{1}, x_{2}}$ contains a cube of size at most $\sim \varepsilon$, but each of the projections $\left.\mathcal{F}\right|_{x_{1}}$ and $\left.\mathcal{F}\right|_{x_{2}}$ contain a cube of size $\sim 1$. The set evidently contains
no cubes of size $\gg 1$. Thus the dimension of the set depends on the scale at which we are viewing it: it is zero-dimensional at very large scales (it looks like a point), it is one-dimensional at scale ~ 1 (it looks like the letter L), and it is two-dimensional at scale $\sim \varepsilon$ (where we see the "fatness" of the set). If the class $\mathcal{F}$ is defined on other points $x_{3}, x_{4}, \ldots$ as well, then the set can be higher-dimensional still when viewed as smaller scales. The dependence of the dimension on scale is not a drawback of this approach, but a genuine phenomenon: in extending the theory of the previous section to the general setting, we must introduce a scale-sensitive notion of dimension in order to capture the structure of the set from the point of view of covering numbers. In the remainder of this section we will make these ideas precise.

Let us begin by making precise what we mean by the statement that a coordinate projection of $\mathcal{F}$ contains a cube. The requirement that $\mathcal{F}_{x_{1}, \ldots, x_{n}}$ actually contains a copy of some hypercube $\{0, \varepsilon\}^{n}$ is too stringent: for example, if $\mathcal{F}_{x_{1}, \ldots, x_{n}}$ were itself a tiny perturbation of a hypercube (e.g., perturb each corner of the hypercube randomly), then it would not contain any hypercube but the dimension should not be much affected. Instead, we introduce a slightly more flexible generalization of the notion of a shattered set.

Definition 7.25 ( $\varepsilon$-shattering). Let $I \subseteq \mathbb{X}$ and $h \in \mathbb{R}^{I}$. The pair $(I, h)$ is said to be $\varepsilon$-shattered by $\mathcal{F}$ if for every $J \subseteq I$, there exists $f \in \mathcal{F}$ such that
$$
f(x) \leq h(x) \quad \text { for } x \in J, \quad f(x) \geq h(x)+\varepsilon \quad \text { for } x \in I \backslash J .
$$
The set $I \subseteq \mathbb{X}$ is said to be $\varepsilon$-shattered if ( $I, h$ ) is $\varepsilon$-shattered for some $h \in \mathbb{R}^{I}$.
If the inequalities $f(x) \leq h(x)$ and $f(x) \geq h(x)+\varepsilon$ in the definition of an $\varepsilon$-shattered set were replaced by equalities, then the definition would reduce to the statement that $\left.\mathcal{F}\right|_{I} \supseteq h+\{0, \varepsilon\}^{|I|}$, that is, that the coordinate projection of $\mathcal{F}$ on $I$ contains a (translate of the) hypercube $\{0, \varepsilon\}^{|I|}$. When the class $\mathcal{F}$ is convex these two definitions are even equivalent, see Problem 7.13. However, in the general setting, the notion of $\varepsilon$-shattering as defined above provides a suitable implementation of the idea that $\mathcal{F}$ contains a combinatorial structure that is "larger" than a hypercube $\{0, \varepsilon\}^{|I|}$ in the appropriate sense.

Having defined a notion of shattering for function classes, we can analogously extend the definition of VC-dimension for a given scale $\varepsilon>0$.

Definition 7.26 (Combinatorial dimension). The combinatorial dimension of $\mathcal{F}$ at scale $\varepsilon$ is defined as $\operatorname{vc}(\mathcal{F}, \varepsilon):=\sup \{|I|: I$ is $\varepsilon$-shattered by $\mathcal{F}\}$.

Remark 7.27. vc $(\mathcal{F}, \varepsilon)$ is known under various different names, including scalesensitive dimension or the somewhat lipectomous fat-shattering dimension. Note that, by its definition, $\operatorname{vc}(\mathcal{F}, \varepsilon)$ is increasing as $\varepsilon \downarrow 0$.

To illustrate this notion, let us consider two useful examples.

Example 7.28 (Vector spaces). Let $\mathbb{X}$ be any set and let $f_{1}, \ldots, f_{d}: \mathbb{X} \rightarrow \mathbb{R}$ be linearly independent functions. Consider the linear class of functions
$$
\mathcal{F}=\left\{a_{1} f_{1}+\cdots+a_{d} f_{d}: a_{1}, \ldots, a_{d} \in \mathbb{R}\right\} .
$$
We claim that the combinatorial dimension of $\mathcal{F}$ is given by
$$
\operatorname{vc}(\mathcal{F}, \varepsilon)=d \quad \text { for all } \varepsilon>0 .
$$
Thus in this case, the dimension of $\mathcal{F}$ does not depend on the scale $\varepsilon$.
Let us first show that $\operatorname{vc}(\mathcal{F}, \varepsilon) \geq d$. By linear independence, we can choose $x_{1}, \ldots, x_{d} \in \mathbb{X}$ so that the matrix $M$ with $M_{i j}=f_{j}\left(x_{i}\right)$ is nonsingular. Then for any $b \in \mathbb{R}^{d}$, we can find $f \in \mathcal{F}$ such that $f\left(x_{i}\right)=b_{i}$ for all $i$ : just choose
$$
f=\sum_{i=1}^{d} a_{i} f_{i} \quad \text { with } \quad a=M^{-1} b .
$$
It follows immediately that $\left\{x_{1}, \ldots, x_{d}\right\}$ is $\varepsilon$-shattered.
It remains to show that $\operatorname{vc}(\mathcal{F}, \varepsilon) \leq d$. Suppose there exists an $\varepsilon$-shattered set $I=\left\{x_{1}, \ldots, x_{d+1}\right\}$. The matrix $M$ defined above is now a $(d+1) \times d$ matrix, so there exists a vector $z \in \mathbb{R}^{d+1} \backslash\{0\}$ such that $z^{*} M=0$. Thus
$$
\sum_{i=1}^{d+1} z_{i} f\left(x_{i}\right)=0 \quad \text { for all } f \in \mathcal{F} .
$$
As $I$ is $\varepsilon$-shattered, however, we can choose $f_{+}, f_{-} \in \mathcal{F}$ so that $f_{ \pm}\left(x_{i}\right) \leq h_{i}$ for $\operatorname{sign} z_{i}=\mp 1$ and $f_{ \pm}\left(x_{i}\right) \geq h_{i}+\varepsilon$ otherwise. Then $f=f_{+}-f_{-} \in \mathcal{F}$ satisfies
$$
\sum_{i=1}^{d+1} z_{i} f\left(x_{i}\right) \geq \varepsilon \sum_{i=1}^{d+1}\left|z_{i}\right|>0,
$$
which entails a contradiction. Thus $\left\{x_{1}, \ldots, x_{d+1}\right\}$ cannot be $\varepsilon$-shattered.
Example 7.29 (Functions of bounded variation). Recall that the total variation of a function $f: \mathbb{R} \rightarrow \mathbb{R}$ is defined in the following manner:
$$
\|f\|_{\mathrm{var}}:=\sup _{n} \sup _{x_{1}<\cdots<x_{n}} \sum_{k=1}^{n-1}\left|f\left(x_{k+1}\right)-f\left(x_{k}\right)\right| .
$$
Let us consider the class of functions of bounded variation
$$
\mathcal{F}=\left\{f: \mathbb{R} \rightarrow \mathbb{R}:\|f\|_{\operatorname{var}} \leq V\right\} .
$$
There are many functions of bounded variation: examples include bounded increasing functions and Lipschitz functions with compact support.

We are going to show that the combinatorial dimension of $\mathcal{F}$ satisfies
$$
\operatorname{vc}(\mathcal{F}, \varepsilon)=1+\left\lfloor\frac{V}{\varepsilon}\right\rfloor \quad \text { for all } \varepsilon>0 .
$$
Thus, unlike in the previous example, the class $\mathcal{F}$ is genuinely infinitedimensional: the combinatorial dimension diverges as $\varepsilon \downarrow 0$. Nonetheless, at every fixed scale the class is finite-dimensional, which is precisely what will be needed to estimate the uniform covering numbers below.

Consider $I=\left\{x_{1}, \ldots, x_{n}\right\} \subset \mathbb{R}$ with $x_{1}<\cdots<x_{n}$. Suppose that $I$ is $\varepsilon$-shattered by $\mathcal{F}$. Then we can find $h \in \mathbb{R}^{I}$ and $f_{+}, f_{-} \in \mathcal{F}$ such that
$$
\begin{array}{lccc}
f_{+}\left(x_{i}\right) \leq h\left(x_{i}\right) & \text { for odd } i, & f_{+}\left(x_{i}\right) \geq h\left(x_{i}\right)+\varepsilon & \text { for even } i, \\
f_{-}\left(x_{i}\right) \leq h\left(x_{i}\right) & \text { for even } i, & f_{-}\left(x_{i}\right) \geq h\left(x_{i}\right)+\varepsilon & \text { for odd } i .
\end{array}
$$
In particular, $f=\frac{1}{2}\left\{f_{+}-f_{-}\right\} \in \mathcal{F}$ satisfies
$$
f\left(x_{i}\right) \leq-\frac{\varepsilon}{2} \quad \text { for odd } i, \quad f\left(x_{i}\right) \geq \frac{\varepsilon}{2} \quad \text { for even } i .
$$
This construction is illustrated in the following figure.
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-234.jpg?height=243&width=328&top_left_y=992&top_left_x=193)
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-234.jpg?height=274&width=328&top_left_y=962&top_left_x=586)
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-234.jpg?height=243&width=315&top_left_y=993&top_left_x=982)
By construction, we can now estimate
$$
(n-1) \varepsilon \leq \sum_{k=1}^{n-1}\left|f\left(x_{k+1}\right)-f\left(x_{k}\right)\right| \leq\|f\|_{\mathrm{var}} \leq \frac{\left\|f_{+}\right\|_{\mathrm{var}}+\left\|f_{-}\right\|_{\mathrm{var}}}{2} \leq V,
$$
and thus the cardinality of our shattered set must satisfy $n \leq 1+V / \varepsilon$. As the combinatorial dimension is integer, this evidently implies $\operatorname{vc}(\mathcal{F}, \varepsilon) \leq 1+\lfloor V / \varepsilon\rfloor$.

Now let $x_{1}<\ldots<x_{n}$ with $n=1+\lfloor V / \varepsilon\rfloor$ be arbitrary. Define
$$
f_{J}(x)= \begin{cases}\varepsilon \mathbf{1}_{x_{1} \notin J} & \text { for } x \in]-\infty, x_{2}[, \\ \varepsilon \mathbf{1}_{x_{i} \notin J} & \text { for } x \in\left[x_{i}, x_{i+1}[, 1<i<n,\right. \\ \varepsilon \mathbf{1}_{x_{n} \notin J} & \text { for } x \in\left[x_{n}, \infty[ \right.\end{cases}
$$
for every $J \subseteq\left\{x_{1}, \ldots, x_{n}\right\}$. Then $\left\|f_{J}\right\|_{\text {var }} \leq(n-1) \varepsilon \leq V$, so $f_{J} \in \mathcal{F}$. Moreover, by construction, $f_{J}\left(x_{i}\right)=0$ if $x_{i} \in J$ and $f_{J}\left(x_{i}\right)=\varepsilon$ if $x_{i} \notin J$. Thus any set of cardinality $n$ is $\varepsilon$-shattered by $\mathcal{F}$, so we have proved $\operatorname{vc}(\mathcal{F}, \varepsilon)=1+\lfloor V / \varepsilon\rfloor$.

In view of the above discussion and examples, the combinatorial dimension $\operatorname{vc}(\mathcal{F}, \varepsilon)$ is evidently a natural analogue in the general setting of the VC-dimension of a class of sets. However, the real power of this notion lies not in
its definition, but in the fact that it can be used to bound uniform covering numbers in direct analogy to the theory developed in the previous section. This is made precise by the following generalization of Theorem 7.16.

Theorem 7.30 (Mendelson-Vershynin). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$ that is uniformly bounded $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq 1$. Then we have
$$
\sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq\left(\frac{K}{\varepsilon}\right)^{K \mathrm{vc}(\mathcal{F}, \varepsilon / K)} \quad \text { for all } \varepsilon>0,
$$
where $K$ is a universal constant.
Note that Theorem 7.30 is indeed a generalization of Theorem 7.16: if $\mathcal{F}=\left\{\mathbf{1}_{C}: C \in \mathcal{C}\right\}$, then it is easily seen that $\operatorname{vc}(\mathcal{F}, \varepsilon)=\operatorname{vc}(\mathcal{C})$ for all $\varepsilon<1$, and thus we recover Theorem 7.16. On the other hand, unlike in the case of sets, Theorem 7.30 can bound the covering numbers of classes of functions with infinite metric dimension: for example, if we consider the class
$$
\mathcal{F}=\left\{f: \mathbb{R} \rightarrow[-1,1]:\|f\|_{\operatorname{var}} \leq V\right\},
$$
then Theorem 7.30 yields
$$
\sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq e^{\frac{K V}{\varepsilon} \log \frac{K}{\varepsilon}},
$$
so this bound on the covering numbers even grows superexponentially in $1 / \varepsilon$ (we will see in the next section that the optimal bound in this example is only exponential in $1 / \varepsilon$; however, the above bound suffices in most applications).

We now turn to the proof of Theorem 7.30. The main steps in the proof are precisely the same as in Theorem 7.16. We will first use probabilistic extraction to reduce the original continuous problem to a combinatorial problem; we already phrased the extraction Lemma 7.17 in terms of functions, so that no additional work is needed. Then, we will use a combinatorial principle to resolve the finite problem. The main challenge in the general setting is to prove a counterpart of Pajor's Theorem 7.19 that counts $\varepsilon$-shattered sets $(I, h)$. Let us begin by giving a precise statement of the requisite result.

Definition 7.31 ( $\varepsilon$-cube). A pair ( $I, h$ ) is called a $\varepsilon$-cube in $\mathcal{F}$ if $I \subseteq \mathbb{X}$, $h \in(\varepsilon \mathbb{Z})^{I}$, and the pair $(I, h)$ is $\varepsilon$-shattered by $\mathcal{F}$.

Thus an $\varepsilon$-cube is simply an $\varepsilon$-shattered pair $(I, h)$ such that the values of $h(x)$ are integer multiples of $\varepsilon$. The reason for the latter restriction is to ensure that the problem of counting $\varepsilon$-cubes is a combinatorial one: if $|\mathbb{X}|<\infty$ and $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$, then there are only a finite number of possibilities for $I$ and $h$. The following result is a form of Pajor's Theorem 7.19 for $\varepsilon$-cubes.

Theorem 7.32. Let $\mathcal{F}$ be a class of functions and let $\mu$ be a probability on $\mathbb{X}$. Then for any $\mathcal{G} \subseteq \mathcal{F}$ that is a c $\varepsilon$-packing of ( $\mathcal{F},\|\cdot\|_{L^{2}(\mu)}$ ), we have
$$
|\mathcal{G}|^{1 / 2} \leq \mid\{(I, h):(I, h) \text { is an } \varepsilon \text {-cube }\} \mid .
$$
Here $c$ is a universal constant.
Note that even in the special case of indicator functions, Theorem 7.32 yields a somewhat weaker result than Theorem 7.19. While these two results and their proofs are very much in the same spirit, there is a genuninely new difficulty that arises in the setting of functions that must be overcome by Theorem 7.32 and that accounts for the difference between the two results. To understand the problem, note that for indicator functions $\mathbf{1}_{C}(x) \neq \mathbf{1}_{D}(x)$ necessarily implies $\mathbf{1}_{C}(x) \leq 0$ and $\mathbf{1}_{D}(x) \geq 1$ or vice versa, so a shattered set is automatically 1-shattered. On the other hand, for arbitrary functions $f(x) \neq g(x)$ does not imply $f(x) \leq h$ and $g(x) \geq h+\varepsilon$ or vice versa, as is needed in the definition of $\varepsilon$-shattering. In the process of counting $\varepsilon$-shattered sets we will necessarily have to throw out some of the functions in $\mathcal{G}$ that happen to take values in the forbidden regions $[h, h+\varepsilon]$, and the key difficulty in the proof is to ensure that we do not discard too many of these functions. The assumption that $\mathcal{G}$ is a $c \varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$ is needed to ensure that we can find coordinates on which there are many functions in 9 that do not take values in $[h, h+\varepsilon]$. On the other hand, after throwing out the "bad" functions we will only be able to ensure that we have $|\mathcal{G}|^{1 / 2}$ functions left over, which accounts for the difference between the conclusions of Theorems 7.32 and 7.19. These ideas will be made precise in the proof.

Before proving Theorem 7.32, however, let us first complete the proof of Theorem 7.30 as we now have all the necessary ingredients to do so. We begin by formulating an analogue of the Sauer-Shelah lemma in the present setting.

Corollary 7.33. Let $\mathcal{F}$ be a class of functions on a finite set $\mathbb{X}$ with $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$. Then for any probability $\mu$ and $c \varepsilon$-packing $\mathcal{G}$ of $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$
$$
|\mathcal{G}|^{1 / 2} \leq \sum_{k=0}^{\operatorname{vc}(\mathcal{F}, \varepsilon)}\binom{|\mathbb{X}|}{k}\left(\frac{2}{\varepsilon}\right)^{k} \leq\left(\frac{2 e|\mathbb{X}|}{\varepsilon \operatorname{vc}(\mathcal{F}, \varepsilon)}\right)^{\operatorname{vc}(\mathcal{F}, \varepsilon)} .
$$
Proof. If $(I, h)$ is an $\varepsilon$-cube, then $h(x)$ is an integer multiple of $\varepsilon$ and we must have $-1 \leq h(x)<1$ as $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$. Thus, for a given $I \subseteq \mathbb{X}$, there can be at most $\left(\frac{2}{\varepsilon}\right)^{|I|} \varepsilon$-cubes $(I, h)$. There are consequently at most $\binom{|\mathbb{X}|}{k}\left(\frac{2}{\varepsilon}\right)^{k}$ $\varepsilon$-cubes $(I, h)$ with $|I|=k$. By definition, however, any $\varepsilon$-cube $(I, h)$ must have $|I| \leq \mathrm{vc}(\mathcal{F}, \varepsilon)$. Thus the first inequality follows from Theorem 7.32, while the second inequality follows as in the proof of Lemma 7.12. \(\square\)

We can now complete the proof of Theorem 7.30.
Proof (Theorem 7.30). Let $\mu$ be any probability on $\mathbb{X}$, and let $\mathcal{G}=\left\{f_{1}, \ldots, f_{m}\right\}$ be a maximal $\varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$. By Lemma 7.17, there exist $r<$ $c \varepsilon^{-4} \log m$ points $x_{1}, \ldots, x_{r}$ such that $\mathcal{G}$ is an $\varepsilon / 2$-packing of $\mu^{x}=\frac{1}{r} \sum_{k=1}^{r} \delta_{x_{k}}$. Using Corollary 7.33 and arguing as in the proof of Theorem 7.16 yields
$$
m^{1 / 2} \leq\left(\frac{\log m}{\mathrm{vc}(\mathcal{F}, \varepsilon / 2 c)} \frac{4 e c}{\varepsilon^{5}}\right)^{\mathrm{vc}(\mathcal{F}, \varepsilon / 2 c)} \leq m^{1 / 4}\left(\frac{4(4 e c)^{1 / 5}}{\varepsilon}\right)^{5 \mathrm{vc}(\mathcal{F}, \varepsilon / 2 c)} .
$$
As $N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq m$, the proof is readily completed. \(\square\)

The remainder of this section is devoted to the proof of Theorem 7.32. Let us first recall how we proved the analogous result for classes of sets: first, we introduced a structure, called a splitting tree, to help us count shattered sets. A shattered set corresponds to a complete splitting tree, but these are hard to find. Instead, we proved a sort of Ramsey principle: any splitting tree contains at least as many complete subtrees as the number of leaves in the tree. For a class of sets $\mathcal{C}$, it was trivial to construct a splitting tree with $|\mathcal{C}|$ leaves in a greedy fashion, and thus the result followed.

We will follow exactly the same approach in the proof of Theorem 7.32. Let us begin by defining the analogue of a splitting tree in the present setting.

Definition 7.34 ( $\varepsilon$-splitting tree). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. A $\mathcal{F}$-tree A is called an $\varepsilon$-splitting tree if every $\mathcal{A} \in \mathrm{A}$ that is not a leaf satisfies:
\begin{itemize}
\item[1.] $\mathcal{A}$ has exactly two children $\mathcal{A}_{+}$and $\mathcal{A}_{-}$;
\item[2.] There exist $x_{\mathcal{A}} \in \mathbb{X}$ and $h_{\mathcal{A}} \in \varepsilon \mathbb{Z}$ such that
$$
f\left(x_{\mathcal{A}}\right) \leq h_{\mathcal{A}} \quad \text { for } f \in \mathcal{A}_{-}, \quad f\left(x_{\mathcal{A}}\right) \geq h_{\mathcal{A}}+\varepsilon \quad \text { for } f \in \mathcal{A}_{+} .
$$
\end{itemize}

In exact analogy to the previous section (cf. Definition 7.21 and the discussion thereafter), an $\varepsilon$-cube corresponds to a complete $\varepsilon$-splitting tree, while any $\varepsilon$-splitting tree contains at least as many complete subtrees as leaves.

Lemma 7.35. Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. For any $\varepsilon$-splitting tree A
$$
\mid\{\text { leaves of } \mathrm{A}\}|\leq|\{(I, h):(I, h) \text { is an } \varepsilon \text {-cube }\} \mid .
$$
Proof. The proof is identical to that of Lemma 7.22. \(\square\)

It only remains to construct an $\varepsilon$-splitting tree. While this was trivial in the case of sets, it is here that the difficulties arise in the general setting.

Let us recall in more detail how we constructed a splitting tree for a class $\mathcal{F}$ of indicator functions of sets. Let $\mathcal{A}=\left\{\mathbf{1}_{C}: C \in \mathcal{C}\right\}$ be a class of indicators. Note that for indicator functions, $\mathbf{1}_{C} \neq \mathbf{1}_{D}$ necessarily implies that $\mathbf{1}_{C}(x)=0$ and $\mathbf{1}_{D}(x)=1$, or vice versa, for some $x \in \mathbb{X}$. Therefore, as long as $\mathcal{A}$ is not a singleton, we can partition $\mathcal{A}$ into two nonempty sets $\mathcal{A}_{+}=\left\{\mathbf{1}_{C} \in \mathcal{A}: \mathbf{1}_{C}(x)=1\right\}$ and $\mathcal{A}_{-}=\left\{\mathbf{1}_{C} \in \mathcal{A}: \mathbf{1}_{C}(x)=0\right\}$. We can now repeatedly apply this construction, starting at the root $\mathcal{F}$, until all of the leaves of the resulting tree are singletons. The key point of this construction is that nothing was lost in the process, so the leaves of the tree must form a partition of $\mathcal{F}$. But each leaf is a singleton, so there are $|\mathcal{F}|$ leaves.

Let us now attempt to apply the same idea to a general class of functions $\mathcal{F}$. Consider a set of functions $\mathcal{A} \subseteq \mathcal{F}$ that is not a singleton. Unlike in the case of indicators, $f \neq g$ does not imply that $f(x) \leq h$ and $g(x) \geq h+\varepsilon$, or vice versa, for some $x \in \mathbb{X}$ and $h \in \mathbb{R}$, as is needed for the construction of the children of $\mathcal{A}$. Thus we must assume some form of separation between the elements of $\mathcal{A}$. The minimal assumption we could impose is that $\mathcal{A}$ is an $\varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{\infty}\right)$ : this would ensure that $\|f-g\|_{\infty} \geq \varepsilon$, and thus the above conclusion would follow. Therefore, if we introduce this assumption, then both $\mathcal{A}_{+}=\{f \in \mathcal{A}: f(x) \leq h\}$ and $\mathcal{A}_{-}=\{f \in \mathcal{A}: f(x) \geq h+\varepsilon\}$ are nonempty and satisfy the definition of an $\varepsilon$-splitting tree. However, $\mathcal{A}_{+}$ and $\mathcal{A}_{-}$no longer form a partition of $\mathcal{A}$ : it is very likely that some of the functions in $\mathcal{A}$ happen to take values in the "forbidden" region $[h, h+\varepsilon]$, and these functions must be thrown out in the construction of the tree. The key problem that we face is that we do not know how many functions we throw out, and thus we have no control over the number of leaves in the tree.

To surmount this problem, it is essential to find a coordinate $x$ and level $h$ at which we can split the set $\mathcal{A}$ without discarding too many functions. This is precisely the content of the following result. The price we pay is that the assumption that $\mathcal{A}$ is a packing in ( $\mathcal{F},\|\cdot\|_{\infty}$ ) is too weak to make this happen: we need the stronger assumption that $\mathcal{A}$ is a packing in $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$.

Proposition 7.36 (Controlled splitting). Let $\mathcal{F}$ be a class of functions and $\mu$ be a probability on $\mathbb{X}$. Let $\mathcal{A}$ be a c $\varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$ with $|\mathcal{A}| \geq 2$. Then there exist $x \in \mathbb{X}$ and $h \in \varepsilon \mathbb{Z}$ such that the sets
$$
\mathcal{A}_{-}=\{f \in \mathcal{A}: f(x) \leq h\}, \quad \mathcal{A}_{+}=\{f \in \mathcal{A}: f(x) \geq h+\varepsilon\}
$$
satisfy $\left|\mathcal{A}_{+}\right|^{1 / 2}+\left|\mathcal{A}_{-}\right|^{1 / 2}>|\mathcal{A}|^{1 / 2}$.
Proof. The idea is quite simple. Let us choose two random elements $a, a^{\prime} \in \mathcal{A}$ drawn uniformly and independently. By assumption $\left\|a-a^{\prime}\right\|_{L^{2}(\mu)} \geq c \varepsilon$ as long as $a \neq a^{\prime}$, which happens with probability $1-\frac{1}{|\mathcal{A}|} \geq \frac{1}{2}$. Thus
$$
\frac{c^{2} \varepsilon^{2}}{2} \leq\left(1-\frac{1}{|\mathcal{A}|}\right) c^{2} \varepsilon^{2} \leq \mathbf{E}\left\|a-a^{\prime}\right\|_{L^{2}(\mu)}^{2}=\int \mathbf{E}\left|a(x)-a^{\prime}(x)\right|^{2} \mu(d x) .
$$
Thus we can certainly choose $x \in \mathbb{X}$ such that
$$
\frac{c^{2} \varepsilon^{2}}{2} \leq \mathbf{E}\left|a(x)-a^{\prime}(x)\right|^{2}=2 \operatorname{Var}[a(x)] .
$$
We now want to find $h \in \varepsilon \mathbb{Z}$ such that
$$
\mathbf{P}[a(x) \leq h]^{1 / 2}+\mathbf{P}[a(x) \geq h+\varepsilon]^{1 / 2}>1 .
$$
Indeed, as we have $\mathbf{P}[a(x) \leq h]=\frac{\left|\mathcal{A}_{-}\right|}{|\mathcal{A}|}$ and $\mathbf{P}[a(x) \geq h+\varepsilon]=\frac{\left|\mathcal{A}_{+}\right|}{|\mathcal{A}|}$, the proof would evidently be complete once we can find such an $h$.

At this point, it seems the proof should reduce to a general probabilistic principle: if $\operatorname{Var}[X] \geq C^{2} \varepsilon^{2}$ for $C \gg 1$, then it should not be possible that most of the probability mass of $X$ is concentrated in an interval of size $\leq \varepsilon$. This is precisely the statement of the following result to be proved below.

Lemma 7.37. There is a universal constant $C$ such that if $\operatorname{Var}[X] \geq C^{2} \varepsilon^{2}$, then there exists $b \in \mathbb{R}$ such that $\mathbf{P}[X \leq b]^{1 / 2}+\mathbf{P}[X \geq b+\varepsilon]^{1 / 2}>1$.

The only remaining issue is that Lemma 7.37 yields $b \in \mathbb{R}$, while we need $h \in \varepsilon \mathbb{Z}$. This is easily resolved, however. Choose the universal constant $c=4 C$. As we have $\operatorname{Var}[a(x)] \geq C^{2}(2 \varepsilon)^{2}$, Lemma 7.37 yields $b \in \mathbb{R}$ such that
$$
\mathbf{P}[a(x) \leq b]^{1 / 2}+\mathbf{P}[a(x) \geq b+2 \varepsilon]^{1 / 2}>1 .
$$
Now choose $h$ to be the value of $b$ rounded upwards to the nearest multiple of $\varepsilon$. Then $b \leq h \leq b+\varepsilon$, and the proof is readily completed. \(\square\)

It remains to prove the small deviation principle used above.
Proof (Lemma 7.37). We prove the contrapositive. Suppose the conclusion fails, that is, that $\mathbf{P}[X \leq b]^{1 / 2}+\mathbf{P}[X \geq b+\varepsilon]^{1 / 2} \leq 1$ for all $b \in \mathbb{R}$. Then
$$
\mathbf{P}[X>b+\varepsilon] \leq \mathbf{P}[X>b]^{2}, \quad \mathbf{P}[X<b] \leq \mathbf{P}[X<b+\varepsilon]^{2} \quad \text { for all } b \in \mathbb{R},
$$
where we used $\mathbf{P}[X \leq b] \leq \mathbf{P}[X \leq b]^{1 / 2}\left(\mathbf{P}[X \geq b+\varepsilon] \leq \mathbf{P}[X \geq b+\varepsilon]^{1 / 2}\right)$ in the first (second) inequality. Let $M=\operatorname{med}(X)$ be the median of $X$. Iterating these inequalities starting from $\mathbf{P}[X>M] \leq \frac{1}{2}\left(\mathbf{P}[X<M] \leq \frac{1}{2}\right)$ yields
$$
\mathbf{P}[X>M+k \varepsilon] \leq 2^{-2^{k}}, \quad \mathbf{P}[X<M-k \varepsilon] \leq 2^{-2^{k}} \quad \text { for all } k \in \mathbb{N} .
$$
Thus the random variable $X$ has very thin tail probabilties. But a random variable with thin tails certainly cannot have large variance: to be precise,
$$
\operatorname{Var}[X] \leq \mathbf{E}\left[(X-M)^{2}\right]=\sum_{k=0}^{\infty} \int_{k \varepsilon}^{(k+1) \varepsilon} 2 t \mathbf{P}[|X-M|>t] d t<C^{2} \varepsilon^{2}
$$
with $C^{2}=\sum_{k=0}^{\infty} 4(k+1) 2^{-2^{k}}$. Thus the contrapositive is proved. \(\square\)

With Proposition 7.36 in hand, we can now construct a large $\varepsilon$-splitting tree in a greedy fashion in the same manner as we did in the case of sets.

Corollary 7.38. Let $\mathcal{F}$ be a class of functions and $\mu$ be a probability on $\mathbb{X}$. Let $\mathcal{G}$ be a c $\varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}\right)$. There exists a $\varepsilon$-splitting tree A with
$$
\mid\{\text { leaves of } \mathrm{A}\}\left|\geq|\mathcal{G}|^{1 / 2} .\right.
$$

Proof. Grow the $\varepsilon$-splitting tree A by starting with $\mathcal{G}$ as the root and repeatedly splitting the leaves of the tree into two subsets using Proposition 7.36 until all leaves are singletons. By construction, we have $\left|\mathcal{A}_{+}\right|^{1 / 2}+\left|\mathcal{A}_{-}\right|^{1 / 2}>$ $|\mathcal{A}|^{1 / 2}$ for every $\mathcal{A} \in \mathrm{A}$. Iterating this bound starting at the root gives
$$
|\mathcal{G}|^{1 / 2}<\sum_{\mathcal{A} \text { is a leaf }}|\mathcal{A}|^{1 / 2}=\mid\{\text { leaves in } \mathrm{A}\} \mid,
$$
and the proof is complete. \(\square\)

Combining Lemma 7.35 and Corollary 7.38 yields Theorem 7.32.
Remark 7.39. There is nothing special about the power $|\mathcal{G}|^{1 / 2}$ in Theorem 7.32: the statement remains valid if $|\mathcal{G}|^{1 / 2}$ is replaced by $|\mathcal{G}|^{1-\alpha}$ for any $0<\alpha<1$ at the expense of changing the value of the universal constant $c$. To see this, note that the origin of the power $\frac{1}{2}$ is in Lemma 7.37, where the precise value of the power is however entirely irrelevant in the proof. We have stated the above results in terms of $|\mathcal{G}|^{1 / 2}$ merely to avoid notational distractions (the value of the power ultimately affects only the constants in Theorem 7.30).

\section*{Problems}
7.12 (VC-subgraph classes and pseudodimension). There is a simple method to extend the bound of Theorem 7.16 for classes of sets to classes of functions without introducing the notion of combinatorial dimension. Given a class of functions $\mathcal{F}$ on a set $\mathbb{X}$, define an associated class of sets $\mathcal{C}_{\mathcal{F}}$ as
$$
\mathcal{C}_{\mathcal{F}}:=\{C \subseteq \mathbb{X} \times \mathbb{R}: C=\{(x, t): t<f(x)\}, f \in \mathcal{F}\} .
$$
That is, $\mathcal{C}_{\mathcal{F}}$ is the class of subgraphs of functions in $\mathcal{F}$. We now define the pseudodimension $\mathrm{vc}(\mathcal{F})$ as the VC-dimension $\mathrm{vc}\left(\mathcal{C}_{\mathcal{F}}\right)$ of the subgraphs.
\begin{itemize}
\item[a.] Deduce directly from Theorem 7.16 that if $\mathcal{F}$ is a class of functions such that $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$, then there is a universal constant $K$ such that
$$
\sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq\left(\frac{K}{\varepsilon}\right)^{K \mathrm{vc}(\mathcal{F})} \quad \text { for all } \varepsilon<1 .
$$
Hint: consider $\left(\mathcal{C}_{\mathcal{F}},\|\cdot\|_{L^{2}(\mu \otimes \lambda)}\right)$ with $\lambda$ the uniform distribution on $[-1,1]$.
\item[b.] Show that the linear class $\mathcal{F}$ in Example 7.28 satisfies $\operatorname{vc}(\mathcal{F})<\infty$, but that the bounded variation class in Example 7.29 satisfies $\operatorname{vc}(\mathcal{F})=\infty$.
\end{itemize}

At first sight, pseudodimension and combinatorial dimension seem to yield two distinct methods to bound the uniform covering numbers of function classes. However, this is not the case: the result of part a. is none other than a special case of Theorem 7.30 for classes of finite metric dimension.
\begin{itemize}
\item[c.] Show that $\mathrm{vc}(\mathcal{F})=\sup _{\varepsilon>0} \mathrm{vc}(\mathcal{F}, \varepsilon)$, and conclude that the result of part a. follows as a special case of Theorem 7.30.
\end{itemize}
7.13 (Combinatorial dimension of convex classes). The notion of combinatorial dimension is designed to be meaningful for any class of functions $\mathcal{F}$. If we assume that the class $\mathcal{F}$ is convex, however, the combinatorial dimension can be given a simple geometric interpretation: $(\mathcal{F}, \varepsilon)$ is the largest dimension of a cube of side length $\varepsilon$ that is contained in a coordinate projection of $\mathcal{F}$.
\begin{itemize}
\item[a.] Suppose that $\mathcal{F}$ is convex. Show that
$$
(I, h) \text { is } \varepsilon \text {-shattered if and only if }\left.\quad \mathcal{F}\right|_{I} \supseteq h+[0, \varepsilon]^{I} .
$$
Hint: assume the conclusion is false; use the separating hyperplane theorem and reason as in Example 7.28 to generate a contradiction.
\item[b.] Suppose that $\mathcal{F}$ is convex and symmetric. Show that
$$
I \text { is } \varepsilon \text {-shattered if and only if }\left.\mathcal{F}\right|_{I} \supseteq\left[-\frac{\varepsilon}{2}, \frac{\varepsilon}{2}\right]^{I} .
$$
Hint: reason as in Example 7.29.
\end{itemize}
If $\mathcal{F}$ is not convex, one might expect that $(I, h)$ is $\varepsilon$-shattered if and only if the convex hull of $\mathcal{F}$ contains a cube conv $\left.\mathcal{F}\right|_{I} \supseteq h+[0, \varepsilon]^{I}$. This is not true, however: conv $\mathcal{F}$ can have many more shattered sets than $\mathcal{F}$ itself.
\begin{itemize}
\item[c.] Let $\mathcal{F}=\left\{\mathbf{1}_{\{i\}}: i \in \mathbb{N}\right\}$ be a class of indicator functions on $\mathbb{N}$. Show that $\operatorname{vc}(\mathcal{F}, \varepsilon)=1$ for all $\varepsilon<1$, but that $\operatorname{vc}(\operatorname{conv} \mathcal{F}, \varepsilon)$ diverges as $\varepsilon \downarrow 0$. Thus the convex hull of a finite-dimensional class can even be infinite-dimensional.
\end{itemize}
This example raises a basic question: when $\mathcal{F}$ is not convex, what can be said about the combinatorial dimension of the convex hull $\operatorname{vc}(\operatorname{conv} \mathcal{F}, \varepsilon)$ in terms of $\operatorname{vc}(\mathcal{F}, \varepsilon)$ ? Surprisingly, Theorem 7.30 can help us address this question.
\begin{itemize}
\item[d.] If $\left\{x_{1}, \ldots, x_{n}\right\} \subseteq \mathbb{X}$ is $\varepsilon$-shattered by $\mathcal{F}$ and $g_{1}, \ldots, g_{n} \sim$ i.i.d. $N(0,1)$, prove
$$
\ell_{I}(\mathcal{F}):=\mathbf{E}\left[\sup _{f \in \mathcal{F}} \sum_{i=1}^{n} g_{i} f\left(x_{i}\right)\right] \gtrsim \varepsilon n .
$$
Hint: replace $f\left(x_{i}\right)$ by $f\left(x_{i}\right)-h_{i}-\frac{\varepsilon}{2}$ in the definition of $\ell_{I}(\mathcal{F})$, and choose the functions $f$ to cancel the signs of the Gaussian variables $g_{i}$.
\item[e.] Suppose that $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$. Show that for any $\delta>0$
$$
\begin{aligned}
\ell_{I}(\mathcal{F}) & \lesssim n \delta+\sqrt{n} \int_{\delta}^{2} \sqrt{K \mathrm{vc}(\mathcal{F}, t / K) \log (K / t)} d t \\
& \lesssim n \delta+\sqrt{n \mathrm{vc}(\mathcal{F}, \delta / K)}
\end{aligned}
$$
Hint: recall Theorem 5.31.
\end{itemize}
f. Let $\mathcal{F}$ be a class of functions such that $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$. Show that
$$
\mathrm{vc}(\operatorname{conv} \mathcal{F}, L \varepsilon) \leq \frac{\mathrm{vc}(\mathcal{F}, \varepsilon)}{\varepsilon^{2}} \quad \text { for all } \varepsilon>0,
$$
where $L$ is a universal constant.
Hint: show that $\ell_{I}(\mathcal{F})=\ell_{I}(\operatorname{conv} \mathcal{F})$ and combine the previous two parts.
7.14 (Elton's theorem). The notion of combinatorial dimension has its origin not in probability theory but in geometric functional analysis. Let us use the machinery we have developed to prove a classic result in this direction.

Let $\left(B,\|\cdot\|_{B}\right)$ be a Banach space. We are interested in the question whether the finite-dimensional Banach space $\ell_{1}^{n}$ embeds into $B$ : that is, whether one can find vectors $x_{1}, \ldots, x_{n} \in B$ whose linear span is isomorphic to $\ell_{1}^{n}$ in the sense that there exist constants $C_{1}, C_{2}$ (independent of $n$ ) such that
$$
C_{1} \sum_{i=1}^{n}\left|a_{i}\right| \leq\left\|\sum_{i=1}^{n} a_{i} x_{i}\right\|_{B} \leq C_{2} \sum_{i=1}^{n}\left|a_{i}\right| \quad \text { for all } a \in \mathbb{R}^{n} .
$$
The upper bound is trivial: if we choose any $x_{1}, \ldots, x_{n}$ in the unit ball of $B$ (i.e., $\left\|x_{i}\right\|_{B} \leq 1$ ) then the upper bound holds for $C_{2}=1$ by the triangle inequality. The difficulty is to understand what spaces $B$ admit a lower bound.

If the lower bound holds, then we obtain as a special case that
$$
\left\| \pm x_{1} \pm \cdots \pm x_{n}\right\|_{B} \geq C_{1} n
$$
for all possible choices of signs; when this is the case, we say that $\ell_{1}^{n}$ sign-embeds into $B$. The converse is far from clear, however: if $\ell_{1}^{n}$ sign-embeds into $B$, does this already imply a full embedding as defined above?

Elton's theorem provides an answer to this question. In fact, Elton only makes the weaker assumption that the sign-embedding holds "on average" in the sense that there exist $x_{1}, \ldots, x_{n}$ in the unit ball of $B$ and $\delta>0$ such that
$$
\mathbf{E}\left\|\sum_{i=1}^{n} \varepsilon_{i} x_{i}\right\|_{B} \geq \delta n,
$$
where $\varepsilon_{1}, \ldots, \varepsilon_{n}$ are i.i.d. symmetric Bernoulli variables (random signs). Under this assumption, we will prove the following quantitative form of Elton's theorem: there is a subset $I \subseteq\{1, \ldots, n\}$ of cardinality $|I| \geq c \delta^{2} n$ such that
$$
c \delta \sum_{i \in I}\left|a_{i}\right| \leq\left\|\sum_{i \in I} a_{i} x_{i}\right\|_{B} \leq \sum_{i \in I}\left|a_{i}\right| \quad \text { for all } a \in \mathbb{R}^{n},
$$
where $c$ is a universal constant. Thus the existence of a random signembedding of $\ell_{1}^{n}$ with dimension $n$ and constant $\delta$ implies the existence of an embedding of $\ell_{1}^{n^{\prime}}$ with dimension $n^{\prime} \gtrsim n$ and constant $\gtrsim \delta$.
\begin{itemize}
\item[a.] Let $B_{1}^{*}$ be the unit ball in the dual space of $B$, and define
$$
\mathcal{F}=\left\{f:\left\{x_{1}, \ldots, x_{n}\right\} \rightarrow \mathbb{R}: f(x)=\langle y, x\rangle, y \in B_{1}^{*}\right\} .
$$
Show that $\left\{x_{i}: i \in I\right\}$ is $2 \varepsilon$-shattered by $\mathcal{F}$ if and only if
$$
\left\|\sum_{i \in I} a_{i} x_{i}\right\|_{B}=\sup _{f \in \mathcal{F}} \sum_{i \in I} a_{i} f\left(x_{i}\right) \geq \varepsilon \sum_{i \in I}\left|a_{i}\right| \quad \text { for all } a \in \mathbb{R}^{n} .
$$
Hint: use the ideas from the first part of Problem 7.13.
\item[b.] Show that for all $\varepsilon>0$
$$
\mathbf{E}\left\|\sum_{i=1}^{n} \varepsilon_{i} x_{i}\right\|_{B} \lesssim n \varepsilon+\sqrt{n \operatorname{vc}(\mathcal{F}, \varepsilon / K)} .
$$
Hint: argue as in the second part of Problem 7.13.
\item[c.] Complete the proof of Elton's theorem in the form stated above.
\end{itemize}

\subsection*{7.4 The iteration method}

We have developed in the previous section a powerful combinatorial bound on the uniform covering numbers of classes of functions. This bound suffices in many cases to obtain distribution-free control of the supremum of empirical processes. It is of significant interest, however, to understand how sharp such bounds are in general: does combinatorial dimension capture completely the size of the uniform covering numbers? To gain some insight into this question, let us begin by developing a simple lower bound.

Lemma 7.40. Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$ that is uniformly bounded $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq 1$. Then for universal constants $C, c$ and all $\varepsilon>0$
$$
\frac{1}{8} \mathrm{vc}(\mathcal{F}, 4 \varepsilon) \leq \log \sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq C \mathrm{vc}(\mathcal{F}, c \varepsilon) \log \left(\frac{C}{\varepsilon}\right) .
$$
Proof. The upper bound is Theorem 7.30. To prove the lower bound, let $(I, h)$ be a $4 \varepsilon$-shattered pair with $|I|=\mathrm{vc}(\mathcal{F}, 4 \varepsilon)$, and let $\mu$ be the uniform distribution on $I$. The proof follows once we show $\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \geq|I| / 8$.

To establish this claim, choose for every $J \subseteq I$ a function $f_{J} \in \mathcal{F}$ such that $f_{J}(x) \leq h(x)$ for $x \in J$ and $f_{J}(x) \geq h(x)+4 \varepsilon$ for $x \in I \backslash J$. Then $\left\|f_{J}-f_{J^{\prime}}\right\|_{L^{2}(\mu)} \geq 4 \varepsilon \sqrt{|I|^{-1}\left|J \triangle J^{\prime}\right|}$ for every $J, J^{\prime} \subseteq I$. By Lemma 7.24, there exists a family $\mathcal{J}$ of subsets of $I$ with $|\mathcal{J}| \geq e^{|I| / 8}$ such that $\left|J \triangle J^{\prime}\right| \geq|I| / 4$ for every $J, J^{\prime} \in \mathcal{J}, J \neq J^{\prime}$. Then $\left\{f_{J}: J \in \mathcal{J}\right\}$ is evidently a $2 \varepsilon$-packing of $\mathcal{F}$, and the claim follows by the duality between packing and covering. \(\square\)

Lemma 7.40 suggests that our combinatorial bounds are not far from being sharp: up to universal constants, the lower and upper bounds in Lemma 7.40 differ only by a logarithmic factor $\sim \log (1 / \varepsilon)$. The immediate question that arises at this point is whether we can close the gap between the upper and lower bounds: perhaps an improved upper bound can eliminate the logarithmic factor, or perhaps an improved lower bound can add an additional logarithmic factor? Unfortunately, no improvement of this kind is possible: the logarithmic factor is sharp for some classes $\mathcal{F}$ but not for others.

Example 7.41. Let $\mathbb{X}=\mathbb{N}$ and $\mathcal{F}=\left\{\mathbf{1}_{\{i\}}: i \in \mathbb{N}\right\}$. Then $\operatorname{vc}(\mathcal{F}, \varepsilon)=1$ for all $0<\varepsilon \leq 1$. On the other hand, if $\mu$ is the uniform distribution on $\mathbb{N} \cap\left[1,1 / 8 \varepsilon^{2}\right]$, then we have $\left\|\mathbf{1}_{\{i\}}-\mathbf{1}_{\{j\}}\right\|_{L^{2}(\mu)}>2 \varepsilon$ for all $i, j \leq\left\lceil 1 / 8 \varepsilon^{2}\right\rceil, i \neq j$, which implies $\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \gtrsim \log (1 / \varepsilon)$ by duality of packing and covering. Thus in this case the logarithmic factor in the upper bound of Lemma 7.40 is sharp.

Example 7.42. Let $\mathbb{X}=[0,1]$ and $\mathcal{F}=\{f \in \operatorname{Lip}(\mathbb{X}): 0 \leq f \leq 1\}$. It is easily shown as in Example 7.29 that $\operatorname{vc}(\mathcal{F}, \varepsilon)=1+\lfloor 1 / \varepsilon\rfloor$ for all $0<\varepsilon \leq 1$ (the upper bound follows immediately from Example 7.29; for the lower bound, repeating the proof in Example 7.29 with piecewise linear functions $f_{J}$ shows that $I=\{k \varepsilon: 0 \leq k \leq\lfloor 1 / \varepsilon\rfloor\}$ is $\varepsilon$-shattered). On the other hand, we have proved in Lemma 5.16 that $\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \lesssim 1 / \varepsilon$ for every probability measure $\mu$. Thus in this case the lower bound in Lemma 7.40 is sharp, while the upper bound contains an unnecessary logarithmic factor.

For what classes must the logarithmic factor to appear and when it is unnecessary? In the remainder of this section, we will develop a method that will make it possible in many cases to resolve the mystery of the logarithmic factor. In concrete applications this will often not yield a major improvement: the logarithmic factor tends to be innocuous except in borderline cases. Nonetheless, a better understanding of uniform covering bounds can lead to sharper results in certain problems, and deepens our fundamental understanding of the connections between covering numbers and combinatorial dimension. More importantly, the iteration method that we will develop for this purpose is of significant interest in its own right, and can be used to great effect in many other problems (see, for example, Problem 7.17 below).

In order to understand how one might eliminate the logarithmic factor, let us begin with an elementary observation. While this might not be entirely obvious at first sight, the bound of Theorem 7.30 depends on two distinct scales: on the one hand, we are covering the class $\mathcal{F}$ by balls of radius $\varepsilon$; on the other hand, we have assumed that the class $\mathcal{F}$ is itself uniformly bounded by $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq 1$. If we were to assume instead that $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq a$, then applying Theorem 7.30 to the scaled class $\mathcal{F} / a$ readily yields
$$
\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq C \operatorname{vc}(\mathcal{F}, c \varepsilon) \log \left(\frac{C a}{\varepsilon}\right)
$$
for every $\varepsilon>0$ and every probability measure $\mu$. Thus the logarithmic factor in Lemma 7.40 does not depend on $\varepsilon$, but rather on the ratio $\varepsilon / a$ between the
scale of the cover and the size of the class $\mathcal{F}$. The logarithmic factor would disappear entirely if $a \lesssim \varepsilon$, but this is not adequate: the size of the class $\mathcal{F}$ is fixed, while we are interested in the behavior of the covering numbers as $\varepsilon \downarrow 0$. Nonetheless, we will be able to exploit the fact that we have better covering number bounds for classes with controlled size to systematically improve our covering number bounds for arbitrary classes. This is the idea behind the iteration method, which we develop presently in a general setting.

Let $(T, d)$ be a metric space, and suppose that can bound the covering number of any ball $B(t, 2 \varepsilon)$ of radius $2 \varepsilon$ by balls of radius $\varepsilon$ as follows:
$$
\log N(T \cap B(t, 2 \varepsilon), d, \varepsilon) \leq \varphi(\varepsilon) .
$$
We would like to obtain a bound on the covering number $N(T, d, \varepsilon)$ of the entire set $T$. To this end, let us first cover $T$ by $N(T, d, 2 \varepsilon)$ balls of radius $2 \varepsilon$, and then cover each of these balls by balls of radius $\varepsilon$. Then evidently the union of the latter balls is a cover of $T$ by balls of radius $\varepsilon$, and there are at most $e^{\varphi(\varepsilon)} N(T, d, 2 \varepsilon)$ such balls. We have therefore shown that
$$
\log N(T, d, \varepsilon) \leq \varphi(\varepsilon)+\log N(T, d, 2 \varepsilon) .
$$
We can now iterate this bound to obtain
$$
\log N(T, d, \varepsilon) \leq \sum_{k=0}^{\infty} \varphi\left(2^{k} \varepsilon\right)
$$
(note that if $T$ has finite diameter, then $\log N\left(T, d, 2^{k} \varepsilon\right)=0$ for $k$ sufficiently large and the remainder term in the iteration vanishes; while if $T$ has infinite diameter, then $\varphi(\varepsilon) \geq \log 2$ for all $\varepsilon>0$ and the inequality holds trivially).

Despite its simplicity, this procedure already explains the difference between Examples 7.41 and 7.42. Let us assume for the moment that we can apply the above iteration method with $\varphi(\varepsilon) \lesssim \mathrm{vc}(\mathcal{F}, c \varepsilon)$ (this is not entirely obvious at this point, but this idea will be made precise in the remainder of this section). In Example 7.42, we have $\varphi(\varepsilon) \lesssim 1 / \varepsilon$, so
$$
\log N(T, d, \varepsilon) \lesssim \frac{1}{\varepsilon} \sum_{k=0}^{\infty} 2^{-k} \lesssim \frac{1}{\varepsilon} .
$$
Thus we have eliminated the logarithmic term in Lemma 7.40! On the other hand, in Example 7.41 we have $\varphi(\varepsilon) \lesssim 1$ and $\operatorname{vc}(\mathcal{F}, \varepsilon)=0$ for $\varepsilon>1$, so that
$$
\log N(T, d, \varepsilon) \leq \sum_{k=0}^{\log (1 / c \varepsilon)} \varphi\left(2^{k} \varepsilon\right) \lesssim \log \left(\frac{1}{c \varepsilon}\right) .
$$
Thus in this case the logarithmic term in Lemma 7.40 remains in place. This computation explains much of the mystery of the logarithmic term: the lower bound in Lemma 7.40 is sharp for infinite-dimensional classes for which the combinatorial dimension $\operatorname{vc}(\mathcal{F}, \varepsilon)$ is at least polynomial in $1 / \varepsilon$, while the upper bound is sharp for finite-dimensional classes when $\operatorname{vc}(\mathcal{F}, \varepsilon)$ is constant.

Remark 7.43. The iteration method should be understood as the direct analogue for covering numbers of the chaining method. In the chaining method, we aim to obtain a bound on the supremum of a general random process on $T$ starting from such a bound for the special case where the cardinality $|T|$ is controlled. To this end, we approximate the supremum of a general process by the supremum over a finite set plus a remainder term that is of the same form as the original supremum, and iterate this bound until the remainder term is eliminated. In a completely analogous manner, the iteration method allows to obtain a bound on the covering number of the set $T$ starting from such a bound for the special case where the diameter of $T$ is controlled. Even if we can directly estimate $N(T, d, \varepsilon)$ as in Lemma 7.40, iteration systematically improves this bound by exploiting the control on the diameter at each scale.

The above discussion contains the key idea that will be developed in the sequel. Unfortunately, we cannot immediately apply the above computation to obtain bounds in terms of combinatorial dimension. In order to apply the simple iteration method developed above, we would require that
$$
\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq C \operatorname{vc}(\mathcal{F}, c \varepsilon) \log \left(\frac{C a}{\varepsilon}\right)
$$
for all $\varepsilon>0$ whenever $\sup _{f \in \mathcal{F}}\|f\|_{L^{2}(\mu)} \leq a$. However, we have only proved such a bound when $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq a$, which does not suffice. Indeed, using the latter bound, the first step of the iteration method would yield
$$
\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq C \log (2 C) \operatorname{vc}(\mathcal{F}, c \varepsilon)+\log N\left(\mathcal{F},\|\cdot\|_{\infty}, 2 \varepsilon\right),
$$
but then no control of the remainder term is possible as the $L^{\infty}$-covering numbers are generally infinite (as is the case, for example, for classes of sets). On the other hand, we did not use the uniform bound $\sup _{f \in \mathcal{F}}\|f\|_{\infty} \leq a$ in the proof of Theorem 7.30 in a very sharp manner, so that one might hope that an improvement of the proof would show that the conclusion of Theorem 7.30 remains valid under the assumption $\sup _{f \in \mathcal{F}}\|f\|_{L^{2}(\mu)} \leq a$. Unfortunately, this also cannot be the case, as the following simple example demonstrates.

Example 7.44. Let $\mathbb{X}=[0,1]$ and let $\mu$ be the uniform distribution on $\mathbb{X}$. Let
$$
\mathcal{F}_{\delta}=\left\{\mathbf{1}_{[a, b]}:\left\|\mathbf{1}_{[a, b]}\right\|_{L^{2}(\mu)} \leq \delta\right\} .
$$
It is a trivial exercise to show that $\operatorname{vc}\left(\mathcal{F}_{\delta}, \varepsilon\right)=2$ for all $0<\varepsilon \leq 1$.
On the other hand, let $C_{k}=\left[(k-1) \varepsilon^{2}, k \varepsilon^{2}\right]$. As $\left\|\mathbf{1}_{C_{k}}\right\|_{L^{2}(\mu)}=\varepsilon$ and $\left\|\mathbf{1}_{C_{k}}-\mathbf{1}_{C_{l}}\right\|_{L^{2}(\mu)}=2^{1 / 2} \varepsilon$ for all $1 \leq k, l \leq\left\lfloor\varepsilon^{-2}\right\rfloor, k \neq l$, we can estimate
$$
N\left(\mathcal{F}_{\varepsilon},\|\cdot\|_{L^{2}(\mu)}, 2^{-1 / 2} \varepsilon\right) \geq\left\lfloor\varepsilon^{-2}\right\rfloor
$$
by the duality of covering and packing. Thus it is not possible to replace the assumption $\sup _{f}\|f\|_{\infty} \leq 1$ by $\sup _{f}\|f\|_{L^{2}(\mu)} \leq 1$ in Theorem 7.30, as that would imply that $N\left(\mathcal{F}_{\varepsilon},\|\cdot\|_{L^{2}(\mu)}, 2^{-1 / 2} \varepsilon\right)$ can be bounded uniformly in $\varepsilon$.

Despite this discouraging example, things are not quite as bad as they seem. While it is not possible to replace $\sup _{f}\|f\|_{\infty} \leq 1$ by $\sup _{f}\|f\|_{L^{2}(\mu)} \leq 1$ in Theorem 7.30, we will show that a significant improvement is still possible: it suffices to assume $\sup _{f}\|f\|_{L^{p}(\mu)} \leq 1$ for any $p>2$ ! In fact, we will prove a more general result that is essential for implementing the iteration method.

Theorem 7.45 (Rudelson-Vershynin). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$ and let $p \geq 2$. Suppose that $\sup _{f \in \mathcal{F}}\|f\|_{L^{2 p}(\mu)} \leq$ a for some probability $\mu$. Then
$$
\log N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right) \leq C p^{2} \mathrm{vc}(\mathcal{F}, c \varepsilon) \log \left(\frac{a}{c \varepsilon}\right) \quad \text { for all } 0<\varepsilon<a \text {, }
$$
where $C, c$ are universal constants.
Remark 7.46. There is nothing special about the bound $\sup _{f}\|f\|_{L^{2 p}(\mu)} \leq a$ : the same proof will go through if $\sup _{f}\|f\|_{L^{\beta p}(\mu)} \leq a$ for any $\beta>1$, provided that we replace the constants $C, c$ by $C_{\beta}=C \beta /(\beta-1)$ and $c_{\beta}=c(\beta-1) \wedge c$, cf. Problem 7.15. As we will only need to apply this result for a fixed value of $\beta$, however, we have fixed $\beta=2$ above for notational convenience.

Theorem 7.45 is all we need to apply the iteration method. The idea is exactly the same as in the simple iteration method discussed above: the only new feature is that we must use a different $L^{p}$-norm in every stage of the iteration in order to eliminate the logarithmic factor. Before we turn to the proof of Theorem 7.45, let us explore the consequences of this idea.

Corollary 7.47 (Iteration). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. Then
$$
\log \sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq 4 C \log (\alpha / c) \sum_{k=0}^{\infty} 4^{k} \mathrm{vc}\left(\mathcal{F}, c \alpha^{k} \varepsilon\right)
$$
for any $\alpha>1$, where $C, c$ are universal constants.
Proof. Fix a probability measure $\mu$, and let $p \geq 1$ and $\varepsilon>0$. Define $B_{p}(f, \varepsilon)=$ $\left\{g:\|g-f\|_{L^{p}(\mu)} \leq \varepsilon\right\}$. By covering $\mathcal{F}$ by $L^{2 p}$-balls of radius $\alpha \varepsilon$, and then covering each of these balls by $L^{p}$-balls of radius $\varepsilon$, we can estimate
$$
N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right) \leq \sup _{f \in \mathcal{F}} N\left(\mathcal{F} \cap B_{2 p}(f, \alpha \varepsilon),\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right) N\left(\mathcal{F},\|\cdot\|_{L^{2 p}(\mu)}, \alpha \varepsilon\right) .
$$
Applying Theorem 7.45 to $\{\mathcal{F}-f\} \cap B_{2 p}(0, \alpha \varepsilon)$ yields
$$
\log N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right) \leq C \log (\alpha / c) p^{2} \operatorname{vc}(\mathcal{F}, c \varepsilon)+\log N\left(\mathcal{F},\|\cdot\|_{L^{2 p}(\mu)}, \alpha \varepsilon\right) .
$$
Iterating this bound starting at $p=2$ readily yields the result, provided that the remainder term $\log N\left(\mathcal{F},\|\cdot\|_{L^{2 n+1}(\mu)}, \alpha^{n} \varepsilon\right)$ vanishes as $n \rightarrow \infty$.

To see this, note that if $\sup _{f, g \in \mathcal{F}}\|f-g\|_{\infty}=\infty$, then $\operatorname{vc}(\mathcal{F}, \varepsilon) \geq 1$ for all $\varepsilon>0$ and thus the iteration bound holds trivially. On ther other hand, if $\sup _{f, g \in \mathcal{F}}\|f-g\|_{\infty}<\infty$, then $N\left(\mathcal{F},\|\cdot\|_{L^{2^{n+1}}(\mu)}, \alpha^{n} \varepsilon\right) \leq N\left(\mathcal{F},\|\cdot\|_{\infty}, \alpha^{n} \varepsilon\right)=1$ for all $n$ sufficiently large and thus the remainder term converges to zero. \(\square\)

Using Corollary 7.47, we can readily understand when the lower bound in Lemma 7.40 is sharp: this is always the case for classes whose combinatorial dimension is at least polynomial. This yields a sharp bound, up to universal constants, for most infinite-dimensional classes of practical interest.

Corollary 7.48 (Infinite-dimensional classes). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. Suppose there is a function $\xi: \mathbb{R}_{+} \rightarrow \mathbb{R}_{+}$and $\alpha>1$ such that
$$
\mathrm{vc}(\mathcal{F}, \varepsilon) \leq \xi(\varepsilon), \quad \xi(\alpha \varepsilon) \leq \xi(\varepsilon) / 8 \quad \text { for all } \varepsilon>0 .
$$
Then
$$
\log \sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \leq 8 C \log (\alpha / c) \xi(c \varepsilon) \quad \text { for all } \varepsilon>0 .
$$
In particular, if $\operatorname{vc}(\mathcal{F}, \varepsilon)$ is comparable to $\xi(\varepsilon)$ in the sense that
$$
\xi(\varepsilon / K) \lesssim \operatorname{vc}(\mathcal{F}, \varepsilon) \lesssim \xi(\varepsilon) \quad \text { for all } \varepsilon>0
$$
holds for some constant $K$, then
$$
\mathrm{vc}(\mathcal{F}, 4 \varepsilon) \lesssim \log \sup _{\mu} N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right) \lesssim \mathrm{vc}(\mathcal{F}, K c \varepsilon) \quad \text { for all } \varepsilon>0 \text {. }
$$
Proof. The upper bound follows immediately from Corollary 7.47 and the property $\xi\left(\alpha^{k} \varepsilon\right) \leq 8^{-k} \xi(\varepsilon)$. The lower bound follows from Lemma 7.40. \(\square\)

In applications to empirical processes, we are typically interested not in $N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)$ in its own right, but rather in the chaining bound that arises from symmetrization. Applying Theorem 7.30 yields the upper bound
$$
\int_{0}^{\infty} \sup _{\mu} \sqrt{\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)} d \varepsilon \lesssim \int_{0}^{\infty} \sqrt{\operatorname{vc}(\mathcal{F}, \varepsilon) \log (1 / \varepsilon)} d \varepsilon,
$$
and we have seen that the logarithmic factor can be removed for most infinite-dimensional classes. Surprisingly, however, the latter assumption is not needed: the logarithmic factor can always be removed in the entropy integral without any further assumptions! While this is a remarkable result, it should not come as a great surprise: we have essentially already used the iteration method in the proof of Theorem 6.16 in the same manner.

Corollary 7.49 (Entropy integral and combinatorial dimension). Let $\mathcal{F}$ be a class of functions on $\mathbb{X}$. Then we have
$$
\int_{0}^{\infty} \sup _{\mu} \sqrt{\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)} d \varepsilon \asymp \int_{0}^{\infty} \sqrt{\operatorname{vc}(\mathcal{F}, \varepsilon)} d \varepsilon .
$$
Proof. The lower bound follow immediately from Lemma 7.40. For the upper bound, note that we have by Corollary 7.47 with $\alpha=4$
$$
\sup _{\mu} \sqrt{\log N\left(\mathcal{F},\|\cdot\|_{L^{2}(\mu)}, \varepsilon\right)} \lesssim \sum_{k=0}^{\infty} 2^{k} \sqrt{\operatorname{vc}\left(\mathcal{F}, c 4^{k} \varepsilon\right)} .
$$
Integrating both sides and a simple change of variables yields the proof. \(\square\)

The remainder of this section is devoted to the proof of Theorem 7.45. Somewhat surprisingly, the difficulty of the proof does not lie in the combinatorial aspect of the problem, which is where most of our efforts were spent in the previous sections: the combinatorial part of the proof follows essentially along the same lines as in the proof of Theorem 7.30. As will become clear in due course, the real difficulty of Theorem 7.45 is that the probabilistic extraction principle provided by Lemma 7.17 is no longer adequate when we only assume that the class is bounded in $L^{p}$ rather than in $L^{\infty}$.

Let us begin, however, with the combinatorial part of the proof. Following the proof of Theorem 7.30, we first obtain an analogue of Theorem 7.32.

Theorem 7.50. Let $\mathcal{F}$ be a class of functions and let $\mu$ be a probability on $\mathbb{X}$. Then for any $\mathcal{G} \subseteq \mathcal{F}$ that is a c $\varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}\right)$ for $p \geq 2$, we have
$$
|\mathcal{G}|^{1 / p} \leq \mid\{(I, h):(I, h) \text { is an } \varepsilon \text {-cube }\} \mid .
$$
Here $c$ is a universal constant.
The proof is almost identical to that of Theorem 7.32, and we only sketch the necessary changes. We first extend Lemma 7.37. It is not at all surprising that this is possible: we left a lot of room in the proof of Lemma 7.37.

Lemma 7.51. There is a universal constant $C$ so that if $\mathbf{E}\left[|X-\operatorname{med}(X)|^{p}\right] \geq$ $C^{p} \varepsilon^{p}$ for some $p \geq 2$, then $\mathbf{P}[X \leq b]^{1 / p}+\mathbf{P}[X \geq b+\varepsilon]^{1 / p}>1$ for some $b \in \mathbb{R}$.

Proof. Suppose that the conclusion fails. Then it follows that
$$
\mathbf{P}[|X-\operatorname{med}(X)|>k \varepsilon] \leq 2^{1-p^{k}} \quad \text { for all } k \in \mathbb{N}
$$
as in the proof of Lemma 7.37. Therefore
$$
\mathbf{E}\left[|X-\operatorname{med}(X)|^{p}\right]=\sum_{k=0}^{\infty} \int_{k \varepsilon}^{(k+1) \varepsilon} p t^{p-1} \mathbf{P}[|X-\operatorname{med}(X)|>t] d t<C^{p} \varepsilon^{p},
$$
where we used $\left\{2 p \sum_{k=0}^{\infty}(k+1)^{p-1} 2^{-p^{k}}\right\}^{1 / p} \leq 2 e\left\{1+\sum_{k=1}^{\infty}(k+1) 2^{-2^{k-1}}\right\}=: C$ as $p \geq 2$. Thus we proved the contrapositive of the result. \(\square\)

Proof (Theorem 7.50). We must only prove an analogue of Proposition 7.36: the remainder of the proof is identical to that of Theorem 7.32.

To this end, let $\mathcal{A}$ be a $c \varepsilon$-packing of $\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}\right)$ with $|\mathcal{A}| \geq 2$, and draw random elements $a, a^{\prime} \in \mathcal{A}$ uniformly and independently. Then
$$
\frac{c^{p} \varepsilon^{p}}{2} \leq \mathbf{E}\left\|a-a^{\prime}\right\|_{L^{p}(\mu)}^{p}=\int \mathbf{E}\left|a(x)-a^{\prime}(x)\right|^{p} \mu(d x) .
$$
Thus there exists $x \in \mathbb{X}$ such that
$$
\frac{c^{p} \varepsilon^{p}}{2} \leq \mathbf{E}\left|a(x)-a^{\prime}(x)\right|^{p} \leq 2^{p} \mathbf{E}|a(x)-\operatorname{med}(a(x))|^{p},
$$
where we used the triangle inequality $\left|a-a^{\prime}\right| \leq|a-\operatorname{med}(a)|+\left|a^{\prime}-\operatorname{med}\left(a^{\prime}\right)\right|$ and convexity $(x+y)^{p} \leq 2^{p-1}\left(x^{p}+y^{p}\right)$. We can now apply Lemma 7.51, and the remainder of the proof is identical to that of Proposition 7.36. \(\square\)

Next, we prove an analogue of Corollary 7.33 in the present setting. The main difficulty here is that we no longer have boundedness of the class in $L^{\infty}$ but only in $L^{2 p}$. At this stage, however, this is only a minimal inconvenience: even boundedness in $L^{1}$ suffices, and the proof is an exercise in counting.

Corollary 7.52. Let $\mathcal{F}$ be a class of functions on a finite set $\mathbb{X}$, and let $\mu$ be the uniform distribution on $\mathbb{X}$. Suppose that $\|f\|_{L^{1}(\mu)} \leq a$ for all $f \in \mathcal{F}$. Then for any $p \geq 2$ and $c \varepsilon$-packing $\mathcal{G}$ of $\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}\right)$ with $\varepsilon<a$, we have
$$
|\mathcal{G}|^{1 / p} \leq\left(\frac{4 e^{2} a|\mathbb{X}|}{\varepsilon \operatorname{vc}(\mathcal{F}, \varepsilon)}\right)^{2 \operatorname{vc}(\mathcal{F}, \varepsilon)} .
$$
Proof. First, we claim that if $(I, h)$ is an $\varepsilon$-cube, then $\sum_{x \in I}|h(x)| \leq a|\mathbb{X}|$. Indeed, as $(I, h)$ is $\varepsilon$-shattered, we can find $f \in \mathcal{F}$ such that $f(x) \leq h(x)$ if $h(x)<0$ and $f(x) \geq h(x)+\varepsilon$ if $h(x) \geq 0$. This implies, in particular, that $|h(x)| \leq|f(x)|$ for $x \in I$, and thus the claim follows from $\|f\|_{L^{1}(\mu)} \leq a$.

Now note that given a fixed set $I \subseteq \mathbb{X}$ with $|I|=k$, we have
$$
\begin{aligned}
& \left|\left\{h \in(\varepsilon \mathbb{Z})^{I}: \sum_{x \in I}|h(x)| \leq a|\mathbb{X}|\right\}\right| \\
& \leq 2^{k}\left|\left\{m_{1}, \ldots, m_{k} \in \mathbb{Z}_{+}: \sum_{i=1}^{k} m_{i} \leq a|\mathbb{X}| / \varepsilon\right\}\right| \\
& =2^{k}\left|\left\{m_{1}, \ldots, m_{k} \in \mathbb{N}: \sum_{i=1}^{k} m_{i} \leq a|\mathbb{X}| / \varepsilon+k\right\}\right| .
\end{aligned}
$$
As $r_{u}=\sum_{i=1}^{u} m_{i}$ defines a one-to-one correspondence between sequences of integers $m_{1}, \ldots, m_{k} \geq 1$ such that $\sum_{i=1}^{k} m_{i} \leq N$ and increasing sequences of integers $1 \leq r_{1}<\cdots<r_{k} \leq N$ (of which there are $\binom{N}{k}$ ), we obtain
$$
\mid\{h:(I, h) \text { is an } \varepsilon \text {-cube }\} \left\lvert\, \leq 2^{k}\binom{\lfloor a|\mathbb{X}| / \varepsilon\rfloor+k}{k} \leq\left(\frac{4 e a}{\varepsilon}\right)^{k}\binom{|\mathbb{X}|}{k}\right.,
$$
where we used $\left(\frac{N}{k}\right)^{k} \leq\binom{ N}{k} \leq\left(\frac{e N}{k}\right)^{k}$ in the second inequality. Therefore
$$
\mid\{(I, h) \text { is an } \varepsilon \text {-cube }\} \left\lvert\, \leq \sum_{k=0}^{\mathrm{vc}(\mathcal{F}, \varepsilon)}\binom{|\mathbb{X}|}{k}^{2}\left(\frac{4 e a}{\varepsilon}\right)^{k} \leq\left[\sum_{k=0}^{\mathrm{vc}(\mathcal{F}, \varepsilon)}\binom{|\mathbb{X}|}{k}\left(\frac{4 e a}{\varepsilon}\right)^{k}\right]^{2} .\right.
$$
The right-hand side can be estimated as in the proof of Lemma 7.12, and the proof is completed by applying Theorem 7.50. \(\square\)

The combinatorial part of the proof is now complete, and all that remains is to apply a probabilistic extraction principle. It is not obvious how to do this, however, as Lemma 7.17 uses uniform boundedness $\sup _{f}\|f\|_{\infty} \leq 1$ in a fundamental manner. To see why, note that in order for the extraction principle
to yield a nontrivial bound in conjunction with Corollary 7.52, the number of samples $r$ in the extraction principle can be at most (poly)logarithmic in the size of the packing. In Lemma 7.17, the uniform boundedness assumption ensures that the random norm $\left\|f_{i}-f_{j}\right\|_{L^{2}\left(\mu_{r}\right)}^{2}$ is a subgaussian random variable, so that a logarithmic number of samples suffices by a simple union bound. If we only have control of the form $\sup _{f}\|f\|_{q} \leq 1$ for some $q<\infty$, however, the best we can hope for is a polynomial tail probability for $\left\|f_{i}-f_{j}\right\|_{L^{p}\left(\mu_{r}\right)}^{p}$, and thus a simple union bound gives a polynomial rather than logarithmic number of samples. This does not suffice to conclude the proof.

We must therefore develop a more sophisticated extraction principle. The key idea that makes this possible is that, instead of working directly with the $L^{p}$ norms $\left\|f_{i}-f_{j}\right\|_{L^{p}(\mu)}$, we should focus attention on the tail probabilities $\mu\left(\left|f_{i}-f_{j}\right| \geq t\right)$. The following simple lemma shows how this can be done.

Lemma 7.53. Let $g$ be a measurable function on the measure space $(\mathbb{X}, \mu)$. If $\|g\|_{L^{p}(\mu)}>\varepsilon$, then for any $\alpha>1$ there exists $t \geq 0$ so that
$$
t^{\alpha p} \mu(|g|>t)>\left(\frac{\alpha-1}{\alpha}\right)^{\alpha} \varepsilon^{\alpha p} .
$$
Conversely, if $\|g\|_{L^{p}(\mu)} \leq \varepsilon$, then $t^{p} \mu(|g|>t) \leq \varepsilon^{p}$ for all $t \geq 0$.
Proof. Suppose that $\mu(|h|>t) \leq t^{-\alpha p}$ for all $t \geq 0$. Then we can estimate
$$
\|h\|_{L^{p}(\mu)}^{p} \leq 1+\int_{1}^{\infty} p t^{p-1} \mu(|h|>t) d t \leq \frac{\alpha}{\alpha-1} .
$$
Inserting $h=\left(\frac{\alpha}{\alpha-1}\right)^{1 / p} g / \varepsilon$ readily yields the contrapositive of the first assertion. The second assertion is immediate from Chebyshev's inequality. \(\square\)

The key advantage of working with tail probabilities rather than $L^{p}$ norms is that the empirical measure $\mu_{r}\left(\left|f_{i}-f_{j}\right| \geq t\right)$ is subgaussian, and we can therefore use a simple union bound to control the empirical tail probabilities using a number of samples that is only logarithmic in the size of the packing. On the other hand, Lemma 7.53 shows that separation in $L^{p}$ yields a tail bound of order $t^{-p^{\prime}}$ only if we are willing to lose slightly in the exponent $p^{\prime}>p$. This explains why it is essential for dimension-free control of $L^{p}$ -covering numbers that the class is $L^{p^{\prime}}$-bounded for $p^{\prime}>p$. Once this idea has been understood, it is not difficult to work out the details.

Proposition 7.54 (Weak extraction). Let $p \geq 1, a>\varepsilon>0, m \geq 2$, and let $\mu$ be a probability measure on $\mathbb{X}$. If $f_{1}, \ldots, f_{m}$ are functions on $\mathbb{X}$ such that
$$
\left\|f_{i}\right\|_{L^{2 p}(\mu)} \leq a, \quad\left\|f_{i}-f_{j}\right\|_{L^{p}(\mu)}>\varepsilon \quad \text { for all } 1 \leq i<j \leq m,
$$
then there exist $r \leq C(2 a / \varepsilon)^{12 p} \log m$ points $x_{1}, \ldots, x_{r} \in \mathbb{X}$ and a subset $J \subseteq\{1, \ldots, m\}$ of cardinality $|J| \geq m / 2$ such that
$$
\left\|f_{i}\right\|_{L^{2 p}\left(\mu^{x}\right)} \leq 2 a, \quad\left\|f_{i}-f_{j}\right\|_{L^{3 p / 2}\left(\mu^{x}\right)}>\varepsilon / 9 \quad \text { for all } i, j \in J, i \neq j,
$$
where $\mu^{x}:=\frac{1}{r} \sum_{k=1}^{r} \delta_{x_{k}}$ and $C$ is a universal constant.

Proof. Let $X_{1}, \ldots, X_{r} \sim \mu$ be i.i.d., and denote by $\mu_{r}$ their empirical measure. We begin by controlling the $L^{2 p}\left(\mu_{r}\right)$-norm of the functions $f_{i}$. Note that
$$
\mathbf{P}\left[\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)}>2 a\right] \leq \frac{\left\|f_{i}\right\|_{L^{2 p}(\mu)}^{2 p}}{(2 a)^{2 p}} \leq \frac{1}{4}
$$
by Chebyshev's inequality. We therefore have
$$
\mathbf{E}\left|\left\{i:\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)} \leq 2 a\right\}\right|=\sum_{i=1}^{m} \mathbf{P}\left[\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)} \leq 2 a\right] \geq \frac{3 m}{4} .
$$
Using $\mathbf{E}[Z]<u+\|Z\|_{\infty} \mathbf{P}[Z \geq u]$, we can estimate
$$
\mathbf{P}\left[\left|\left\{i:\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)} \leq 2 a\right\}\right| \geq \frac{m}{2}\right]>\frac{1}{4} .
$$
Thus with probability more than one quarter, at least half of the functions $f_{i}$ remain bounded as $\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)} \leq 2 a$ under the empirical measure.

We now turn to controlling the separation between the functions $f_{i}$. Applying Lemma 7.53 with $\alpha=3 / 2$, we choose $t_{i j}>0$ for every $i<j$ so that
$$
3^{-3 / 2}\left(\frac{\varepsilon}{t_{i j}}\right)^{3 p / 2} \leq \mu\left(\left|f_{i}-f_{j}\right|>t_{i j}\right) \leq\left(\frac{2 a}{t_{i j}}\right)^{2 p} .
$$
Rearranging yields $\left(\varepsilon / t_{i j}\right)^{3 p / 2}>3^{-9 / 2}(\varepsilon / 2 a)^{6 p}$. We can therefore estimate using the Azuma-Hoeffding inequality
$$
\begin{aligned}
& \mathbf{P}\left[t_{i j}^{3 p / 2} \mu_{r}\left(\left|f_{i}-f_{j}\right|>t_{i j}\right) \leq 3^{-2} \varepsilon^{3 p / 2}\right] \\
& \leq \mathbf{P}\left[t_{i j}^{3 p / 2} \mu_{r}\left(\left|f_{i}-f_{j}\right|>t_{i j}\right) \leq t_{i j}^{3 p / 2} \mu\left(\left|f_{i}-f_{j}\right|>t_{i j}\right)-3^{-3} \varepsilon^{3 p / 2}\right] \\
& \leq e^{-r 3^{-15}}(\varepsilon / 2 a)^{12 p}
\end{aligned}
$$
A union bound now gives
$$
\mathbf{P}\left[t_{i j}^{3 p / 2} \mu_{r}\left(\left|f_{i}-f_{j}\right|>t_{i j}\right)>3^{-2} \varepsilon^{3 p / 2} \forall i<j\right] \geq 1-m^{2} e^{-r 3^{-15}}(\varepsilon / 2 a)^{12 p}>\frac{3}{4}
$$
for $r \gtrsim(2 a / \varepsilon)^{12 p} \log m$. In particular, Lemma 7.53 implies that
$$
\mathbf{P}\left[\left\|f_{i}-f_{j}\right\|_{L^{3 p / 2}\left(\mu_{r}\right)}>\varepsilon / 9 \text { for all } i<j\right]>\frac{3}{4}
$$
for $r \gtrsim(2 a / \varepsilon)^{12 p} \log m$. Thus with probability more that three quarters, all functions $f_{i}$ are separated by $\varepsilon / 9$ in $L^{3 p / 2}\left(\mu_{r}\right)$ under the empirical measure.

Now note that the sum of the probabilities of the events on which bound-edness and separation hold under the empirical measure exceeds one if we choose $r=\left\lfloor C(2 a / \varepsilon)^{12 p} \log m\right\rfloor$ for a sufficiently large universal constant $C$. Thus these events cannot be disjoint, and we can select a sample $x_{1}, \ldots, x_{r}$ in their intersection. The conclusion of the proof follows readily. \(\square\)

We now have all the ingredients to complete the proof of Theorem 7.45.
Proof (Theorem 7.45). Let $f_{1}, \ldots, f_{m} \in \mathcal{F}$ be a $\varepsilon$-packing of ( $\mathcal{F},\|\cdot\|_{L^{p}(\mu)}$ ) of cardinality $m \geq N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right)$. By Proposition 7.54 there exist $r \leq$ $C(2 a / \varepsilon)^{12 p} \log m$ points $x_{1}, \ldots, x_{r} \in \mathbb{X}$ and $f_{1}, \ldots, f_{l} \in \mathcal{F}$ with $l \geq m / 2$ such that $\left\|f_{i}\right\|_{L^{2 p}\left(\mu_{r}\right)} \leq 2 a$ and $\left\|f_{i}-f_{j}\right\|_{L^{3 p / 2}\left(\mu_{r}\right)} \geq \varepsilon / 9$ for all $1 \leq i \leq j \leq l$, where $\mu_{r}$ is the uniform distribution on $x_{1}, \ldots, x_{r}$. By Corollary 7.52, we have
$$
m \leq\left(\frac{K a}{\varepsilon}\right)^{39 p^{2} \mathrm{vc}(\mathcal{F}, \varepsilon / 9 c)}\left(\frac{\log m}{6 p \mathrm{vc}(\mathcal{F}, \varepsilon / 9 c)}\right)^{3 p \mathrm{vc}(\mathcal{F}, \varepsilon / 9 c)}
$$
for a universal constant $K$. Using $\alpha \log m \leq m^{\alpha}$ and rearranging, this yields
$$
N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right) \leq m \leq\left(\frac{K a}{\varepsilon}\right)^{78 p^{2} \mathrm{vc}(\mathcal{F}, \varepsilon / 9 c)} .
$$
This completes the proof. \(\square\)

\section*{Problems}
7.15 (Improved uniform covering bounds). In order to keep the notation minimal, we made some arbitrary choices in the statement and proof of Theorem 7.45. By carefully keeping track of the constants in the proof, extend Theorem 7.45 to bound $N\left(\mathcal{F},\|\cdot\|_{L^{p}(\mu)}, \varepsilon\right)$ under the assumption $\sup _{f}\|f\|_{L^{\beta p}(\mu)} \leq a$ for any $p \geq 1$ and $\beta>1$ as indicated in Remark 7.46.
7.16 ( $L^{\infty}$-covering numbers and combinatorial dimension). Throughout this chapter, we have obtained dimension-free estimates for $L^{p}$-covering numbers with $p<\infty$. One cannot expect to obtain dimension-free $L^{\infty}$ -covering numbers, however. For example, when $\mathcal{F}$ is a class of indicator functions on a finite set $\mathbb{X}$, then $N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right)=|\mathcal{F}|$ for all $0<\varepsilon<1$ and thus any nontrivial $L^{\infty}$-covering number bound must depend on $|\mathbb{X}|$. While this dependence is in general exponential, the Sauer-Shelah Lemma 7.12 states that the $L^{\infty}$-covering numbers grow only polynomially in $|\mathbb{X}|$ for VC-classes of sets. It is natural to ask whether this is also true for general function classes.
\begin{itemize}
\item[a.] Let $\mathbb{X}$ be a finite set and let $\mu$ be the uniform distribution on $\mathbb{X}$. Show that $e^{-1}\|f\|_{\infty} \leq\|f\|_{L^{\text {log }|\mathbb{X}|}(\mu)} \leq\|f\|_{\infty}$ for every function $f$ on $\mathbb{X}$.
\item[b.] Deduce from Corollary 7.52 that if $\mathcal{F}$ is a class of functions on a finite set $\mathbb{X}$ such that $\|f\|_{\infty} \leq 1$ for all $f \in \mathcal{F}$, then for universal constants $c, C$
$$
\log N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) \leq 2 \mathrm{vc}(\mathcal{F}, c \varepsilon) \log |\mathbb{X}| \log \left(\frac{C|\mathbb{X}|}{\varepsilon \mathrm{vc}(\mathcal{F}, c \varepsilon)}\right) .
$$
\end{itemize}

For classes of sets $\mathcal{C}$ the Sauer-Shelah lemma implies $\log N\left(\mathcal{C},\|\cdot\|_{\infty}, \varepsilon\right) \lesssim$ $\log |\mathbb{X}|$, while we have obtained above a bound of order $\log ^{2}|\mathbb{X}|$ for arbitrary function classes $\mathcal{F}$. It is not known whether a polynomial bound is possible in the general setting. However, we can achieve nearly polynomial scaling by improving the above bound to $\log ^{1+\delta}|\mathbb{X}|$ for any $\delta>0$.
\begin{itemize}
\item[c.] The small deviation result of Lemma 7.51 is not the most efficient. Show that the conclusion can be improved to $\mathbf{P}[X \leq b]^{1 / p^{\delta}}+\mathbf{P}[X \geq b+\varepsilon]^{1 / p^{\delta}}>1$ for any $\delta>0$, with the constant $C$ depending on $\delta$ but not on $p$.
\item[d.] Prove a general bound of order $\log N\left(\mathcal{F},\|\cdot\|_{\infty}, \varepsilon\right) \lesssim \log ^{1+\delta}|\mathbb{X}|$.
\item[e.] Similarly, the scaling $\propto p^{2}$ of the bound of Theorem 7.45 is not the best possible. Show that the scaling can be improved to $\propto p^{1+\delta}$ for any $\delta>0$.
\end{itemize}
7.17 (Iteration and Sudakov's inequality). We have systematically developed upper and lower bounds for the suprema of random processes in terms of covering numbers. An implicit motivation for these results is that it is often easier to bound the covering numbers of a set $T$ than to bound directly a random process defined on $T$. However, these results prove to be useful also in the converse direction: there are situations where a direct estimate on the supremum of a random process can be used to obtain nontrivial bounds for covering numbers that are otherwise hard to compute.

The simplest result that can be used for this purpose is Sudakov's inequality. Let $T \subseteq B(0,1)$ be a subset of the Euclidean unit ball in $\mathbb{R}^{n}$, and
$$
X_{t}:=\sum_{i=1}^{n} g_{i} t_{i}, \quad \omega(\varepsilon):=\sup _{s \in T} \mathbf{E}\left[\sup _{t \in T \cap B(s, \varepsilon)} X_{t}\right]
$$
where $g_{1}, \ldots, g_{n}$ are i.i.d. $N(0,1)$. Note that $\left\{X_{t}\right\}_{t \in T}$ is a Gaussian process whose natural distance $d$ is the Euclidean distance. We can therefore estimate
$$
\log N(T, d, \varepsilon) \lesssim \frac{\omega(1)^{2}}{\varepsilon^{2}} .
$$

How good is this bound? Unfortunately, it leaves something to be desired.
\begin{itemize}
\item[a.] Let $T=B(0,1)$ be the Euclidean unit ball. Show that Sudakov's inequality yields at best $\log N(T, d, \varepsilon) \lesssim n / \varepsilon^{2}$. On the other hand, show that in fact $\log N(T, d, \varepsilon) \asymp n \log (1 / \varepsilon)$, which is far better than is predicted by Sudakov.
\end{itemize}

It is not too surprising that Sudakov's inequality fails to capture the correct behavior of the covering numbers even in the simplest possible example: $\omega(1)<\infty$ can hold even for infinite-dimensional classes, and thus we cannot predict correctly the behavior of the covering numbers on the basis of this quantity only. On the other hand, the local modulus of continuity $\omega(\varepsilon)$ contains much more information. It can be exploited using an iteration argument.
\begin{itemize}
\item[b.] Show that for any $\varepsilon>0$
$$
\log N(T, d, \varepsilon) \lesssim \sum_{k=0}^{\infty} \mathbf{1}_{2^{k} \varepsilon<1} \frac{\omega\left(2^{k+1} \varepsilon\right)^{2}}{\left(2^{k} \varepsilon\right)^{2}} \lesssim \int_{\varepsilon}^{2} \frac{\omega(2 x)^{2}}{x^{3}} d x .
$$
\item[c.] Show that if $T=B(0,1)$ is the Euclidean unit ball, then $\omega(x) \leq x \sqrt{n}$ and thus iteration yields a covering number estimate of the correct order.
\end{itemize}

\section*{Notes}
§7.1. The symmetrization method, which has its origin in probability in Banach spaces, has been a fundamental part of empirical process theory following the influential work of Giné and Zinn [70]. A slightly different form of symmetrization was already used by Vapnik and Chervonenkis [142]. Lemma 7.6 is due to Panchenko [105]. The characterization of Bernoulli processes mentioned in Problem 7.1 was proved by Bednorz and Latała [16] (see also [138] for an exposition). The simple contraction method used in Problem 7.1 is classical [85], while the "inverse" Gaussian symmetrization method is based on [108]. Problem 7.2 is based on [70] (the result developed here dates back to [143]). See [131] for more precise characterizations of the Glivenko-Cantelli property. Much more on self-normalized processes (Problem 7.3) can be found in [106]. The contraction principle of Problem 7.4 can be found in [85].
§7.2. The notion of VC-dimension and its application to the Glivenko-Cantelli problem were developed by Vapnik and Chervonenkis [142]. The Sauer-Shelah lemma was proved by Sauer in answer to a question posed by Erdős [117]; an infinite version of it appeared in work on mathematical logic by Shelah. Theorem 7.16 is due to Dudley [54]. Uniform Glivenko-Cantelli classes were studied systematically by Dudley, Giné and Zinn [57] and Alon et al. [5]. Pajor's formulation of the Sauer-Shelah lemma is from [104]. The somewhat pedantic proof we have given here (based on [96]) is intended to prepare the reader for the next section. Classical proofs are developed in Problems 7.7 and 7.8. The formulation of the Glivenko-Cantelli theorem in Problem 7.10 is due to Steele [119]; the example of convex sets follows the treatment in [109]. Problem 7.11 gives a very brief introduction to the topic of uniform central limit theorems that has historically motivated many developments in empirical process theory; textbook treatments can be found in [55, 141].
§7.3. The notion of combinatorial dimension has its origin in Banach space theory. It was used implicitly by Elton [59] following the development of an infinite counterpart of this idea by Rosenthal [110] to characterize Banach spaces that embed $\ell_{1}$ (see [76] for the probabilistic significance of the latter notion). A first result along the lines of Theorem 7.30, but with much worse scaling, is due to Pajor [104]. Theorem 7.30, due to Mendelson and Vershynin
[96], is essentially the best possible. The much simpler notion of VC-subgraph classes (Problem 7.12) appeared independently, cf. [109]. Problem 7.13 is taken from [97], while the approach of Problem 7.14 follows [96].
§7.4. The lower bound in Lemma 7.40 is from [136]. The iteration method is often used in Banach space theory; see, for example, [8] for an interesting application. Example 7.44 is inspired by the example given in [9, Lemma 4.9]. Theorem 7.45 and its use as an iteration principle are due to Rudelson and Vershynin [113], and we follow a simplified version of their proof. $L^{\infty}$-covering bounds in terms of combinatorial dimension (Problem 7.16) were first obtained in [5] with a worse scaling. Problem 7.17 is inspired by [28].

\section*{Part III}

Further Topics

\section*{Sharp transitions and hypercontractivity}

A remarkable feature of high-dimensional random structures is that their behavior tends to undergo abrupt changes as one varies the parameters that define the model. Such phenomena are often referred to as phase transitions. Different tools have been developed to study sharp transitions in different areas, and a precise understanding of such transitions must often be obtained in a problem-specific manner. Nonetheless, there are some basic mechanisms that provide a common understanding of why sharp transitions appear in various interesting situations. The aim of this chapter is to develop some basic theory along these lines. Along the way, we will encounter some important ideas of broader significance, such as the notion of hypercontractivity.

To place our investigation of sharp transitions on a concrete footing, we will consider the following setting. Let $X_{1}, \ldots, X_{n}$ be independent Bernoulli variables of probability $p$ under the probability measure $\mathbf{P}_{p}$, that is,
$$
\mathbf{P}_{p}\left[X_{i}=1\right]=p, \quad \mathbf{P}_{p}\left[X_{i}=0\right]=1-p .
$$
Let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be a function that describes the outcome of an event of interest. For example, $X_{1}, \ldots, X_{n}$ could be the votes of individual voters, and $f\left(X_{1}, \ldots, X_{n}\right)$ is the outcome of an election; or $X_{1}, \ldots, X_{n}$ could denote the presence of edges in a random graph, and $f\left(X_{1}, \ldots, X_{n}\right)$ indicates whether the graph is connected. We will be interested in the behavior of the function
$$
p \mapsto \mathbf{E}_{p}\left[f\left(X_{1}, \ldots, X_{n}\right)\right] .
$$
That is, we would like to know how the probability of the event of interest depends on the probability of the individual constituent events.

It is often the case that $\mathbf{E}_{p}[f]$ changes abruptly from nearly 0 to nearly 1 at some critical probability $p_{c}$. In Chapter 1, we stated an informal principle:

> If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) events with probability $p$, then the probability of an event $f\left(X_{1}, \ldots, X_{n}\right)$ undergoes a "sharp transition" in $p$ if $f\left(x_{1}, \ldots, x_{n}\right)$ is monotone and depends in a "sufficiently symmetric" manner on the coordinates $x_{i}$.

This principle will be made precise in the sequel. In particular, we will see that the presence of a sharp transition is intimately connected to the concentration phenomenon: a sharp transition occurs whenever $f$ has strictly smaller fluctuations than is suggested by the Poincaré inequality. This motivates us to investigate systematically when the Poincaré inequality can be improved, a question of evident interest far beyond the setting of sharp transitions.

\subsection*{8.1 From sharp transitions to concentration}

Before we can study sharp transitions, we must explain what transition we are actually referring to. As explained above, we would like to understand for what Boolean functions $f:\{0,1\}^{n} \rightarrow\{0,1\}$ the probability $\mathbf{E}_{p}[f]$ changes abruptly from nearly 0 to nearly 1 as we change the probability $p$ of the underlying variables. However, for an arbitrary Boolean function the map $p \mapsto \mathbf{E}_{p}[f]$ can behave in an essentially arbitrary manner, and thus the phenomenon we aim to investigate is not clearly defined. To obtain a meaningful theory, we will restrict our attention to the interesting case of monotone functions.

Definition 8.1 (Monotonicity). The Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ is called monotone if $f(x) \leq f(y)$ whenever $x_{i} \leq y_{i}$ for all $i$.

Monotonicity arises naturally in many problems. For example:
Example 8.2 (Voting). Suppose $X_{1}, \ldots, X_{n}$ are the votes of $n$ individuals in a two-party system. Then we can define $f\left(X_{1}, \ldots, X_{n}\right)$ to be the outcome of the election. There are many potential election schemes, each corresponding to a different function $f$. For example, in a majority voting scheme, the party that gets the most votes wins the election. On the other hand, in the electoral college scheme, the voters are distributed into groups, and the majority is computed inside each group to determine one vote in the electoral college; the majority vote in the electoral college wins. Other schemes include unanimous vote, dictatorship (one one particular voter's vote matters), etc.

All reasonable voting schemes must have one thing in common: if more people vote for a particular party, then that party should become more likely to win the election. Thus any reasonable voting scheme $f$ is monotone.

Example 8.3 (Random graphs). The Erdős-Rényi random graph $G(n, p)$ is a probabilistic model of a graph $G=(V, E)$ with $n$ vertices $V=\{1, \ldots, n\}$, where every pair of vertices is connected independently with probability $p$. In this model, the variables $X_{1}, \ldots, X_{N}, N=\binom{n}{2}$ denote what edges are present in the graph; that is, $X_{i}=1$ if edge $i$ is present. There are numerous properties of graphs that are interesting to study in this context. For example, we can define $f$ such that $f\left(X_{1}, \ldots, X_{n}\right)=1$ if the graph $G$ is connected, or if the graph contains a clique of size $k$, or if the graph fails to be $k$-colorable. It is readily verified that all these graph properties, as well as many others, are
monotone. For example, if a graph is connected, then it will remain connected if we add edges to the graph; thus connectedness is a monotone graph property.

Example 8.4 (Percolation). Percolation is an important model in statistical mechanics. Attach to every site in a box $v \in\{-n, \ldots, n\}^{d}$ an independent Bernoulli variable $X_{v}$ that determines whether the site is "open" $\left(X_{v}=1\right)$ or "closed" $\left(X_{v}=0\right)$. The basic property of interest in this model is the event $f\left(X_{1}, \ldots, X_{N}\right), N=(2 n+1)^{d}$ that there is a path of open sites connecting the origin to the boundary of the box. You can think of this as a model of percolation of water through coffee grinds: a site is closed if it is occupied by a coffee grind, and is open otherwise. The probability $p$ determines the density of the coffee grinds. If we pour water at the origin, will it be able to percolate through the coffee? This question is modelled by the Boolean function $f$. It is clearly monotone: if we add more open sites, percolation becomes easier.

The key feature of the monotonicity property is that it ensures that the map $p \mapsto \mathbf{E}_{p}[f]$ is nondecreasing (it is an easy exercise to prove this, but we will shortly see that it follows automatically from Lemma 8.5 below). Therefore, for monotone functions, the graph of $p \mapsto \mathbf{E}_{p}[f]$ must look like this:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-261.jpg?height=410&width=724&top_left_y=1022&top_left_x=388)
Consequently, the quantity $\mathbf{E}_{p}[f]$ exhibits an unambiguous transition from values near zero for small $p$ to values near one for large $p$. The "center" of the transition occurs at the critical probability $p=p_{c}$ at which $\mathbf{E}_{p_{c}}[f]=\frac{1}{2}$. Moreover, if we fix some $\varepsilon>0$, then the "bulk" of the transition occurs in the critical window $p \in\left[p_{\varepsilon}, p_{1-\varepsilon}\right]$, where we defined $p_{\varepsilon}$ such that $\mathbf{E}_{p_{\varepsilon}}[f]=\varepsilon$. We will be interested in understanding when the system undergoes a sharp transition, that is, when the width of the critical window is small. It should be emphasized that monotonicity was essential to give a precise meaning to this question: when $f$ is not monotone, the function $p \mapsto \mathbf{E}_{p}[f]$ can increase or decrease in an arbitrary manner and the notion of a transition (sharp or otherwise) is simply not meaningful in general. For this reason, we will restrict attention to monotone functions when investigating sharp transitions.

Now that we have defined the basic quantities that we would like to investigate, we must begin to understand how one can control the width of the critical window. The starting point for the theory of sharp transitions is
the following simple observation: in order for a sharp transition to occur, the function $p \mapsto \mathbf{E}_{p}[f]$ should have a large slope inside the critical window. In particular, if the slope inside the critical window is at least $\Delta$, then the width of the critical window can be at most $\Delta^{-1}$. Computing the slope of $p \mapsto \mathbf{E}_{p}[f]$ is an easy exercise that will however have far-reaching consequences.

Recall from Chapter 2 the definitions of the quantities
$$
\begin{aligned}
D_{i} f\left(x_{1}, \ldots, x_{n}\right) & :=\sup _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right)-\inf _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right), \\
D_{i}^{-} f\left(x_{1}, \ldots, x_{n}\right) & :=f\left(x_{1}, \ldots, x_{n}\right)-\inf _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right), \\
D_{i}^{+} f\left(x_{1}, \ldots, x_{n}\right) & :=\sup _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right)-f\left(x_{1}, \ldots, x_{n}\right) .
\end{aligned}
$$
Lemma 8.5 (Margulis-Russo). For any monotone $f:\{0,1\}^{n} \rightarrow\{0,1\}$
$$
\frac{d}{d p} \mathbf{E}_{p}[f]=\mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i} f\right)^{2}\right]=\frac{1}{p} \mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i}^{-} f\right)^{2}\right]=\frac{1}{1-p} \mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i}^{+} f\right)^{2}\right] .
$$
It follows immediately that $p \mapsto \mathbf{E}_{p}[f]$ is nondecreasing.
Proof. We simply perform an explicit computation using the law $\mathbf{P}_{p}$ :
$$
\begin{aligned}
\frac{d}{d p} \mathbf{E}_{p}[f]= & \frac{d}{d p} \sum_{x \in\{0,1\}^{n}} \prod_{i=1}^{n} p^{x_{i}}(1-p)^{1-x_{i}} f\left(x_{1}, \ldots, x_{n}\right) \\
= & \sum_{i=1}^{n} \sum_{x \in\{0,1\}^{n}} \prod_{j \neq i} p^{x_{j}}(1-p)^{1-x_{j}}(-1)^{1-x_{i}} f\left(x_{1}, \ldots, x_{n}\right) \\
= & \sum_{i=1}^{n} \mathbf{E}_{p}\left[f\left(X_{1}, \ldots, X_{i-1}, 1, X_{i+1}, \ldots, X_{n}\right)\right. \\
& \left.-f\left(X_{1}, \ldots, X_{i-1}, 0, X_{i+1}, \ldots, X_{n}\right)\right] .
\end{aligned}
$$
But note that
$$
\begin{aligned}
& f\left(x_{1}, \ldots, x_{i-1}, 1, x_{i+1}, \ldots, x_{n}\right)=\sup _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right), \\
& f\left(x_{1}, \ldots, x_{i-1}, 0, x_{i+1}, \ldots, x_{n}\right)=\inf _{x_{i}} f\left(x_{1}, \ldots, x_{n}\right)
\end{aligned}
$$
as $f$ is monotone. Moreover, as $f \in\{0,1\}$ is a Boolean function, we have $D_{i} f \in\{0,1\}$ and therefore $D_{i} f=\left(D_{i} f\right)^{2}$. Thus we have shown that
$$
\frac{d}{d p} \mathbf{E}_{p}[f]=\mathbf{E}_{p}\left[\sum_{i=1}^{n} D_{i} f\right]=\mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i} f\right)^{2}\right] .
$$
To prove the second identity in the statement of the lemma, note that $D_{i}^{-} f(x)=\mathbf{1}_{x_{i}=1} D_{i} f(x)$ as $f$ is monotone. But $\mathbf{1}_{X_{i}=1}$ and $D_{i} f\left(X_{1}, \ldots, X_{n}\right)$ are independent as the latter does not depend on $X_{i}$, so that
$$
\mathbf{E}_{p}\left[\left(D_{i}^{-} f\right)^{2}\right]=\mathbf{E}_{p}\left[\mathbf{1}_{X_{i}=1}\left(D_{i} f\right)^{2}\right]=\mathbf{E}_{p}\left[\mathbf{1}_{X_{i}=1}\right] \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]=p \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] .
$$
This gives the second identity. The third identity follows likewise. \(\square\)

The Margulis-Russo lemma shows that the slope of the function $p \mapsto \mathbf{E}_{p}[f]$ is none other than the right-hand side of the discrete Poincaré inequality of Corollary 2.4. Thus the Poincaré inequality immediately yields a lower bound on the slope, and therefore an upper bound on the critical window. This simple observation already illustrates the close connection between sharp transitions and concentration! A direct application of the Poincaré inequality provides us with our first bound on the width of the critical window.

Corollary 8.6 (Bollobás-Thomason). For any monotone Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ and $0<\varepsilon<\frac{1}{2}$, the width of the critical window is at most
$$
p_{1-\varepsilon}-p_{\varepsilon} \leq C(\varepsilon) \min \left(p_{c}, 1-p_{c}\right),
$$
where $C(\varepsilon):=\left(\frac{1-\varepsilon}{\varepsilon}\right)^{1 / \varepsilon}-1>0$.
Proof. Lemma 8.5 and Corollary 2.4 show that
$$
\frac{d}{d p} \mathbf{E}_{p}[f] \geq \frac{1}{p} \operatorname{Var}_{p}[f]=\frac{1}{p} \mathbf{E}_{p}[f]\left(1-\mathbf{E}_{p}[f]\right) .
$$
If $p \in\left[p_{\varepsilon}, p_{1-\varepsilon}\right]$ is in the critical window, then $\mathbf{E}_{p}[f] \in[\varepsilon, 1-\varepsilon]$ and we have
$$
\frac{d}{d p} \log \mathbf{E}_{p}[f] \geq \frac{1}{p}\left(1-\mathbf{E}_{p}[f]\right) \geq \frac{\varepsilon}{p} .
$$
Therefore, by the fundamental theorem of calculus,
$$
\log (1-\varepsilon)-\log \varepsilon=\int_{p_{\varepsilon}}^{p_{1-\varepsilon}} \frac{d}{d p} \log \mathbf{E}_{p}[f] d p \geq \varepsilon\left(\log p_{1-\varepsilon}-\log p_{\varepsilon}\right)
$$
and rearranging yields
$$
p_{1-\varepsilon}-p_{\varepsilon} \leq C(\varepsilon) p_{\varepsilon} \leq C(\varepsilon) p_{c} .
$$
To obtain the bound $p_{1-\varepsilon}-p_{\varepsilon} \leq C(\varepsilon)\left(1-p_{c}\right)$, we repeat the proof using the last identity in Lemma 8.5 instead of the second identity (notice that as $D_{i}^{+} f=-D_{i}^{-}(-f)$, Corollary 2.4 remains valid if we replace $D_{i}^{-}$by $D_{i}^{+}$). \(\square\)

Corollary 8.6 illustrates the basic principle that we will use to control the width of the critical window. However, this result cannot establish the presence of any sharp transition. For example, in cases where the critical probability is bounded away from zero or one, this result is essentially meaningless as it provides a trivial $O(1)$ upper bound on the width of the critical window. This must necessarily be the case, however: we have made no assumptions so far on the Boolean function $f$ other than monotonicity. It is certainly not true that every monotone function exhibits a sharp transition!

Example 8.7 (Dictatorship). Let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ describe the outcome of an election under a fair voting scheme: that is, $f$ is monotone and $p_{c}=\frac{1}{2}$. The latter means that if voters are more likely to vote for a particular party, then that party is more likely to win the election. One might hope that this function exhibits a sharp transition, that is, that the width of the critical window converges to zero as the number of voters is increased (this reflects a well-functioning democracy, that is, the party that voters are more likely to vote for wins the election with high probability). But there is no reason for this to be the case if we do not impose further assumptions. For example, consider the function $f\left(x_{1}, \ldots, x_{n}\right)=x_{1}$ : this is an election where a single distinguished voter (the dictator) decides the outcome of the election. In this setting, clearly $\mathbf{E}_{p}[f]=p$ does not exhibit any form of sharp transition.

Corollary 8.6 provides nontrivial information in situations where the critical probability is very close to zero or one: it shows that the width of the critical window can never be of larger order than the critical probability itself. Thus if $p_{c}=o(1)$, then $p_{1-\varepsilon}-p_{\varepsilon}=o(1)$ as well. However, even in this case it is unreasonable to call this phenomenon a sharp transition: in situations where $p_{c}=o(1)$, the value of $p_{c}$ sets the natural scale for the probability of the phenomenon of interest, so that we can speak of a sharp transition only if the width of the critical window shrinks at a faster rate than the critical probability itself. We will therefore employ the following informal definition:

A monotone Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ is said to exhibit a sharp transition if $p_{1-\varepsilon}-p_{\varepsilon} \ll \min \left(p_{c}, 1-p_{c}\right)$.

What functions exhibit a sharp transition? The proof of Corollary 8.6 provides significant insight, as the only inequality that was used in the proof was the Poincaré inequality! For example, given fixed $\varepsilon>0$ and $p_{c} \leq \frac{1}{2}$, it is readily verified that the only way in which the conclusion of Corollary 8.6 could be substantially improved is if it were the case that
$$
\operatorname{Var}_{p}[f] \stackrel{?}{<} \mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i}^{-} f\right)^{2}\right]
$$
for $p$ in the critical window. We therefore see that
A monotone Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ exhibits a sharp transition if and only if its fluctuations are much smaller than suggested by the Poincaré inequality for $p$ in the critical window.

Thus the study of sharp transitions is intimately connected to a tantalizing question about the concentration phenomenon: we must understand when we can beat the bounds provided by the Poincaré inequalities developed in Chapter 2. This question is evidently of significant interest far beyond the setting of sharp transitions; indeed, we already observed in Remark 2.6 that Poincaré inequalities do not always yield sharp bounds on the fluctuations.

We will therefore aim in the following sections to develop some systematic understanding of when the Poincaré inequality can be improved.

\section*{Problems}
8.1 (Why monotonicity?). We observed as a consequence of the Margulis-Russo lemma that $p \mapsto \mathbf{E}_{p}[f]$ is nondecreasing whenever $f$ is monotone. However, this can be seen in a much more elementary way.
\begin{itemize}
\item[a.] Let $p \leq p^{\prime}$. Show that there is a coupling $\left(X, X^{\prime}\right)$ of $\mathbf{P}_{p}$ and $\mathbf{P}_{p^{\prime}}$ such that $X_{i} \leq X_{i}^{\prime}$ a.s. for every $i=1, \ldots, n$. Conclude that $p \mapsto \mathbf{E}_{p}[f]$ is nondecreasing whenever $f$ is monotone.
\end{itemize}
When $f$ is not monotone, we know little about the map $p \mapsto \mathbf{E}_{p}[f]$. In fact, this map can be essentially arbitrary, as the following exercise shows.
\begin{itemize}
\item[b.] Given any continuous function $h:[0,1] \rightarrow[0,1]$, construct functions $f_{n}$ : $\{0,1\}^{n} \rightarrow\{0,1\}$ so that $\mathbf{E}_{p}\left[f_{n}\right] \rightarrow h(p)$ as $n \rightarrow \infty$ for all $p \in(0,1)$.
\end{itemize}
For this reason, we cannot meaningfully define the notion of a (sharp) transition in general, unless we make an assumption such as monotonicity.
8.2 (The sharpest possible transition). Let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be a fair voting scheme, that is, a monotone Boolean function with $p_{c}=\frac{1}{2}$. In a democratic election, we would like this scheme to exhibit a sharp transition: if $p>\frac{1}{2}$, say, then we would like $f=1$ to occur with very high probability. One might wonder what is the most democratic fair voting scheme.
\begin{itemize}
\item[a.] To answer this question, suppose that $n$ is odd, and let $f_{\text {maj }}(x):=$ $\mathbf{1}_{x_{1}+\ldots+x_{n}>n / 2}$ be the majority voting scheme (we choose $n$ odd to avoid the possibility of a tie). Show that for any fair voting scheme $f$, we have
$$
\mathbf{E}_{p}[f] \leq \mathbf{E}_{p}\left[f_{\mathrm{maj}}\right] \quad \text { for } \quad p \geq \frac{1}{2}, \quad \mathbf{E}_{p}[f] \geq \mathbf{E}_{p}\left[f_{\mathrm{maj}}\right] \quad \text { for } \quad p \leq \frac{1}{2} .
$$
That is, majority has the sharpest transition among fair voting schemes. Hint: write $\mathbf{E}_{p}[f]=\sum_{x} p^{x_{1}+\cdots+x_{n}}(1-p)^{n-x_{1}-\cdots-x_{n}} f(x)$.
\item[b.] Show by explicit computation that $\sqrt{n} \operatorname{Var}_{p}\left[f_{\text {maj }}\right] \asymp \mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i} f_{\text {maj }}\right)^{2}\right]$ for $p$ in the critical window, verifying that one can significantly beat the Poincaré inequality in the presence of this sharp transition.
\item[c.] Use part b. and the Margulis-Russo lemma to argue that the width of the critical window of $f_{\text {maj }}$ is of order $p_{1-\varepsilon}-p_{\varepsilon} \sim \frac{1}{\sqrt{n}}$. (Of course, this could easily be seen directly in this example using the central limit theorem.)
\end{itemize}

\subsection*{8.2 Hypercontractivity and log-Sobolev inequalities}

We have seen in the previous section that in order to exhibit a sharp transition, we must understand when it is possible to beat the Poincaré inequality. The latter will require us to introduce an important new idea, hypercontractivity of Markov semigroups, that will be developed in this section. To explain the significance of this phenomenon, we will begin by isolating the origin of the inefficiency in the Poincaré inequality. This will immediately suggest a program for proving improved Poincaré inequalities, which will be completed in the next section after the necessary theory has been developed.

\subsection*{8.2.1 What is wrong with the Poincaré inequality?}

To understand why the Poincaré inequality might be inefficient, let us revisit the proof of the Poincaré inequality for the standard Gaussian distribution $\gamma=N(0,1)$ in one dimension, which was developed in section 2.3.1. Recall that this measure is stationary for the Ornstein-Uhlenbeck semigroup $P_{t}$, whose Dirichlet form is given by $\mathcal{E}(f, f)=\left\|f^{\prime}\right\|_{L^{2}(\gamma)}^{2}$ and $\left(P_{t} f\right)^{\prime}=e^{-t} P_{t} f^{\prime}$.

To prove the Poincaré inequality in this setting, let us repeat the arguments of section 2.4. The key observation behind the proof is that we have an identity for the variance in terms of the semigroup:
$$
\operatorname{Var}_{\gamma}[f]=2 \int_{0}^{\infty} \mathcal{E}\left(P_{t} f, P_{t} f\right) d t=2 \int_{0}^{\infty} e^{-2 t}\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)}^{2} d t
$$
We immediately obtain the Poincaré inequality from this identity using contractivity of the semigroup $\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)} \leq\left\|f^{\prime}\right\|_{L^{2}(\gamma)}$ (i.e., Jensen's inequality). We emphasize that this is the only inequality that appears in the proof. Therefore, the only way that the Poincaré inequality can be suboptimal is if
$$
\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)} \stackrel{?}{<}\left\|f^{\prime}\right\|_{L^{2}(\gamma)},
$$
that is, if we can substantially improve on the contractivity property of the semigroup. Let us try to understand why this might be possible.

It is clearly impossible to improve contractivity when $t \rightarrow 0$, as we have $\left\|P_{0} f^{\prime}\right\|_{L^{2}(\gamma)}=\left\|f^{\prime}\right\|_{L^{2}(\gamma)}$. On the other hand, $\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)} \rightarrow \mathbf{E}_{\gamma}\left[f^{\prime}\right]$ as $t \rightarrow \infty$ by ergodicity, so it may be possible to improve on contractivity when $t$ is large. In particular, if the function $f$ is monotone (which is the case we are interested in in the setting of sharp transitions), then $f^{\prime} \geq 0$, so the value of $\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)}$ varies between $\approx\left\|f^{\prime}\right\|_{L^{2}(\gamma)}$ for small $t$ and $\approx\left\|f^{\prime}\right\|_{L^{1}(\gamma)}$ for large $t$. We could therefore expect to be able to beat the Poincaré inequality when
$$
\left\|f^{\prime}\right\|_{L^{1}(\gamma)} \stackrel{?}{<}\left\|f^{\prime}\right\|_{L^{2}(\gamma)} .
$$
This idea will be given a precise formulation in the next section.

In order to implement this program, we need to develop a quantitative understanding of how $\left\|P_{t} f^{\prime}\right\|_{L^{2}(\gamma)}$ interpolates between $\left\|f^{\prime}\right\|_{L^{2}(\gamma)}$ and $\left\|f^{\prime}\right\|_{L^{1}(\gamma)}$. It may not be immediately obvious how such a property of the semigroup could be formulated. It turns out that for the Ornstein-Uhlenbeck semigroup, we have the following remarkable quantitative manifestation of this phenomenon:
$$
\left\|P_{t} f\right\|_{2} \leq\|f\|_{p(t)} \quad \text { where } \quad p(t)=1+e^{-2 t} .
$$
This property is called hypercontractivity. While this property can be interpreted rather intuitively as an interpolation between the two extreme cases $t=0$ and $t=\infty$, it should be far from clear at present how it arises for any given semigroup. We presently turn to the explanation of this phenomenon, where we will see that it is intimately connected to some familiar ideas.

\subsection*{8.2.2 Hypercontractivity}

Let $P_{t}$ be a Markov semigroup with stationary measure $\mu$. The semigroup is said to be hypercontractive if $\left\|P_{t} f\right\|_{L^{q}(\mu)} \leq\|f\|_{L^{p}(\mu)}$ for some $q>p$. Not every semigroup is hypercontractive, and the aim of this section is to understand when this phenomenon occurs. In contrast, every Markov semigroup is trivially contractive by Jensen's inequality, that is, the above property holds for $q=p$. We aim to understand how large we can choose $q$ as a function of $p$ and $t$.

To approach this problem, consider the following simple idea. Let $q(t)$ be an increasing function such that $q(0)=p$. To prove hypercontractivity
$$
\left\|P_{t} f\right\|_{L^{q(t)}(\mu)} \leq\|f\|_{L^{p}(\mu)},
$$
it clearly suffices to show that the function $t \mapsto\left\|P_{t} f\right\|_{L^{q(t)}(\mu)}$ is decreasing. We therefore begin by computing the derivative of this function.

Lemma 8.8. For any $f \geq 0$ and increasing function $q(t) \geq 1$, we have
$$
\frac{d}{d t} \log \left\|P_{t} f\right\|_{L^{q(t)}(\mu)}=C_{f}(t)\left\{\operatorname{Ent}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right]-\frac{q(t)^{2}}{q^{\prime}(t)} \mathcal{E}\left(\left(P_{t} f\right)^{q(t)-1}, P_{t} f\right)\right\},
$$
where $C_{f}(t)=q^{\prime}(t) / q(t)^{2}\left\|P_{t} f\right\|_{q(t)}^{q(t)} \geq 0$.
Proof. The proof is just a calculus exercise. By the product rule
$$
\begin{aligned}
\frac{d}{d t} \frac{\log \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right]}{q(t)}= & -\frac{q^{\prime}(t)}{q^{2}(t)\left\|P_{t} f\right\|_{q(t)}^{q(t)}} \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right] \log \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right] \\
& +\frac{1}{q(t)\left\|P_{t} f\right\|_{q(t)}^{q(t)}} \frac{d}{d t} \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right] .
\end{aligned}
$$
Moreover, we have by the chain rule
$$
\frac{d}{d t} \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)}\right]=\frac{q^{\prime}(t)}{q(t)} \mathbf{E}\left[\left(P_{t} f\right)^{q(t)} \log \left(P_{t} f\right)^{q(t)}\right]+q(t) \mathbf{E}_{\mu}\left[\left(P_{t} f\right)^{q(t)-1} \mathscr{L} P_{t} f\right],
$$
where $\mathscr{L}$ is the generator of $P_{t}$. The proof follows by combining these two identities and using the definitions of entropy and of the Dirichlet form. \(\square\)

Lemma 8.8 shows that in order to establish hypercontractivity, we must obtain an inequality between the entropy of a function and the Dirichlet form. But such an inequality is not new to us: what is needed is none other than the log-Sobolev inequality that was already introduced in Chapter 3 in connection with subgaussian concentration! Indeed, the following classic result of Gross shows that these two phenomena are essentially equivalent.

Theorem 8.9 (Gross). Let $P_{t}$ be a reversible Markov semigroup with stationary measure $\mu$. Then the following are equivalent for given $c \geq 0$ :
\begin{itemize}
\item[1.] $\operatorname{Ent}_{\mu}\left[f^{2}\right] \leq 2 c \mathcal{E}(f, f)$ for all $f$ (log-Sobolev inequality).
\item[2.] $\left\|P_{t} f\right\|_{1+(p-1) e^{2 t / c}} \leq\|f\|_{p}$ for all $f, t$ and $p \geq 1$ (hypercontractivity).
\end{itemize}

Proof. Let us first prove $2 \Rightarrow 1$. Note that 2 with $p=2$ implies
$$
\left.\frac{d}{d t} \log \left\|P_{t} f\right\|_{1+e^{2 t / c}}\right|_{t=0}=\lim _{t \downarrow 0} \frac{\log \left\|P_{t} f\right\|_{1+e^{2 t / c}}-\log \|f\|_{2}}{t} \leq 0 .
$$
But then Lemma 8.8 with $q(t)=1+e^{2 t / c}$ yields
$$
\operatorname{Ent}_{\mu}\left[f^{2}\right]-2 c \mathcal{E}(f, f) \leq 0,
$$
which is the desired log-Sobolev inequality.
We now prove the implication $1 \Rightarrow 2$. Let $q(t)=1+(p-1) e^{2 t / c}$. Then
$$
\begin{aligned}
& \frac{d}{d t} \log \left\|P_{t} f\right\|_{L^{q(t)}(\mu)} \\
& \quad \leq C_{f}(t)\left\{2 c \mathcal{E}\left(\left(P_{t} f\right)^{q(t) / 2},\left(P_{t} f\right)^{q(t) / 2}\right)-\frac{q(t)^{2}}{q^{\prime}(t)} \mathcal{E}\left(\left(P_{t} f\right)^{q(t)-1}, P_{t} f\right)\right\}
\end{aligned}
$$
by property 1 and Lemma 8.8. We would like to show that the right-hand side is negative. We must therefore understand how $\mathcal{E}\left(f^{q / 2}, f^{q / 2}\right)$ and $\mathcal{E}\left(f^{q-1}, f\right)$ are related. To gain some intuition, consider first an important special case.

Example 8.10. Suppose that $\mathcal{E}(f, g)=\mathbf{E}_{\mu}[\langle\nabla f, \nabla g\rangle]$ (this is the case, for example, for the Ornstein-Uhlenbeck semigroup). Then we have by the chain rule $\left\|\nabla f^{q / 2}\right\|^{2}=(q / 2)^{2} f^{q-2}\|\nabla f\|^{2}$ and $\left\langle\nabla f^{q-1}, \nabla f\right\rangle=(q-1) f^{q-2}\|\nabla f\|^{2}$. Therefore, we obtain in this special case the crucial identity
$$
\mathcal{E}\left(f^{q-1}, f\right)=\frac{4(q-1)}{q^{2}} \mathcal{E}\left(f^{q / 2}, f^{q / 2}\right) .
$$
We can now readily conclude the proof: we have shown that
$$
\frac{d}{d t} \log \left\|P_{t} f\right\|_{L^{q(t)}(\mu)} \leq C_{f}(t)\left\{2 c-\frac{4(q(t)-1)}{q^{\prime}(t)}\right\} \mathcal{E}\left(\left(P_{t} f\right)^{q(t) / 2},\left(P_{t} f\right)^{q(t) / 2}\right)=0,
$$
where we used that $q(t)=1+(p-1) e^{2 t / c}$ satisfies $q^{\prime}(t)=\frac{2}{c}(q(t)-1)$. Thus
$$
\left\|P_{t} f\right\|_{L^{q(t)}(\mu)} \leq\left\|P_{0} f\right\|_{L^{q(0)}(\mu)}=\|f\|_{L^{p}(\mu)},
$$
which is the desired hypercontractivity property.
Unfortunately, it is not true in general that the Dirichlet form of a semigroup satisfies an analogue of the chain rule (in particular, this is not true in discrete situations where derivatives are replaced by finite differences). Nonetheless, we can always obtain an inequality, which will be more than enough for our purposes. Note that this is the only place in the proof where the reversibility property of the semigroup will be used.

Lemma 8.11. $\mathcal{E}\left(f^{q-1}, f\right) \geq \frac{4(q-1)}{q^{2}} \mathcal{E}\left(f^{q / 2}, f^{q / 2}\right)$.
Proof. Note that as $\mathscr{L} f=\left.\frac{d}{d t} P_{t} f\right|_{t=0}=\lim _{t \downarrow 0}\left(P_{t} f-f\right) / t$, we have
$$
\mathcal{E}(f, g):=-\mathbf{E}_{\mu}[f \mathscr{L} g]=\lim _{t \downarrow 0} \frac{\mathbf{E}_{\mu}[f g]-\mathbf{E}_{\mu}\left[f P_{t} g\right]}{t} .
$$
Let $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$be the stationary Markov process with semigroup $P_{t}$ and $X_{t} \sim \mu$ for all $t$. As we assumed that $P_{t}$ is reversible, we can write
$$
\begin{aligned}
2\left(\mathbf{E}_{\mu}[f g]-\mathbf{E}_{\mu}\left[f P_{t} g\right]\right) & =2 \mathbf{E}_{\mu}[f g]-\mathbf{E}_{\mu}\left[f P_{t} g\right]-\mathbf{E}_{\mu}\left[g P_{t} f\right] \\
& =\mathbf{E}_{\mu}\left[\left\{f\left(X_{t}\right)-f\left(X_{0}\right)\right\}\left\{g\left(X_{t}\right)-g\left(X_{0}\right)\right\}\right] .
\end{aligned}
$$
It therefore suffices to prove the identity
$$
\left(a^{q-1}-b^{q-1}\right)(a-b) \geq \frac{4(q-1)}{q^{2}}\left(a^{q / 2}-b^{q / 2}\right)^{2}
$$
for all $a, b \geq 0$. Suppose without loss of generality that $a>b$. Then
$$
\begin{aligned}
\left(\frac{a^{q / 2}-b^{q / 2}}{a-b}\right)^{2} & =\left(\frac{1}{a-b} \int_{b}^{a} \frac{q}{2} x^{q / 2-1} d x\right)^{2} \\
& \leq \frac{1}{a-b} \int_{b}^{a}\left(\frac{q}{2}\right)^{2} x^{q-2} d x=\frac{q^{2}}{4(q-1)} \frac{a^{q-1}-b^{q-1}}{a-b}
\end{aligned}
$$
by the fundamental theorem of calculus and Jensen's inequality. Rearranging this inequality yields the desired conclusion.

With the inequality of Lemma 8.11 in hand, the remainder of the proof is identical to the special case considered in Example 8.10. \(\square\)

\subsection*{8.2.3 Log-Sobolev inequalities}

It is important at this stage to contrast the result of Theorem 8.9 to the type of log-Sobolev inequalities that were introduced in Chapter 3. In Theorem 8.9, we introduced the log-Sobolev inequality
$$
\begin{equation*}
\operatorname{Ent}_{\mu}\left[f^{2}\right] \leq 2 c \mathcal{E}(f, f) \tag{LS}
\end{equation*}
$$
and showed that is is equivalent to hypercontractivity. On the other hand, in Theorem 3.20 we introduced the modified log-Sobolev inequality
$$
\begin{equation*}
\operatorname{Ent}_{\mu}[f] \leq \frac{c}{2} \mathcal{E}(\log f, f) \tag{MLS}
\end{equation*}
$$
and showed that it is equivalent to exponential decay of the entropy along the semigroup. We already noted in Chapter 3 that (LS) and (MLS) are equivalent in the case that the Dirichlet form $\mathcal{E}(f, g)=\mathbf{E}_{\mu}[\langle\nabla f, \nabla g\rangle]$ satisfies the chain rule, as $\left\langle\nabla \log f^{2}, \nabla f^{2}\right\rangle=4\|\nabla f\|^{2}$. Thus the validity of (LS) for the standard Gaussian measure, and consequently hypercontractivity of the Ornstein-Uhlenbeck semigroup, follows already from Theorem 3.24.

However, for general Markov semigroups, the connection between (LS) and (MLS) is far from clear. It turns out that (LS) implies (MLS), but the converse implication is false (as we will see below). Thus hypercontractivity is, in general, a strictly stronger property than exponential decay of the entropy- though the two coincide when Dirichlet form satisfies the chain rule.

Lemma 8.12. Let $P_{t}$ be a reversible Markov semigroup and let $c \geq 0$ be given. Then we have the following implications:
$$
\begin{aligned}
& \operatorname{Ent}_{\mu}\left[f^{2}\right] \leq 2 c \mathcal{E}(f, f) \text { (log-Sobolev) } \Longrightarrow \\
& \operatorname{Ent}_{\mu}[f] \leq \frac{c}{2} \mathcal{E}(\log f, f) \text { (modified log-Sobolev) } \Longrightarrow \\
& \operatorname{Var}_{\mu}[f] \leq c \mathcal{E}(f, f) \text { (Poincaré) } .
\end{aligned}
$$
Proof. The second implication was already proved in Lemma 3.28. To prove the first implication, we evidently need to show that $4 \mathcal{E}(\sqrt{f}, \sqrt{f}) \leq \mathcal{E}(\log f, f)$. By the same argument as in the proof of Lemma 8.11, it suffices to prove that
$$
4(\sqrt{a}-\sqrt{b})^{2} \leq(\log a-\log b)(a-b)
$$
for all $a, b>0$. This follows from
$$
4\left(\frac{\sqrt{a}-\sqrt{b}}{a-b}\right)^{2}=\left(\frac{1}{a-b} \int_{b}^{a} \frac{1}{\sqrt{x}} d x\right)^{2} \leq \frac{1}{a-b} \int_{b}^{a} \frac{1}{x} d x=\frac{\log a-\log b}{a-b}
$$
by Jensen's inequality, and rearranging yields the conclusion. \(\square\)

In the sequel, we will be particularly interested in two examples: the case of the standard Gaussian measure $\gamma=N(0, I)$ on $\mathbb{R}^{n}$, and the case of the measures $\mathbf{P}_{p}$ on the hypercube $\{0,1\}^{n}$ that arise in the study of sharp transitions. Let us develop the requisite log-Sobolev inequalities for these cases.

Example 8.13 (Gaussian measure). Let $\gamma=N(0, I)$ be the standard Gaussian measure on $\mathbb{R}^{n}$. The associated multidimensional Ornstein-Uhlenbeck semigroup $P_{t}$ is defined simply by taking each coordinate of the associated Markov process $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$to be an independent one-dimensional Ornstein-Uhlenbeck process. More concretely (cf. section 2.3.1), we have
$$
P_{t} f(x)=\mathbf{E}\left[f\left(e^{-t} x+\sqrt{1-e^{-2 t}} \xi\right)\right], \quad \xi \sim N(0, I)
$$
for $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$. The generator and Dirichlet form are given by
$$
\mathscr{L} f=-\langle x, \nabla f(x)\rangle+\Delta f(x), \quad \mathcal{E}(f, g)=\mathbf{E}_{\gamma}[\langle\nabla f, \nabla g\rangle] .
$$
Because the Dirichlet form satisfies the chain rule, it follows immediately from Theorem 3.24 that $\gamma$ satisfies the log-Sobolev inequality
$$
\operatorname{Ent}_{\gamma}\left[f^{2}\right] \leq 2 \mathcal{E}(f, f),
$$
so the Ornstein-Uhlenbeck semigroup is hypercontractive with constant $c=1$.
Example 8.14 (Hypercube). We now turn to the measure $\mathbf{P}_{p}$ on the hypercube $\{0,1\}^{n}$. We view $\mathbf{P}_{p}=\mu_{p} \otimes \cdots \otimes \mu_{p}$ as a product measure of $n$ copies of the measure $\mu_{p}$ on \{0, 1\} such that $\mu_{p}(\{1\})=p$. The associated discrete semigroup $P_{t}$ was already defined in section 2.3.2: it is obtained by attaching to every coordinate an independent Poisson clock of unit rate, where we replace a given coordinate by an independent draw from $\mu_{p}$ every time its clock "ticks". We recall from section 2.3.2 that the generator and Dirichlet form are given by
$$
\mathscr{L} f=-\sum_{i=1}^{n} \delta_{i} f, \quad \mathcal{E}(f, g)=\mathbf{E}_{p}\left[\sum_{i=1}^{n} \delta_{i} f \delta_{i} g\right],
$$
where
$$
\delta_{i} f(x)=f(x)-\int f\left(x_{1}, \ldots, x_{i-i}, z, x_{i+1}, \ldots, x_{n}\right) \mu_{p}(d z) .
$$
In particular, we obtain in the present case
$$
\mathcal{E}(f, f)=p(1-p) \mathbf{E}_{p}\left[\sum_{i=1}^{n}\left(D_{i} f\right)^{2}\right],
$$
as $\mu_{p}\left[\left(g-\mu_{p}(g)\right)^{2}\right]=\left(p(1-p)^{2}+p^{2}(1-p)\right)(g(1)-g(0))^{2}=p(1-p)|D f|^{2}$.
To establish hypercontractivity of the discrete semigroup, we need to prove a log-Sobolev inequality for $\mathbf{P}_{p}$. In fact, by tensorization, it already suffices to prove that $\mu_{p}$ satisfies a log-Sobolev inequality. We previously proved a modified log-Sobolev inequality in Lemma 3.16. However, in the present case, the Dirichlet form does not satisfy the chain rule, and thus the log-Sobolev inequality does not follow. We must therefore proceed more carefully to prove a true log-Sobolev inequality in this setting. The discrete nature of the set \{0, 1\} will play an important role in the proof (unlike in Lemma 3.16).

Lemma 8.15. $\operatorname{Ent}_{\mu_{p}}\left[f^{2}\right] \leq 2 c p(1-p)|D f|^{2}$ with $c=1 / \min (p, 1-p)$.
Proof. Note that as $\log (x) \leq x-1$, we have the general inequality
$$
\operatorname{Ent}[X]:=\mathbf{E}\left[X \log \left(\frac{X}{\mathbf{E}[X]}\right)\right] \leq \mathbf{E}\left[X\left(\frac{X}{\mathbf{E}[X]}-1\right)\right]=\frac{\operatorname{Var}[X]}{\mathbf{E}[X]} .
$$
Writing out the definition of $\mu_{p}$ gives
$$
\operatorname{Ent}_{\mu_{p}}\left[f^{2}\right] \leq \frac{\operatorname{Var}_{\mu_{p}}\left[f^{2}\right]}{\mathbf{E}_{p}\left[f^{2}\right]}=\frac{p(1-p)\left(f(1)^{2}-f(0)^{2}\right)^{2}}{p f(1)^{2}+(1-p) f(0)^{2}} .
$$
But as $a^{2}-b^{2}=(a+b)(a-b)$ and $(a+b)^{2} \leq 2\left(a^{2}+b^{2}\right)$, we can estimate
$$
\operatorname{Ent}_{\mu_{p}}\left[f^{2}\right] \leq \frac{(f(1)+f(0))^{2}}{p f(1)^{2}+(1-p) f(0)^{2}} p(1-p)|D f|^{2} \leq 2 c p(1-p)|D f|^{2},
$$
which concludes the proof. \(\square\)

Combining Lemma 8.15 with tensorization of the entropy (Theorem 3.14) shows that $\mathbf{P}_{p}$ satisfies the log-Sobolev inequality
$$
\operatorname{Ent}_{p}\left[f^{2}\right] \leq 2 c_{p} \mathcal{E}(f, f), \quad c_{p}=\frac{1}{\min (p, 1-p)}
$$
(we write $\operatorname{Ent}_{p}:=\operatorname{Ent}_{\mathbf{P}_{p}}$ for notational simplicity). Consequently, the discrete semigroup is hypercontractive with constant $c=c_{p}$.

Remark 8.16. The biased coin measure $\mu_{p}$ illustrates that log-Sobolev inequalities are generally strictly stronger than modified log-Sobolev inequalities. Note that the log-Sobolev constant $c_{p}$ in Lemma 8.15 diverges as $p \downarrow 0$. While the dependence on $p$ in Lemma 8.15 is not optimal (see Problem 8.3), the log-Sobolev constant must necessarily diverge: indeed, for the function $f(x)=x$
$$
\frac{\operatorname{Ent}_{\mu_{p}}\left[f^{2}\right]}{\mathcal{E}(f, f)}=-\frac{\log p}{1-p} \rightarrow+\infty \quad \text { as } \quad p \downarrow 0 .
$$
On the other hand, $\mu_{p}$ satisfies the modified log-Sobolev inequality
$$
\operatorname{Ent}_{\mu_{p}}[f] \leq \operatorname{Cov}_{\mu_{p}}(\log f, f)=\mathcal{E}(\log f, f)
$$
by Lemma 3.16. Here the constant is independent of $p$, so we see that the modified log-Sobolev inequality behaves much better than the log-Sobolev inequality for small $p$. One should therefore take care to use in any given situation the weakest inequality that suffices for that purpose.

Problems
8.3 (Optimal log-Sobolev constants on the hypercube). The constant $c$ in Lemma 8.15 is not sharp for any value of $p$. It is possible to obtain the best possible constant, but we have to work a bit harder.
\begin{itemize}
\item[a.] Lemma 8.15 shows that $\operatorname{Ent}_{\mu_{1 / 2}}\left[f^{2}\right] \leq 2 c \mathcal{E}(f, f)$ with $c=2$. Show that the inequality even holds with $c=1$, and that this is optimal.
Hint: let $f_{a, b}(0)=a, f_{a, b}(1)=b$, and $h_{a}(b)=\operatorname{Ent}_{\mu_{1 / 2}}\left[f_{a, b}^{2}\right]-2 c \mathcal{E}\left(f_{a, b}, f_{a, b}\right)$. Show that $b=a$ is a local minimum of $h_{a}$ if $c<1$ and a global maximum if $c \geq 1$ (to show the latter, it is helpful to note that $h_{a}$ is concave).
\item[b.] Show that the Gaussian log-Sobolev inequality can be derived from the optimal log-Sobolev inequality of part a. using the central limit theorem.
\end{itemize}

The case $p \neq \frac{1}{2}$ is harder. We proceed in a few steps.
\begin{itemize}
\item[c.] Show that for any $g$ such that $\mu_{p}\left[e^{g}\right]=1$, we have
$$
\sup _{f>0} \frac{\mu_{p}\left[f^{2} g\right]}{p(p-1)|D f|^{2}}=\frac{g(0) g(1)}{\mu_{p}[g]} .
$$
\item[d.] Conclude using the variational formula for entropy (Lemma 3.15) that the optimal log-Sobolev constant $c_{p}^{*}$ for $\mu_{p}$ can be written as
$$
c_{p}^{*}=\sup _{g: \mu_{p}\left[e^{g}\right]=1} \frac{g(0) g(1)}{2 \mathbf{E}_{p}[g]} .
$$
\item[e.] Compute the above supremum to conclude that
$$
c_{p}^{*}=\frac{1}{2} \frac{1}{1-2 p} \log \left(\frac{1-p}{p}\right) .
$$
\end{itemize}
8.4 (Hypercontractivity without reversibility). The assumption that the semigroup is reversible was only used in the proof of Theorem 8.9 in order to ensure that the chain rule inequality of Lemma 8.11. Without reversibility, the latter does not hold, but one can still obtain a partial replacement.
\begin{itemize}
\item[a.] Show that for any (non-reversible) semigroup,
$$
\mathcal{E}\left(f^{q-1}, f\right) \geq \frac{2}{q} \mathcal{E}\left(f^{q / 2}, f^{q / 2}\right) \text { for } q \geq 2 .
$$
Hint: for $q \geq 2$, the function $a \mapsto a^{q / 2}$ is convex. Argue as in the proof of Lemma 8.11 using the first-order condition for convexity instead of Jensen.
\item[b.] Deduce a weaker form of the implication $1 \Rightarrow 2$ in Theorem 8.9 for $p \geq 2$ that holds in the absence of reversibility.
\end{itemize}
8.5 ( $L^{q}$-Poincaré inequalities). Let $\gamma=N(0, I)$ be the standard Gaussian measure on $\mathbb{R}^{n}$. The Gaussian Poincaré inequality states that
$$
\left\|f-\mathbf{E}_{\mu} f\right\|_{L^{2}(\mu)} \leq\|\nabla f\|_{L^{2}(\mu)},
$$
where we write $\|\nabla f\|_{L^{q}(\mu)}^{q}=\mathbf{E}_{\mu}\left[\|\nabla f\|^{q}\right]$. The aim of this problem is to show that $\gamma$ actually satisfies an entire hierarchy of $L^{q}$-Poincaré inequalities
$$
\left\|f-\mathbf{E}_{\mu} f\right\|_{L^{q}(\mu)} \lesssim \sqrt{q}\|\nabla f\|_{L^{q}(\mu)}, \quad q \geq 2
$$
as a consequence of the Gaussian log-Sobolev inequality.
\begin{itemize}
\item[a.] Show that for every $f>0$ and $q \geq 2$
$$
\frac{d}{d q}\|f\|_{L^{q}(\mu)}^{2} \leq\|\nabla f\|_{L^{q}(\mu)}^{2} .
$$
Hint: use the log-Sobolev inequality, the chain rule, and Hölder's inequality.
\item[b.] Show that for all $f$ and $q \geq 2$
$$
\|f\|_{L^{q}(\mu)}^{2} \leq\|f\|_{L^{2}(\mu)}^{2}+(q-2)\|\nabla f\|_{L^{q}(\mu)}^{2} .
$$
Hint: to drop the assumption $f>0$, apply the previous bound to $|f|+\varepsilon$.
\item[c.] Conclude that for all $f$ and $q \geq 2$
$$
\left\|f-\mathbf{E}_{\mu} f\right\|_{L^{q}(\mu)} \leq \sqrt{q-1}\|\nabla f\|_{L^{q}(\mu)} .
$$
\item[d.] Obtain an analogous result for the measure $\mathbf{P}_{1 / 2}$ on the hypercube.
Hint: take inspiration from Lemma 8.11 to replace the chain rule.
\end{itemize}
8.6 (Concentration for non-Lipschitz functions). This problem is a continuation of the previous one. Let $\gamma=N(0,1)$ be the one-dimensional standard Gaussian measure. If $f: \mathbb{R} \rightarrow \mathbb{R}$ is Lipschitz, that is, if $\left\|f^{\prime}\right\|_{\infty} \leq L$ is uniformly bounded, then we have Gaussian concentration
$$
\mathbf{P}_{\gamma}\left[f \geq \mathbf{E}_{\gamma} f+t\right] \leq e^{-t^{2} / 2 L^{2}} .
$$
However, sometimes one encounters functions that are not Lipschitz, but which instead have the property that one of the higher derivatives $f^{(k)}:=\frac{d^{k}}{d x^{k}} f$ is uniformly bounded (for example, if $f$ is a polynomial). We will presently obtain a concentration inequality for this situation.
\begin{itemize}
\item[a.] Show that for any $f$
$$
\left\|f-\mathbf{E}_{\gamma} f\right\|_{L^{q}(\gamma)} \leq \sum_{k=1}^{d-1}(q-1)^{k / 2}\left|\mathbf{E}_{\gamma}\left[f^{(k)}\right]\right|+(q-1)^{d / 2}\left\|f^{(d)}\right\|_{\infty} \quad \text { for } q \geq 2 .
$$
Hint: iterate the bound obtained in the previous problem.
\end{itemize}
\begin{itemize}
\item[b.] Conclude that for any $d \geq 1$ and $f$, and $t>0$
$$
\mathbf{P}_{\gamma}\left[\left|f-\mathbf{E}_{\gamma} f\right| \geq t\right] \leq C_{d} e^{-\eta_{f, d}(t) / C_{d}}
$$
for a universal constant $C_{d}$, where
$$
\eta_{f, d}(t)=\min _{1 \leq k \leq d-1}\left(\frac{t}{\left|\mathbf{E}_{\gamma}\left[f^{(k)}\right]\right|}\right)^{2 / k} \wedge\left(\frac{t}{\left\|f^{(d)}\right\|_{\infty}}\right)^{2 / d} .
$$
Hint: apply Markov's inequality in the form $\mathbf{P}\left[X \geq e\|X\|_{L^{q}}\right] \leq e^{-q}$.
\end{itemize}

Note that it is important in this problem to work with moments rather than Chernoff bounds (cf. Remark 3.3): as soon as $d>2$, the moment generating function of $f$ will be infinite and we cannot prove tail bounds in this manner.
8.7 (Khintchine-Kahane inequality). Let $\varepsilon_{1}, \ldots, \varepsilon_{n}$ be independent random variables such that $\mathbf{P}\left[\varepsilon_{i}=+1\right]=\mathbf{P}\left[\varepsilon_{i}=-1\right]=\frac{1}{2}$, and let $a_{1}, \ldots, a_{n} \in \mathbb{R}$ be arbitrary scalars. Define the random variable
$$
Z=\sum_{i=1}^{n} a_{i} \varepsilon_{i} .
$$
Show that
$$
\|Z\|_{L^{q}} \leq \sqrt{\frac{q-1}{p-1}}\|Z\|_{L^{p}}
$$
for every $q>p>1$. This is known as the Khintchine-Kahane inequality.
Hint: use the optimal hypercontractive constant of Problem 8.3 and observe that $P_{t} f=e^{-t} f+\left(1-e^{-t}\right) \mathbf{E}[f]$ for linear functions $f$. What would happen if you were to use the suboptimal constant from Example 8.14?

\subsection*{8.3 Talagrand's $\boldsymbol{L}^{\mathbf{1}}-\boldsymbol{L}^{\mathbf{2}}$ inequality}

Now that we have developed both the basic ideas behind sharp transitions and the notion of hypercontractivity, we are finally in a position to complete the program initiated in the previous two sections.

\subsection*{8.3.1 Improving Poincaré}

We begin by developing systematically the method suggested in section 8.2.1 for improving on the Poincaré inequality. We would like to simultaneously cover several interesting situations such as Gaussian and discrete variables. To this end, we will work in the following abstract setting. Let $P_{t}$ be a reversible Markov semigroup with stationary measure $\mu$ and Dirichlet form $\mathcal{E}(f, g)$. We will assume that the Dirichlet form can be expressed as
$$
\mathcal{E}(f, f)=\sum_{i=1}^{n} \mathbf{E}_{\mu}\left[\Gamma_{i}(f)^{2}\right],
$$
where $\Gamma_{i}(f)$ is a suitable notion of "gradient in coordinate $i$ ". For example, in the case of the Ornstein-Uhlenbeck semigroup we will choose $\Gamma_{i}(f)=\left|\frac{\partial}{\partial x_{i}} f\right|$, while we will choose $\Gamma_{i}(f)=\left|\delta_{i} f\right|$ for the discrete semigroup on the hypercube. With these definitions, we obtain the following systematic improvement on the Poincaré inequality due to Talagrand (on the discrete cube; the present abstract formulation is due to Cordero-Erausquin and Ledoux).

Theorem 8.17 ( $L^{1}-L^{2}$ inequality). Suppose that $\mu$ satisfies the log-Sobolev inequality with constant $c$ and that $\Gamma_{i}\left(P_{t} f\right) \lesssim P_{t}\left(\Gamma_{i} f\right)$ for all $i, t, f$. Then
$$
\operatorname{Var}_{\mu}[f] \lesssim c \sum_{i=1}^{n} \frac{\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}^{2}}{1+\log \left(\frac{\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}}{\left\|\Gamma_{i}(f)\right\|_{L^{1}(\mu)}}\right)} .
$$

As $\left\|\Gamma_{i}(f)\right\|_{L^{1}(\mu)} \leq\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}$ by Jensen's inequality, the bound of Theorem 8.17 is never worse than the Poincaré inequality (up to the value of the constant). However, this bound provides a precise quantitative expression of the idea envisioned in section 8.2.1 that one could significantly improve on the Poincaré inequality when $\left\|\Gamma_{i}(f)\right\|_{L^{1}(\mu)} \ll\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}$.

Proof. For sake of illustration, let us begin by proving the theorem in the special case of the Ornstein-Uhlenbeck semigroup, in which case $\mu=N(0, I)$ is the standard Gaussian measure on $\mathbb{R}^{n}$ and $\Gamma_{i}(f)=\frac{\partial}{\partial x_{i}} f$. Following the argument of section 8.2.1, we have the following identity:
$$
\operatorname{Var}_{\mu}[f]=\sum_{i=1}^{n} \int_{0}^{\infty} 2 e^{-2 t}\left\|P_{t} \Gamma_{i}(f)\right\|_{L^{2}(\mu)}^{2} d t
$$
We have seen in Example 8.13 that the Ornstein-Uhlenbeck semigroup is hypercontractive with constant $c=1$. Therefore
$$
\left\|P_{t} \Gamma_{i}(f)\right\|_{L^{2}(\mu)} \leq\left\|\Gamma_{i}(f)\right\|_{L^{p(t)}(\mu)} \quad \text { where } \quad p(t)=1+e^{-2 t}:
$$
indeed, using Theorem 8.9, it suffices to note that $q(t)=1+(p(t)-1) e^{2 t}=2$ for all $t$. Substituting into the above variance identity gives
$$
\operatorname{Var}_{\mu}[f] \leq \sum_{i=1}^{n} \int_{1}^{2}\left\|\Gamma_{i}(f)\right\|_{L^{v}(\mu)}^{2} d v,
$$
where we made the change of variables $v=1+e^{-2 t}$. This inequality can already be viewed in its own right as an improved Poincaré inequality, and is in fact slightly sharper in some cases than the inequality in the statement of the Theorem. However, this inequality is a little unwieldy as it involves not
just the $L^{1}$ and $L^{2}$ norms, but also all norms $L^{v}, 1 \leq v \leq 2$ in between. To make it easier to use, we will estimate the $L^{v}$ norm by $L^{1}$ and $L^{2}$ norms using Hölder's inequality. To this end, note that by Hölder's inequality
$$
\mathbf{E}_{\mu}\left[|g|^{v}\right]=\mathbf{E}_{\mu}\left[|g|^{\theta v}|g|^{(1-\theta) v}\right] \leq \mathbf{E}_{\mu}[|g|]^{\theta v} \mathbf{E}_{\mu}\left[g^{2}\right]^{(1-\theta) v / 2}
$$
for $v \in[1,2]$, where $\theta=\theta(v) \in[0,1]$ satisfies $\theta v+(1-\theta) v / 2=1$. Thus
$$
\|g\|_{L^{v}(\mu)} \leq\|g\|_{L^{1}(\mu)}^{\theta(v)}\|g\|_{L^{2}(\mu)}^{1-\theta(v)}=\|g\|_{L^{2}(\mu)}\left(\frac{\|g\|_{L^{1}(\mu)}}{\|g\|_{L^{2}(\mu)}}\right)^{\theta(v)} .
$$
Therefore, using $\theta(v)=2 / v-1$ and another change of variables, we have
$$
\begin{aligned}
\int_{1}^{2}\left\|\Gamma_{i}(f)\right\|_{L^{v}(\mu)}^{2} d v & \leq\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}^{2} \int_{0}^{2}\left(\frac{\left\|\Gamma_{i}(f)\right\|_{L^{1}(\mu)}}{\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}}\right)^{s} \frac{4}{(s+2)^{2}} d s \\
& \leq \frac{e^{2}\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}^{2}}{1+\log \left(\frac{\left\|\Gamma_{i}(f)\right\|_{L^{2}(\mu)}}{\left\|\Gamma_{i}(f)\right\|_{L^{1}(\mu)}}\right)}
\end{aligned}
$$
as $\int_{0}^{2} x^{s} d s \leq e^{2} \int_{0}^{2} e^{s \log (x / e)} d s=e^{2}\left(1-(x / e)^{2}\right) / \log (e / x) \leq e^{2} /(1+\log (1 / x))$ for $x \in[0,1]$. This evidently completes the proof of the $L^{1}-L^{2}$ inequality for the special case of the Ornstein-Uhlenbeck semigroup.

We now turn to the general case. Here the main part of the proof is almost identical, but there is a small additional issue that needs to be addressed. We could begin by writing using Corollary 2.30 the variance identity
$$
\operatorname{Var}_{\mu}[f]=2 \int_{0}^{\infty} \mathcal{E}\left(P_{t} f, P_{t} f\right) d t=2 \sum_{i=1}^{n} \int_{0}^{\infty} \mathbf{E}_{\mu}\left[\Gamma_{i}\left(P_{t} f\right)^{2}\right] d t
$$
What was special for the Ornstein-Uhlenbeck semigroup is that we could write $\Gamma_{i}\left(P_{t} f\right)=e^{-t} P_{t}\left(\Gamma_{i} f\right)$. However, in the general case, we only assumed that $\Gamma_{i}\left(P_{t} f\right) \lesssim P_{t}\left(\Gamma_{i} f\right)$, that is, the exponential factor is missing. This weaker assumption will be essential in order to capture the discrete case, for example. But if we repeat the above proof without the $e^{-t}$ factor, then the integral will diverge. We must therefore find a way to truncate this integral. What enables us to do this is that the log-Sobolev inequality with constant $c$ implies a Poincaré inequality with the same constant by Lemma 8.12. Thus the quantity $\mathcal{E}\left(P_{t} f, P_{t} f\right)$ decays exponentially by Theorem 2.18, so that the large values of $t$ in the above integral are negligible. A convenient way to exploit this is to notice that as $\operatorname{Var}_{\mu}\left[P_{t} f\right] \leq e^{-2 t / c} \operatorname{Var}_{\mu}[f]$ by Theorem 2.18, we have
$$
\operatorname{Var}_{\mu}[f] \leq \frac{\operatorname{Var}_{\mu}[f]-\operatorname{Var}_{\mu}\left[P_{t} f\right]}{1-e^{-2 t / c}}=\frac{2}{1-e^{-2 t / c}} \int_{0}^{t} \mathcal{E}\left(P_{s} f, P_{s} f\right) d s
$$
for any $t$ using Lemma 2.28. In particular, choosing $t=c$ gives
$$
\operatorname{Var}_{\mu}[f] \lesssim \int_{0}^{c} \mathcal{E}\left(P_{t} f, P_{t} f\right) d t=\sum_{i=1}^{n} \int_{0}^{c} \mathbf{E}_{\mu}\left[\Gamma_{i}\left(P_{t} f\right)^{2}\right] d t
$$
that is, we have truncated the integral in the variance representation. This is precisely what we wanted to achieve. The rest of the proof is now almost identical to the Ornstein-Uhlenbeck case. Indeed, by Theorem 8.9, we have $\left\|\Gamma_{i}\left(P_{t} f\right)\right\|_{L^{2}(\mu)} \lesssim\left\|P_{t} \Gamma_{i}(f)\right\|_{L^{2}(\mu)} \leq\left\|\Gamma_{i}(f)\right\|_{L^{p(t)}(\mu)}$ for $p(t)=1+e^{-2 t / c}$. Thus
$$
\operatorname{Var}_{\mu}[f] \lesssim \sum_{i=1}^{n} \int_{0}^{c}\left\|\Gamma_{i}(f)\right\|_{L^{p(t)}(\mu)}^{2} d t \lesssim c \sum_{i=1}^{n} \int_{1}^{2}\left\|\Gamma_{i}(f)\right\|_{L^{v}(\mu)}^{2} d v,
$$
and the proof is completed exactly as above. \(\square\)

As special cases of Theorem 8.17, we deduce the following inequalities for the Gaussian measure and for the hypercube.

Corollary 8.18. For the standard Gaussian measure $\gamma=N(0, I)$ on $\mathbb{R}^{n}$,
$$
\operatorname{Var}_{\gamma}[f] \lesssim \sum_{i=1}^{n} \frac{\left\|\frac{\partial f}{\partial x_{i}}\right\|_{L^{2}(\gamma)}^{2}}{1+\log \left(\frac{\left\|\frac{\partial f}{\partial x_{i}}\right\|_{L^{2}(\gamma)}}{\left\|\frac{\partial f}{\partial x_{i}}\right\|_{L^{1}(\gamma)}}\right)} .
$$
Proof. This case appears already in the proof of Theorem 8.17. \(\square\)

Corollary 8.19. For the measure $\mathbf{P}_{p}$ on the hypercube $\{0,1\}^{n}$, we have
$$
\operatorname{Var}_{p}[f] \lesssim \sum_{i=1}^{n} \frac{\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]}{1+\log \left(\frac{1}{4 p(1-p)} \frac{\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]}{\mathbf{E}_{p}\left[\left|D_{i} f\right|\right]^{2}}\right)} .
$$
Proof. Let $P_{t}$ be the discrete semigroup with stationary measure $\mathbf{P}_{p}$. The conditions of Theorem 8.17 are satisfied if we choose $\Gamma_{i}(f)=\delta_{i} f$, as in this case $\Gamma_{i}\left(P_{t} f\right)=P_{t}\left(\Gamma_{i} f\right)$ (the easiest way to see this is to note that $\delta_{i}$ commutes with the generator $\mathscr{L}$, and therefore also with $P_{t}=e^{t \mathscr{L}}$; see Example 8.14 above for the relevant notations). The result is readily obtained using $\mathbf{E}_{p}\left[\left(\delta_{i} f\right)^{2}\right]=p(1-p) \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]$ and $\mathbf{E}_{p}\left[\left|\delta_{i} f\right|\right]=2 p(1-p) \mathbf{E}_{p}\left[\left|D_{i} f\right|\right]$. \(\square\)

\subsection*{8.3.2 Some illuminating examples}

Before we proceed to apply these results to the problem of establishing sharp transitions, let us illustrate the improvement that can be achieved over the Poincaré inequality in some interesting examples.

Example 8.20 (Gaussian maxima). Consider the function
$$
f(x)=\max _{i \leq n} x_{i}, \quad \frac{\partial f}{\partial x_{i}}(x)=\mathbf{1}_{i=\operatorname{argmax}_{j} x_{j}} .
$$

For $X \sim N(0, I)$, the Poincaré inequality gives
$$
\operatorname{Var}\left[\max _{i \leq n} X_{i}\right] \leq \sum_{i=1}^{n} \mathbf{P}\left[i=\operatorname{argmax}_{j} X_{j}\right]=\sum_{i=1}^{n} \frac{1}{n}=1 .
$$
Here we used that the distribution of $X$ is invariant under permutation of the entries; therefore, by symmetry, each coordinate is equally likely to be the maximizer (and the probability of a tie is zero), so $\mathbf{P}\left[i=\operatorname{argmax}_{j} X_{j}\right]=\frac{1}{n}$.

However, it turns out that the Poincaré inequality is suboptimal in this example: applying Theorem 8.17 gives the much better bound
$$
\operatorname{Var}\left[\max _{i \leq n} X_{i}\right] \lesssim \sum_{i=1}^{n} \frac{\mathbf{P}\left[i=\operatorname{argmax}_{j} X_{j}\right]}{1+\log \left(\mathbf{P}\left[i=\operatorname{argmax}_{j} X_{j}\right]^{-1 / 2}\right)} \asymp \frac{1}{\log n} .
$$
In particular, the variance of the maximum of $n$ standard Gaussian variables is not just dimension-free, but actually becomes increasingly small as $n \rightarrow \infty$. It can be verified by a classical extreme value computation that the above bound on the variance is in fact sharp in this example.

Example 8.21 (First passage percolation on the torus). Consider an $m \times m$ grid $G$ with periodic boundary conditions (that is, beside the regular grid edges, there is are edges between the points $(i, m)$ and $(i, 1)$ and between the points $(m, i)$ and $(1, i)$ for every $1 \leq i \leq m$.) Fix $b>a>0$. To every edge $e$, we attach an independent weight $X_{e}$ that takes the values $a, b$ with equal probability. The weight $X_{e}$ should be interpreted as the length of the edge $e$; in this manner, our grid $G$ becomes a toy model for random geometry. For any path $\gamma$ in $G$, the length of the path is defined as the sum of its edge weights
$$
\operatorname{len}(\gamma):=\sum_{e \in \gamma} X_{e} .
$$
For example, you could think of $G$ as describing random geometry generated by coffee grounds, and by $\operatorname{len}(\gamma)$ the amount of time it takes for water to percolate through these grounds along a given path $\gamma$.

In our toy model, periodic boundary conditions are imposed to simplify the analysis, so the model lives on a discrete torus. The natural quantity to investigate in this setting is the circumference of the torus in the $x$-direction (by symmetry, the circumference in the $y$-direction has the same distribution, so it suffices to consider one direction only). This quantity is defined as
$$
Z:=\min _{\gamma} \sum_{e \in \gamma} X_{e},
$$
where the minimum is taken over all cycles that wind around the torus in the $x$-direction. One such cycle is illustrated in the following figure:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-280.jpg?height=336&width=426&top_left_y=207&top_left_x=535)
Let us denote the (random) cycle of minimal length by $\gamma^{*}$. If there are several cycles of minimal length, we choose $\gamma^{*}$ uniformly at random among them.

It is easy to establish the order of magnitude of the random variable $Z$ : it is trivially seen that $a m \leq Z \leq b m$ a.s., so $Z$ grows linearly in $m$. Much more interesting is the magnitude of the fluctuations. As a first bound, we can consider the Poincaré inequality. To this end, note that
$$
D_{e}^{+} Z:=\sup _{X_{e}} Z-Z=\sup _{X_{e}} \min _{\gamma} \sum_{e^{\prime} \in \gamma} X_{e^{\prime}}-\sum_{e^{\prime} \in \gamma^{*}} X_{e^{\prime}} \leq(b-a) \mathbf{1}_{e \in \gamma^{*}} .
$$
Therefore, the Poincaré inequality gives
$$
\operatorname{Var}[Z] \leq(b-a)^{2} \sum_{e} \mathbf{E}\left[\mathbf{1}_{e \in \gamma^{*}}\right]=(b-a)^{2} \mathbf{E}\left[\left|\gamma^{*}\right|\right],
$$
where $|\gamma|$ denotes the number of edges in $\gamma$. But note that
$$
a\left|\gamma^{*}\right| \leq \sum_{e \in \gamma^{*}} X_{e}=\min _{\gamma} \sum_{e \in \gamma} X_{e} \leq b m,
$$
so $\left|\gamma^{*}\right| \leq b m / a$. We have therefore shown that $\operatorname{Var}[Z] \lesssim m$. This is already a nontrivial bound, as it shows that while the magnitude of $Z$ is of order $m$, its fluctuations are at most of much smaller order $\sqrt{m}$.

However, we can do better by using the $L^{1}-L^{2}$ inequality. To this end, we note as in the proof of Lemma 8.5 that $D_{e}^{+} Z=\mathbf{1}_{X_{e}=a} D_{e} Z$. Therefore, using Corollary 8.19 for $p=\frac{1}{2}$, we can estimate the variance by
$$
\operatorname{Var}[Z] \lesssim \sum_{e} \frac{\mathbf{E}\left[\left(D_{e}^{+} Z\right)^{2}\right]}{\log \left(\mathbf{E}\left[\left(D_{e}^{+} Z\right)^{2}\right] / \mathbf{E}\left[\left|D_{e}^{+} Z\right|\right]^{2}\right)} \lesssim \sum_{e} \frac{\mathbf{P}\left[e \in \gamma^{*}\right]}{\log \left(1 / \mathbf{P}\left[e \in \gamma^{*}\right]\right)} .
$$
In order to improve on the Poincaré bound, we must show that $\mathbf{P}\left[e \in \gamma^{*}\right] \ll 1$. It is far from obvious, for a general percolation model, how to control the probability that a given edge is in the optimal path. However, in our case, the problem is highly simplified by the symmetry of the model. To exploit symmetry, note that the distribution of the model is invariant under rotation the torus around the $x$-axis and around the $y$-axis. Therefore, for a given path $\gamma$, any other path $\gamma^{\prime}$ that is obtained from $\gamma$ by translation is equally likely to be the optimal path. In particular, this implies that all vertical edges have
the same probability of being in $\gamma^{*}$, and similarly all horizontal edges have the same probability of being in $\gamma^{*}$. Therefore
$$
m^{2} \mathbf{P}\left[e_{h} \in \gamma^{*}\right]+m^{2} \mathbf{P}\left[e_{v} \in \gamma^{*}\right]=\sum_{e} \mathbf{P}\left[e \in \gamma^{*}\right]=\mathbf{E}\left[\left|\gamma^{*}\right|\right] \lesssim m,
$$
where $e_{h}$ denotes any horizontal edge and $e_{v}$ denotes any vertical edge. In particular, this shows that $\mathbf{P}\left[e \in \gamma^{*}\right] \lesssim 1 / m$ for every edge $e$, so that
$$
\operatorname{Var}[Z] \lesssim \frac{1}{\log m} \sum_{e} \mathbf{E}\left[\mathbf{1}_{e \in \gamma^{*}}\right] \lesssim \frac{m}{\log m} .
$$
This is strictly better than the bound obtained from the Poincaré inequality.
Remark 8.22. It is conjectured that the first passage percolation model is in the KPZ universality class (precisely what this means is beyond the scope of this course). This suggests that the true order of the fluctuations should be of order $\operatorname{Var}[Z] \sim n^{2 / 3}$ which is much smaller than suggested by Poincaré. It is remarkable that such a simple question remains open. The conclusion obtained from the $L^{1}-L^{2}$ inequality is a very modest step in this direction.

\subsection*{8.3.3 Sharp transitions}

We finally return to the study of sharp transitions. Let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be a Boolean function on the hypercube. Then $\left(D_{i} f\right)^{2}=D_{i} f \in\{0,1\}$, so
$$
\operatorname{Var}_{p}[f] \lesssim \sum_{i=1}^{n} \frac{\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]}{\log \left(1 / \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]\right)} \leq \frac{1}{\log \left(1 / \max _{i} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]\right)} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]
$$
by Corollary 8.19. In particular, we significantly improve on Poincaré when
$$
\max _{i \leq n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] \ll 1 .
$$
Remarkably, it turns out that this phenomenon automatically appears in any model that exhibits sufficient symmetry! For this reason, sharp transitions prove to be a rather ubiquitous phenomenon. We have already seen a hint of this in the Gaussian maxima and percolation examples: in each case, we made use of symmetry in order to simplify the computation of the logarithmic term. We will presently develop this idea into a general principle.

We begin by formalizing what sort of symmetry will be useful to us.
Definition 8.23. Denote by $\Pi_{n}$ the symmetric group on $\{1, \ldots, n\}$. A family of permutations $\Gamma \subseteq \Pi_{n}$ is said to be transitive if for every $i, j \in\{1, \ldots, n\}$, there exists $\sigma \in \Gamma$ such that $\sigma(i)=j$. A function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ is invariant under $\Gamma$ if $f\left(x_{\sigma(1)}, \ldots, x_{\sigma(n)}\right)=f\left(x_{1}, \ldots, x_{n}\right)$ for all $x$ and $\sigma \in \Gamma$.

Theorem 8.24. Suppose that $f:\{0,1\}^{n} \rightarrow\{0,1\}$ is invariant under a transitive family of permutations $\Gamma$. Then we have
$$
\operatorname{Var}_{p}[f] \lesssim \frac{1}{\log n} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right],
$$
that is, the Poincaré inequality is improved by a logarithmic factor.
Proof. Invariance ensures that $D_{i} f\left(x_{1}, \ldots, x_{n}\right)=D_{\sigma(i)} f\left(x_{\sigma(1)}, \ldots, x_{\sigma(n)}\right)$ for all $i, x$ and $\sigma \in \Gamma$. But as $\mathbf{P}_{p}$ has i.i.d. coordinates, this implies
$$
\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]=\mathbf{E}_{p}\left[\left(D_{\sigma(i)} f\right)^{2}\right] \quad \text { for all } i \leq n, \sigma \in \Gamma .
$$
In particular, as $\Gamma$ is transitive, we conclude that all $\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]$ are equal, so
$$
\max _{i \leq n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]=\frac{1}{n} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] .
$$
We now distinguish two cases.
\begin{itemize}
\item[1.] Suppose that
$$
\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]>\log n .
$$
As $\operatorname{Var}_{p}[f]=\mathbf{E}_{p}[f]\left(1-\mathbf{E}_{p}[f]\right)$ for Boolean $f$, we trivially obtain
$$
\operatorname{Var}_{p}[f] \leq 1 \leq \frac{1}{\log n} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] .
$$
\item[2.] Suppose that
$$
\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] \leq \log n .
$$
Then
$$
\max _{i \leq n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] \leq \frac{\log n}{n},
$$
so the conclusion follows from the $L^{1}-L^{2}$ inequality. \(\square\)
\end{itemize}

Corollary 8.25 (Friedgut-Kalai). Suppose that $f:\{0,1\}^{n} \rightarrow\{0,1\}$ is monotone and invariant under a transitive family of permutations $\Gamma$. Then
$$
p_{1-\varepsilon}-p_{\varepsilon} \leq \frac{C(\varepsilon)}{\log n},
$$
where $C(\varepsilon) \geq 0$ is a constant depending only on $\varepsilon$.

Proof. By the Margulis-Russo lemma and Theorem 8.24, we have
$$
\frac{d}{d p} \mathbf{E}_{p}[f] \gtrsim \mathbf{E}_{p}[f]\left(1-\mathbf{E}_{p}[f]\right) \log n \geq \varepsilon^{2} \log n
$$
for $p \in\left[p_{\varepsilon}, p_{1-\varepsilon}\right]$. Therefore
$$
1-2 \varepsilon=\int_{p_{\varepsilon}}^{p_{1-\varepsilon}} \frac{d}{d p} \mathbf{E}_{p}[f] d p \gtrsim\left(p_{1-\varepsilon}-p_{\varepsilon}\right) \varepsilon^{2} \log n .
$$
Rearranging completes the proof. \(\square\)

Corollary 8.25 shows that the width of the critical window of any sufficiently symmetric monotone Boolean function becomes increasingly small as the dimension is increased. This provides a precise formulation of the informal principle that was stated at the beginning of this chapter.

Example 8.26 (Voting schemes). A fair voting scheme is a monotone Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ with $p_{c}=\frac{1}{2}$ (this means that the party that voters prefer on average is the most likely to win the election). Corollary 8.25, or trivial modifications thereof, shows that the critical window of every "sufficiently democratic" voting scheme converges to zero. In particular, any "sufficiently democratic" fair voting scheme exhibits a sharp transition.

In the setting of Corollary 8.25, "sufficiently democratic" means that the voting scheme is invariant under a transitive family of permutations. This means that every voter has equal influence on the election. Not every fair voting scheme is quite so democratic. For example, the electoral college scheme is invariant only under permutation of the voters inside each state. However, Corollary 8.25 is easily modified to show that the critical window is at most of order $1 / \log k$ if every state has at least $k$ individuals. Therefore, the electoral college scheme is "sufficiently democratic" as long as none of the states is too small. Similar reasoning applies to many other schemes.

Example 8.27 (Graph properties). Let $G=(V, E)$ be a graph with $n$ vertices $V=\{1, \ldots, n\}$. As there are $N=\binom{n}{2}$ potential edges, we can view $E$ as an element of $\{0,1\}^{N}$ : that is, an edge is present if the corresponding variable is one. A Boolean function $f:\{0,1\}^{N} \rightarrow\{0,1\}$ is called a graph property if it is a function only of the graph structure and not of the labels of the vertices. In other words, if $\Gamma$ denotes the family of edge permutations that is induced by permutations of the vertices (graph isomorphisms), then $f$ is a graph property if and only if it is $\Gamma$-invariant. For example, all properties considered in Example 8.3 are obviously graph properties.

Note that not every permutation of the edges is induced by a vertex permutation, so $\Gamma \subsetneq \Pi_{N}$. Nonetheless, $\Gamma$ is transitive, as for every choice of vertices $i \neq j$ and $k \neq l$, there is a permutation $\pi$ of $V$ such that $(\pi(i), \pi(j))=(k, l)$. Thus we obtain the remarkable conclusion that the width of the critical window of any graph property of an Erdős-Rényi graph is at most of order $1 / \log n$.

It is important to note that Corollary 8.25 only implies the presence of a sharp transition in cases where $p_{c}$ is bounded away from zero and one as $n \rightarrow$ $\infty$ (for example, for fair voting schemes), or when $p_{c}$ approaches the boundary at a slower than logarithmic rate. Recall that we defined sharp transition as the phenomenon that $p_{1-\varepsilon}-p_{\varepsilon} \ll \min \left(p_{c}, 1-p_{c}\right)$, that is, a sharp transition occurs when the width of the critical window is of much smaller order that the magnitude of the critical probability. Therefore, if the critical probability decays at a faster than logarithmic rate, Corollary 8.25 provides no interesting information. For example, the critical probability for an Erdős-Rényi graph to be connected is of order $\sim \frac{\log n}{n}$, so that Corollary 8.25 is not relevant to this natural graph property. Nonetheless, the connectivity transition of Erdős-Rényi is indeed sharp, as can be shown by different methods.

The restriction to situations where the critical probability is large is one of the main drawbacks of the theory we have developed. While the advantage of this theory is that it is remarkably general, more sophisticated methods are needed to understand situations where the critical probability is small. The present theory is the starting point for much stronger results on sharp transitions that can capture small $p_{c}$ situations in various interesting cases, though this theory is not as complete as the large $p_{c}$ theory developed here. Regardless, the mathematical phenomena that we encountered while developing this theory, such as hypercontractivity, are of much broader significance and arise in many other problems of high-dimensional probability and analysis.

\section*{Problems}
8.8 (Group orbits). Prove the following simple extension of Corollary 8.25. Let $\Gamma$ be a subgroup of the symmetric group $\Pi_{n}$, and let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be monotone and $\Gamma$-invariant. Let $\Gamma(i)=\{\sigma(i): \sigma \in \Gamma\}$ be the orbit of $i \in\{1, \ldots, n\}$. Then the critical window of $f$ has width $\lesssim 1 / \log \left(\min _{i}|\Gamma(i)|\right)$. Give an interpretation in terms of voting schemes (cf. Example 8.26).
8.9 (The least sharp transition). Corollary 8.25 shows that every monotone Boolean function $f:\{0,1\}^{n} \rightarrow\{0,1\}$ that is invariant under a transitive family of permutations has critical window of width at most $1 / \log n$. However, this is a worst-case result: the critical window can certainly be much smaller. We have seen in Problem 8.2 that among all functions with $p_{c}=\frac{1}{2}$, the sharpest transition occurs for the majority function whose critical window width is of order $1 / \sqrt{n}$. In this problem, we will see that the conclusion of Corollary 8.25 is nonetheless the best possible: there exists a monotone Boolean function with $p_{c} \approx \frac{1}{2}$ whose critical window width is of order $1 / \log n$.

The example is known as the tribes function. Consider $n=k \ell$ i.i.d. Bernoulli variables $X_{i j}, i \leq k, j \leq \ell$. The tribes function is given by
$$
f(x)=\max _{i \leq k} \min _{j \leq \ell} x_{i j} .
$$

You can think of this as a voting scheme where all voters are divided into $k$ tribes each consisting of $\ell$ individuals. The election outcome is favorable if at least one tribe votes unanimously for the outcome.
\begin{itemize}
\item[a.] In this model, the critical probability depends on the tribe size $\ell$. Show that the choice $\ell=\left\lceil\log _{2} n-\log _{2} \log n\right\rceil$ ensures that $p_{c} \rightarrow \frac{1}{2}$ as $n \rightarrow \infty$.
\item[b.] Show that if $p=\frac{1}{2}\left(1+c / \log _{2} n\right)$, then $\mathbf{E}_{p}[f] \rightarrow 1-2^{-e^{c}}$ as $n \rightarrow \infty$. Conclude that the width of the critical window is of order $1 / \log n$.
\item[c.] Show that the tribes function $f$ is invariant under a transitive family of permutations, so that Corollary 8.25 is sharp in this example.
\end{itemize}
8.10 (BKKKL). Let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be a monotone Boolean function. The quantity $I_{i}^{p}(f):=\mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]$ is called the influence of the $i$ th coordinate: it is the probability that $f$ will change its value if we flip the value of $X_{i}$. For example, if $f$ is a voting scheme, then $I_{i}^{p}(f)$ is the probability that $i$ th voter will change the outcome of the election by changing her vote.
\begin{itemize}
\item[a.] Show that the Poincaré inequality implies that there is at least one coordinate whose influence is $I_{i}^{p}(f) \geq \frac{1}{n} \operatorname{Var}_{p}[f]$.
\item[b.] Show that the $L^{1}-L^{2}$ inequality implies that there is at least one coordinate whose influence is $I_{i}^{p}(f) \gtrsim \frac{\log n}{n} \operatorname{Var}_{p}[f]$. That is, at least one voter has nontrivial influence over the outcome of the election. This is a famous result of Bourgain, Kahn, Kalai, Katznelson, and Linial (BKKKL).
\item[c.] Show that the example of Problem 8.9 satisfies $I_{i}^{1 / 2}(f) \asymp \frac{\log n}{n} \operatorname{Var}_{1 / 2}[f]$ for all $i$, so that the conclusion of part b. cannot be improved.
\end{itemize}
8.11 (When can we beat Poincaré?). Let $\gamma=N(0, I)$ be the standard Gaussian measure on $\mathbb{R}^{n}$. The Gaussian Poincaré inequality states that $\operatorname{Var}_{\gamma}[g] \leq \mathbf{E}_{\gamma}\left[\|\nabla f\|^{2}\right]$. From the $L^{1}-L^{2}$ inequality, it follows immediately that we can significantly improve on the Poincaré inequality if
$$
\max _{i \leq n} \frac{\left\|\frac{\partial}{\partial x_{i}} f\right\|_{L^{1}(\gamma)}}{\left\|\frac{\partial}{\partial x_{i}} f\right\|_{L^{2}(\gamma)}} \ll 1 .
$$
However, we can even do a bit better. To this end, define
$$
\Delta_{f}:=\frac{\sum_{i=1}^{n}\left\|\frac{\partial}{\partial x_{i}} f\right\|_{L^{1}(\gamma)}^{2}}{\sum_{i=1}^{n}\left\|\frac{\partial}{\partial x_{i}} f\right\|_{L^{2}(\gamma)}^{2}} .
$$
\begin{itemize}
\item[a.] Show that the function $g(x):=1 /\left(1+\log \left(x^{-1 / 2}\right)\right)$ is concave for $x \in[0,1]$.
\item[b.] Show that
$$
\operatorname{Var}_{\gamma}[f] \lesssim g\left(\Delta_{f}\right) \mathbf{E}_{\gamma}\left[\|\nabla f\|^{2}\right] .
$$
\end{itemize}
We therefore beat the Poincaré inequality when $\Delta_{f} \ll 1$. It is natural to ask whether the condition $\Delta_{f} \ll 1$ is also necessary in order to beat the Poincaré inequality. This is certainly not the case for general functions $f$. However, if the function $f$ is monotone (that is, if $\frac{\partial}{\partial x_{i}} f \geq 0$ for all $i$ ), we can say more.
\begin{itemize}
\item[c.] Show that for any function $f$
$$
\operatorname{Var}_{\gamma}[f] \geq \sum_{i=1}^{n}\left(\mathbf{E}_{\gamma}\left[\frac{\partial f}{\partial x_{i}}\right]\right)^{2} .
$$
Hint: use the same variance identity as in the proof of $L^{1}-L^{2}$.
\item[d.] Conclude that if $f$ is monotone, then
$$
\operatorname{Var}_{\gamma}[f] \geq \Delta_{f} \mathbf{E}_{\gamma}\left[\|\nabla f\|^{2}\right] .
$$
\end{itemize}
Thus it turns out that for monotone functions, the condition $\Delta_{f} \ll 1$ is necessary and sufficient to beat the Poincaré inequality. This partially explains the utility of the $L^{1}-L^{2}$ inequality in the study of monotone functions.
8.12 (An alternative approach). We have developed a natural approach to sharp transitions through hypercontractivity and the Talagrand $L^{1}-L^{2}$ inequality. There is an alternative approach, however, that avoids using hypercontractivity but rather works directly with the log-Sobolev inequality. The idea behind this approach is that the log-Sobolev inequality can be viewed in itself as an improvement of the Poincaré inequality, in that it replaces variance of $f$ (an $L^{2}$ norm) by entropy of $f^{2}$ (an $L^{2} \log L$ "norm"); cf. Remark 3.27. This intuition is captured by the following simple observation.
\begin{itemize}
\item[a.] Show that for any $f$
$$
\operatorname{Ent}\left[f^{2}\right] \geq \mathbf{E}\left[f^{2}\right] \log \left(\frac{\|f\|_{L^{2}}^{2}}{\|f\|_{L^{1}}^{2}}\right) .
$$
Hint: write this expression as $\log \mathbf{E}[g]-\mathbf{E}\left[g^{2} \log (1 / g)\right] \geq 0$ for $g=|f| /\|f\|_{L^{2}}$.
\end{itemize}
The difficulty with this approach is to understand how to properly tensorize this inequality. To this end, let $X_{1}, \ldots, X_{n}$ be i.i.d. Bernoulli variables with $X_{i} \sim \mu_{p}$. Following the proof of tensorization of the variance (Theorem 2.3), we can express any function $f:\{0,1\}^{n} \rightarrow \mathbb{R}$ as a sum of martingale increments
$$
f-\mathbf{E}_{p}[f]=\sum_{i=1}^{n} \Delta_{i}, \quad \Delta_{i}(X):=\mathbf{E}\left[f(X) \mid X_{1}, \ldots, X_{i}\right]-\mathbf{E}\left[f(X) \mid X_{1}, \ldots, X_{i-1}\right] .
$$
We denote by $\mathcal{E}(f, g)$ the Dirichlet form defined in Example 8.14.
\begin{itemize}
\item[b.] Show that
$$
\operatorname{Var}_{p}[f]=\sum_{i=1}^{n} \mathbf{E}_{p}\left[\Delta_{i}^{2}\right], \quad \mathcal{E}(f, f)=\sum_{i=1}^{n} \mathcal{E}\left(\Delta_{i}, \Delta_{i}\right) .
$$
Hint: show that $\mathcal{E}\left(\Delta_{i}, \Delta_{j}\right)=0$ for $i \neq j$.
\end{itemize}
\begin{itemize}
\item[c.] Combine parts a. and b. and convexity of $-\log x$ to show that
$$
2 c_{p} \mathcal{E}(f, f) \geq \sum_{i=1}^{n} \mathbf{E}_{p}\left[\Delta_{i}^{2}\right] \log \left(\frac{\mathbf{E}_{p}\left[\Delta_{i}^{2}\right]}{\mathbf{E}_{p}\left[\left|\Delta_{i}\right|\right]^{2}}\right) \geq \operatorname{Var}_{p}[f] \log \left(\frac{\operatorname{Var}_{p}[f]}{\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left|\Delta_{i}\right|\right]^{2}}\right),
$$
where $c_{p}$ denotes the log-Sobolev constant of the measure $\mathbf{P}_{p}$.
\item[d.] Deduce the following inequality that is somewhat reminiscent of $L^{1}-L^{2}$ :
$$
\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] \gtrsim \operatorname{Var}_{p}[f] \log \left(\frac{\operatorname{Var}_{p}[f]}{\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left|D_{i} f\right|\right]^{2}}\right) .
$$
\item[e.] Use the inequality of part d. to give an alternative proof of Theorem 8.24.
\end{itemize}
8.13 (Friedgut's theorem). As was explained in Example 8.26, a consequence of Corollary 8.25 is that any "sufficiently democratic" fair voting scheme has a sharp transition. The goal of this problem is to prove a strong converse to this statement due to Friedgut: if a voting scheme fails to exhibit a sharp transition, then the outcome of the election is essentially controlled by a small (fixed size) group of individuals, also known as a junta.

This problem is a continuation of Problem 8.12, and we adopt the notations and results used there. We let $f:\{0,1\}^{n} \rightarrow\{0,1\}$ be any fair voting scheme, that is, a monotone Boolean function such that $p_{c}=\frac{1}{2}$. Fix $p$, and assume without loss of generality that $\mathbf{E}_{p}\left[\left(D_{1} f\right)^{2}\right] \geq \mathbf{E}_{p}\left[\left(D_{2} f\right)^{2}\right] \geq \cdots \geq \mathbf{E}_{p}\left[\left(D_{n} f\right)^{2}\right]$, that is, the voters are labeled in order of decreasing influence. Define
$$
h_{k}(X):=\mathbf{E}_{p}\left[f(X) \mid X_{1}, \ldots, X_{k}\right], \quad f_{k}:=\mathbf{1}_{h_{k} \geq 1 / 2} .
$$
Then $f_{k}$ is the "best approximation" of the voting scheme $f$ by a voting scheme that is controlled only by the $k$ most influential voters.
\begin{itemize}
\item[a.] Show that $\mathbf{E}_{p}\left[\left(f-f_{k}\right)^{2}\right] \leq 4 \mathbf{E}_{p}\left[\left(f-h_{k}\right)^{2}\right]$ and $\mathcal{E}(f, f) \geq \mathcal{E}\left(f-h_{k}, f-h_{k}\right)$.
\item[b.] Show that
$$
\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] \gtrsim \mathbf{E}_{p}\left[\left(f-f_{k}\right)^{2}\right] \log \left(\frac{\mathbf{E}_{p}\left[\left(f-f_{k}\right)^{2}\right]}{\sum_{i=k+1}^{n} \mathbf{E}_{p}\left[\| D_{i} f \mid\right]^{2}}\right) .
$$
\item[c.] Argue that $\mathbf{E}_{p}\left[\left(D_{j} f\right)^{2}\right] \leq \frac{1}{j} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]$ for all $j \geq 1$, so that
$$
\sum_{i=k+1}^{n} \mathbf{E}_{p}\left[\left|D_{i} f\right|\right]^{2} \leq \frac{1}{k}\left(\sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right]\right)^{2}
$$
\item[d.] Combine parts b. and c. to show that
$$
\mathbf{E}_{p}\left[\left(f-f_{k}\right)^{2}\right] \lesssim \frac{1}{\log k} \sum_{i=1}^{n} \mathbf{E}_{p}\left[\left(D_{i} f\right)^{2}\right] .
$$
\item[e.] If $f$ is a fair voting scheme that fails to exhibit a sharp transition, then the slope $\frac{d}{d p} \mathbf{E}_{p}[f]=O(1)$ for some $p$ in the critical window. Show that in this case, there exists for every $\delta>0$ a voting scheme $f^{\prime}$ that is controlled by at most $k=e^{O(1) / \delta}$ individuals such that $\mathbf{P}_{p}\left[f \neq f^{\prime}\right] \leq \delta$.
\end{itemize}

\section*{Notes}
§8.1. The general study of sharp transitions (as opposed to the study of specific examples) dates back to the work of Margulis [89] in the context of random graphs and Russo [114] in the context of percolation. Lemma 8.5 was proved independently by them. The theory was put on a precise quantitative footing by Talagrand [127] and by Friedgut and Kalai [64], leading to many further developments. Excellent reviews of this theory and its applications can be found in [78, 65, 103]. Corollary 8.6 was proved by Bollobás and Thomason [23]. The conclusion of Problem 8.2 was noted in [64].
§8.2. The notion of hypercontractivity is of great importance in many problems in probability, analysis, and discrete mathematics. It first appeared in the work of Nelson [100, 101] in quantum field theory. A version for discrete measures first appeared in the work of Bonami [24] in harmonic analysis (see also [14]). Of major importance was the paper of Gross [73] who systematically developed the theory of log-Sobolev inequalities and their connection with hypercontractivity. Theorem 8.9 essentially appears in this paper. Further historical remarks can be found in [43, 103]. Lemma 8.11, which enables the formulation for general Markov semigroups, is sometimes known as the Stroock-Varopoulos inequality [122, p. 183], [144]. A detailed treatment of log-Sobolev inequalities in various settings (particularly in statistical mechanics) can be found in [75], while the connections between log-Sobolev, modified log-Sobolev, and Poincaré inequalities is explored in [22]. Problem 8.3 is taken from [115] and Problem 8.4 is taken from [47]. Problems 8.5 and 8.6 are taken from [1] (which also contains a multidimensional version of Problem 8.6).
§8.3. The $L^{1}-L^{2}$ inequality for the hypercube is due to Talagrand [127], who developed it specifically for the investigation of sharp transitions. A precursor for the case $p=\frac{1}{2}$ appeared in a famous paper of Kahn, Kalai and Linial [77]. We have followed the semigroup treatment given in [41]. The application to percolation is due to Benjamini, Kalai, and Schramm [19]; see [65] for a detailed presentation. The book of Chatterjee [37] contains a systematic study of this and other methods for beating the Poincaré inequality (a phenomenon referred to as superconcentration). Corollary 8.25 is due to Friedgut and Kalai [64]. Problem 8.9 has its origin in Ben Or and Linial [17]. Problem 8.10 follows [77, 27]. Problem 8.11 is taken from [37]. The approach of Problem 8.12 is independently due to Falik and Samorodnitsky [61] and Rossignol [112]. Problem 8.13 is due to Friedgut [63], but we follow the approach in [25]. There are various other notions connected to sharp transitions, such as the important idea of noise sensitivity. See [65] for a detailed treatment or [29] for a semigroup approach that is similar in spirit to the methods of this section.

\section*{Universality}

Let $f\left(X_{1}, \ldots, X_{n}\right)=\sum_{k=1}^{n} X_{k}$ be a linear function of independent random variables. Then the central limit theorem suggests that
$$
f\left(X_{1}, \ldots, X_{n}\right) \approx N(\mathbf{E} f, \operatorname{Var} f)
$$
when $n$ is large. In Chapter 3, we showed that the Gaussian nature of fluctuations extends in a weak sense to many nonlinear functions $f$ : the fluctuations of a Lipschitz function of independent random variables are subgaussian.

In this chapter, we will interpret the conclusion of the central limit theorem in a very different light. Observe that the central limit theorem exhibits a remarkably property: it shows that the distribution of a linear function of independent random variables is close to Gaussian regardless of the distribution of the underlying variables $X_{1}, \ldots, X_{n}$ ! The phenomenon that the distribution of a function of many independent random variables tends to be insensitive to the distributions of the underlying variables is called universality. This phenomenon is very common in high-dimensional random structures, and is quite distinct from the concentration phenomenon.

The aim of this chapter is to develop some basic tools for the study of universality properties of general nonlinear functions $f\left(X_{1}, \ldots, X_{n}\right)$ of independent random variables. We will address two distinct questions:
a. When is $\mathbf{E} f\left(X_{1}, \ldots, X_{n}\right)$ insensitive to the distributions of $X_{1}, \ldots, X_{n}$ ?
b. When is the distribution of $f\left(X_{1}, \ldots, X_{n}\right)$ approximately Gaussian?

In principle, these two questions are completely orthogonal. The first is a direct formulation of the notion of universality, and is unrelated to the Gaussian distribution (there is no reason to demand that $f\left(X_{1}, \ldots, X_{n}\right)$ is approximately Gaussian for the universality phenomenon to appear; indeed, this is typically not the case in interesting problems). The second could be viewed as a nonlinear central limit theorem: it asks when Gaussian behavior appears in highly nonlinear settings. Despite that these are independent questions, both will be addressed in this chapter using a common framework.

\subsection*{9.1 The Lindeberg method}

In Chapter 1, we stated the following informal principle:
If $X_{1}, \ldots, X_{n}$ are independent (or weakly dependent) random variables, then the expectation $\mathbf{E}\left[f\left(X_{1}, \ldots, X_{n}\right)\right]$ is "insensitive" to the distribution of $X_{1}, \ldots, X_{n}$ when the function $f$ is "sufficiently smooth."

We presently develop a very simple method that makes this idea precise.
Let us begin by considering the case where $X$ and $Y$ are real-valued random variables with the same mean and variance. Then we can use a rather trivial observation: if we Taylor expand $f$ to third order, the first and second order terms in $\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]$ cancel as $X$ and $Y$ have the same mean and variance. Thus $|\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]|$ is controlled by the third derivative of $f$.

Lemma 9.1. Let $X$ and $Y$ be real-valued random variables with the same mean and variance. Then for any $f: \mathbb{R} \rightarrow \mathbb{R}$, we have
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]| \leq \frac{1}{6}\left\|f^{\prime \prime \prime}\right\|_{\infty} \mathbf{E}\left[|X|^{3}+|Y|^{3}\right] .
$$
Proof. Taylor expanding $f$ to third order gives
$$
\begin{aligned}
\left|f(X)-f(0)-f^{\prime}(0) X-\frac{1}{2} f^{\prime \prime}(0) X^{2}\right| & \leq \frac{1}{6}\left\|f^{\prime \prime \prime}\right\|_{\infty}|X|^{3}, \\
\left|f(Y)-f(0)-f^{\prime}(0) Y-\frac{1}{2} f^{\prime \prime}(0) Y^{2}\right| & \leq \frac{1}{6}\left\|f^{\prime \prime \prime}\right\|_{\infty}|Y|^{3} .
\end{aligned}
$$
We therefore have
$$
\begin{aligned}
& |\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]| \\
& \quad \leq\left|\mathbf{E}\left[f^{\prime}(0)(X-Y)+\frac{1}{2} f^{\prime \prime}(0)\left(X^{2}-Y^{2}\right)\right]\right|+\frac{1}{6}\left\|f^{\prime \prime \prime}\right\|_{\infty} \mathbf{E}\left[|X|^{3}+|Y|^{3}\right] .
\end{aligned}
$$
The proof is concluded using $\mathbf{E}[X-Y]=\mathbf{E}\left[X^{2}-Y^{2}\right]=0$. \(\square\)

The basic message of Lemma 9.1 is that if $f$ has small third derivative, then the expectation $\mathbf{E}[f(X)]$ can depend significantly only on the mean and variance of $X$ but is otherwise nearly insensitive to its distribution. In itself, this rather trivial observation is not terribly useful. Remarkably, however, it becomes a powerful tool when extended to higher-dimensional situations. The key issue that we must address is how to tensorize Lemma 9.1 to higher dimensions. To this end, we will use a simple device that is very similar in spirit to the proof of tensorization of the variance (Theorem 2.3).

Theorem 9.2 (Universality). Let $X$ and $Y$ be random vectors in $\mathbb{R}^{n}$ with independent coordinates, and suppose that $\mathbf{E}\left[X_{i}\right]=\mathbf{E}\left[Y_{i}\right]$ and $\mathbf{E}\left[X_{i}^{2}\right]=\mathbf{E}\left[Y_{i}^{2}\right]$ for all $i$. Then for any $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$, we have
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]| \leq \frac{1}{6} \sum_{i=1}^{n}\left\|\frac{\partial^{3} f}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}+\left|Y_{i}\right|^{3}\right] .
$$

Proof. Define the random vector $Z^{i}:=\left(X_{1}, \ldots, X_{i}, Y_{i+1}, \ldots, Y_{n}\right)$. Then we can write the difference between $\mathbf{E}[f(X)]$ and $\mathbf{E}[f(Y)]$ as a telescoping sum
$$
\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]=\sum_{i=1}^{n}\left\{\mathbf{E}\left[f\left(Z^{i}\right)\right]-\mathbf{E}\left[f\left(Z^{i-1}\right)\right]\right\} .
$$
That is, we replace the coordinates $X_{i}$ by $Y_{i}$ one at a time. To bound the $i$ th summand, we note that Lemma 9.1 gives the estimate
$$
\left|\mathbf{E}\left[f\left(Z^{i}\right) \mid \mathcal{F}^{(i)}\right]-\mathbf{E}\left[f\left(Z^{i-1}\right) \mid \mathcal{F}^{(i)}\right]\right| \leq \frac{1}{6}\left\|\frac{\partial^{3} f}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}+\left|Y_{i}\right|^{3} \mid \mathcal{F}^{(i)}\right],
$$
where we wrote $\mathcal{F}_{(i)}=\left(X_{j}, Y_{j}\right)_{j \neq i}$ and where we used that $\mathbf{E}\left[X_{i} \mid \mathcal{F}^{(i)}\right]=$ $\mathbf{E}\left[Y_{i} \mid \mathcal{F}^{(i)}\right]$ and $\mathbf{E}\left[X_{i}^{2} \mid \mathcal{F}^{(i)}\right]=\mathbf{E}\left[Y_{i}^{2} \mid \mathcal{F}^{(i)}\right]$ as $\left(X_{i}, Y_{i}\right)$ are independent of $\mathcal{F}^{(i)}$. Substituting into the telescoping sum completes the proof. \(\square\)

Remark 9.3. It will be evident that Theorem 9.2 can be improved in various ways. For example, one can obtain better bounds on the remainder term in the Taylor expansion, and one can prove sharper results when we match more moments $\mathbf{E}\left[X_{i}^{\ell}\right]=\mathbf{E}\left[Y_{i}^{\ell}\right]$ for $\ell<k$ (this situation arises, for example, in some problems of random matrix theory). However, the basic principle behind the proof, called the Lindeberg method, is surprisingly useful for proving universality statements and can often be adapted to more sophisticated situations.

We will illustrate the application of Theorem 9.2 in two examples: we will develop a quantitative error bound in the central limit theorem, and we investigate the Wigner semicircle law in random matrix theory.

\subsection*{9.1.1 Universality and the central limit theorem}

Let $X_{1}, \ldots, X_{n}$ and $Y_{1}, \ldots, Y_{n}$ be independent random variables such that $\mathbf{E}\left[X_{i}\right]=\mathbf{E}\left[Y_{i}\right]=0$ and $\mathbf{E}\left[X_{i}^{2}\right]=\mathbf{E}\left[Y_{i}^{2}\right]$ for all $i$. Then Theorem 9.2 gives
$$
\begin{aligned}
& \left|\mathbf{E}\left[g\left(\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i}\right)\right]-\mathbf{E}\left[g\left(\frac{1}{\sqrt{n}} \sum_{i=1}^{n} Y_{i}\right)\right]\right| \\
& \quad \leq \frac{1}{6} \sum_{i=1}^{n}\left(\frac{1}{\sqrt{n}}\right)^{3}\left\|g^{\prime \prime \prime}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}+\left|Y_{i}\right|^{3}\right] \\
& \quad \leq \frac{\left\|g^{\prime \prime \prime}\right\|_{\infty}}{6 \sqrt{n}} \max _{i \leq n} \mathbf{E}\left[\left|X_{i}\right|^{3}+\left|Y_{i}\right|^{3}\right]
\end{aligned}
$$
for every smooth function $g: \mathbb{R} \rightarrow \mathbb{R}$. We therefore see that as long as $\max _{i} \mathbf{E}\left|X_{i}\right|^{3}=o(\sqrt{n})$, the distribution of $\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i}$ becomes increasingly insensitive to the distribution of the random variables $X_{i}$ as $n \rightarrow \infty$. That is, we obtain a quantitative statement of universality in the central limit theorem.

In principle, there is no special connection between the universality property and the Gaussian distribution. In particular, while we have seen that the
distribution of $\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i}$ is insensitive to the distributions of the random variables $X_{i}$, we did not conclude anything about what the distribution of $\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i}$ actually is. It is a rather special feature of the present example that it is easy to derive the central limit theorem from universality alone. Indeed, suppose that $X_{i}$ are independent random variables with mean zero, unit variance, and bounded third moment, and let $G_{i} \sim N(0,1)$ be independent standard Gaussian variables. Then we may certainly make the special choice $Y_{i}=G_{i}$ in the above formula. However, for $G_{i}$, the distribution of $\frac{1}{\sqrt{n}} \sum_{i=1}^{n} G_{i} \sim N(0,1)$ can be explicitly computed. We therefore obtain
$$
\left|\mathbf{E}\left[g\left(\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i}\right)\right]-\int g(x) \frac{e^{-x^{2} / 2}}{\sqrt{2 \pi}} d x\right| \lesssim \frac{\left\|g^{\prime \prime \prime}\right\|_{\infty}}{\sqrt{n}}
$$
for every smooth function $g$, which is a quantitative central limit theorem.

\subsection*{9.1.2 The semicircle law}

In order to illustrate the application of Theorem 9.2 in a nontrivial setting, we presently use it to give a simple proof of a classical result in random matrix theory. This elaborate example will require us to introduce some additional ideas that illustrate various tools that we encountered previously.

Throughout this section, let $X$ be an $n \times n$ symmetric matrix whose entries $X_{i j}$ are independent random variables with $\mathbf{E}\left[X_{i j}\right]=0, \mathbf{E}\left[X_{i j}^{2}\right]=1$, and $\mathbf{E}\left[\left|X_{i j}\right|^{3}\right] \leq C$ for $i \geq j$ (here $C$ is a constant independent of $n$ ). A random matrix $X$ with these properties, called a Wigner matrix, is perhaps the most basic model for a symmetric matrix with random entries.

One of the main goals of random matrix theory is to understand the behavior of the eigenvalues $\lambda_{i}(X)$ of the matrix $X$. To obtain a first rough idea of the scale of these eigenvalues, note that we have
$$
\mathbf{E}\left[\frac{1}{n} \sum_{i=1}^{n} \lambda_{i}(X)^{2}\right]=\frac{1}{n} \mathbf{E}\left[\operatorname{Tr} X^{2}\right]=\frac{1}{n} \sum_{i, j=1}^{n} \mathbf{E}\left[X_{i j}^{2}\right]=n .
$$
That is, the average magnitude of an eigenvalue of $X$ is of order $\sim \sqrt{n}$. This means, in particular, that the eigenvalues of the matrix $X / \sqrt{n}$ should have magnitude of order one. We are interested in understanding how these eigenvalues are distributed when the dimension $n$ of the matrix is large. To this end, we define the spectral distribution of $X / \sqrt{n}$ as
$$
\mu_{n}:=\mathbf{E}\left[\frac{1}{n} \sum_{i=1}^{n} \delta_{\lambda_{i}(X / \sqrt{n})}\right],
$$
where $\delta_{x}$ denotes a point mass at $x$. That is, $\mu_{n}$ is the probability measure on $\mathbb{R}$ such that $\mu_{n}([a, b])$ is the expected fraction of the eigenvalues of $X / \sqrt{n}$ that lie in the interval $[a, b]$. This distribution obeys the following unusual law.

Theorem 9.4 (Wigner semicircle law). The measures $\mu_{n}$ converge in distribution as $n \rightarrow \infty$ to the Wigner semicircle distribution
$$
\mu_{n}(d x) \Longrightarrow \mu_{\mathrm{sc}}(d x):=\frac{1}{2 \pi} \sqrt{4-x^{2}} \mathbf{1}_{|x| \leq 2} d x
$$

The density of the measure $\mu_{\mathrm{sc}}$ has the following form:
![](https://cdn.mathpix.com/cropped/84069114-2465-47d4-9737-76ededbe52cb-293.jpg?height=303&width=503&top_left_y=471&top_left_x=498)
Theorem 9.4 can be interpreted as follows: the (averaged) histogram of the eigenvalues of the matrix $X / \sqrt{n}$ looks, when $n$ is large, like a semicircle. This amusing fact can be verified numerically using your favorite software.

The formulation of Theorem 9.4 immediately evokes two questions:
\begin{itemize}
\item[a.] Where does the semicircle distribution $\mu_{\mathrm{sc}}$ come from?
\item[b.] Why is $\mu_{n}$ insensitive to the distribution of the entries $X_{i j}$ as $n \rightarrow \infty$ ?
\end{itemize}
To prove Theorem 9.4, we will in fact address each of these questions separately. First, we will use Theorem 9.2 to show that the limiting distribution of $\mu_{n}$ is universal. Once this has been established, we can choose any convenient distribution of the entries for the purposes of further analysis. We will find it particularly convenient to complete the proof in the setting of Gaussian Wigner matrices with $X_{i j} \sim N(0,1)$. In this case, we can take full advantage of uniquely Gaussian tools, such as Gaussian integration by parts and the Poincaré inequality, to deduce convergence to the semicircle distribution. Such a two-step approach is quite typical in applications of Theorem 9.2.

Before we can proceed with either part of the proof, we must understand how to prove convergence in distribution of the measures $\mu_{n}$. By definition, we must show that $\int f(u) \mu_{n}(d u)$ converges to $\int f(u) \mu_{\mathrm{sc}}(d u)$ for any bounded continuous function $f$ (it suffices to consider smooth functions with compact support by a routine approximation argument). However, it may not be straightforward to analyze directly an arbitrary continuous function of the eigenvalues of a random matrix. To simplify the problem, a classical idea in probability theory is that it suffices to prove convergence of the characteristic functions $\int e^{i t u} \mu_{n}(d u)$ to $\int e^{i t u} \mu_{\mathrm{sc}}(d u)$. In the setting of random matrices, it proves to the useful to consider instead a somewhat different transformation.

Definition 9.5 (Stieltjes transform). The Stieltjes transform $S_{\mu}$ of a probability measure $\mu$ on $\mathbb{R}$ is the function $S_{\mu}: \mathbb{C} \backslash \mathbb{R} \rightarrow \mathbb{C}$ defined as
$$
S_{\mu}(z):=\int \frac{1}{u-z} \mu(d u) .
$$

Just like the characteristic function, the Stieltjes transform contains all information needed to recover the distribution. In fact, the inversion formula for Stieltjes transforms is much simpler than for characteristic functions.

Lemma 9.6. For any bounded continuous function $f$
$$
\int f(x) \mu(d x)=\lim _{\varepsilon \downarrow 0} \frac{1}{\pi} \int f(x) \operatorname{Im}\left[S_{\mu}(x+i \varepsilon)\right] d x .
$$
Proof. Note that the imaginary part of $(u-z)^{-1}$ can be written as
$$
\frac{1}{\pi} \operatorname{Im}\left[\frac{1}{u-x-i \varepsilon}\right]=\frac{1}{\pi} \frac{\varepsilon}{(u-x)^{2}+\varepsilon^{2}}=\rho_{\varepsilon}(x-u),
$$
where $\rho_{\varepsilon}$ is the probability density function of the Cauchy distribution with mean zero and scale parameter $\varepsilon$. We can therefore write
$$
\frac{1}{\pi} \int f(x) \operatorname{Im}\left[S_{\mu}(x+i \varepsilon)\right] d x=\int f(x) \rho_{\varepsilon}(x-u) d x \mu(d u)=\mathbf{E}\left[f\left(X+Z_{\varepsilon}\right)\right]
$$
where $X \sim \mu$ and $Z_{\varepsilon} \sim \operatorname{Cauchy}(0, \varepsilon)$ are independent. As $Z_{\varepsilon} \rightarrow 0$ in probability as $\varepsilon \rightarrow 0$, the claim follows immediately. \(\square\)

Now that we know that $S_{\mu}$ characterizes the distribution, it is not surprising that pointwise convergence of $S_{\mu}$ characterizes convergence in distribution just as in the case of characteristic functions. The proof is a routine weak convergence argument which we include for completeness.

Lemma 9.7. Let $\mu_{n}$ be any sequence of probability measures on $\mathbb{R}$. Then there is a subsequence along which $S_{\mu_{n_{k}}}$ converges pointwise to the Stieltjes transform $S_{\mu}$ of a sub-probability measure $\mu$. If all such subsequences converge to the same limit and $\mu$ is a probability measure, then $\mu_{n} \Rightarrow \mu$.

Proof. A sequence of measures $\mu_{n}$ on $\mathbb{R}$ is said to converge vaguely to a measure $\mu$ if $\int f d \mu_{n} \rightarrow \int f d \mu$ for every continuous function $f$ that vanishes at infinity. The following facts are classical (see Problem 9.4):
\begin{itemize}
\item[a.] Any sequence of probability measures $\mu_{n}$ on $\mathbb{R}$ has a subsequence that converges vaguely to a limiting sub-probability measure $\mu$ on $\mathbb{R}$.
\item[b.] If every vaguely convergent subsequence of $\mu_{n}$ converges to the same measure $\mu$, and if $\mu$ is a probability measure, then $\mu_{n} \Rightarrow \mu$.
\end{itemize}
We can now easily complete the proof. There exists a subsequence $\mu_{n_{k}}$ that converges vaguely to a sub-probability $\mu$. As $u \mapsto(u-z)^{-1}$ is continuous and vanishes at infinity whenever $z \in \mathbb{C} \backslash \mathbb{R}, S_{\mu_{n_{k}}} \rightarrow S_{\mu}$ pointwise. Now suppose every pointwise convergence subsequence of $S_{\mu_{n}}$ converges to $S_{\mu}$. Then by Lemma 9.6, every vaguley convergent subsequence of $\mu_{n}$ converges to $\mu$. \(\square\)

The previous lemmas show that Stieltjes transforms can be applied in the same way as characteristic functions to prove convergence in distribution. The advantage of Stieltjes transforms is essentially for the following reason. Proving $\int f d \mu_{n} \rightarrow \int f d \mu$ directly for arbitrary bounded continuous functions $f$ can be challenging. Characteristic functions reduce attention to the special case $f(u)=e^{i t u}$, which are analytic functions with many nice properties. Stieltjes transforms instead reduce attention to the case $f(u)=(u-z)^{-1}$, which are algebraic functions. This is particularly convenient in the random matrix setting, as it allows us to use linear algebra to do computations.

Our short detour through probability transforms and limit theorems has little to do with the methods of this course, but was necessary to provide us with the basic objects that appear in the proof of Theorem 9.4. We are now ready to execute the proof. We begin by establishing universality.

Proposition 9.8. Let $X$ and $Y$ be Wigner matrices with $\mathbf{E}\left[X_{i j}\right]=\mathbf{E}\left[Y_{i j}\right]=0$, $\mathbf{E}\left[X_{i j}^{2}\right]=\mathbf{E}\left[Y_{i j}^{2}\right]=1$, and $\mathbf{E}\left[\left|X_{i j}\right|^{3}+\left|Y_{i j}\right|^{3}\right] \leq C$. Denote by $\mu_{n}^{X}$ and $\mu_{n}^{Y}$ the spectral distributions of $X / \sqrt{n}$ and $Y / \sqrt{n}$, respectively. Then
$$
\left|S_{\mu_{n}^{X}}(z)-S_{\mu_{n}^{Y}}(z)\right| \lesssim \frac{C}{|\operatorname{Im}[z]|^{4} \sqrt{n}} .
$$
Proof. Fix $z \in \mathbb{C} \backslash \mathbb{R}$, and define the function
$$
f(X):=\frac{1}{n} \operatorname{Tr}\left[\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}\right]=\frac{1}{n} \sum_{i=1}^{n} \frac{1}{\lambda_{i}(X / \sqrt{n})-z} .
$$
Then by definition $S_{\mu_{n}^{X}}(z)=\mathbf{E}[f(X)]$ and $S_{\mu_{n}^{Y}}(z)=\mathbf{E}[f(Y)]$. As the matrices $X$ and $Y$ are symmetric by definition, we will think of $f$ as being a function only of the independent variables $\left\{X_{i j}: i \geq j\right\}$.

To apply Theorem 9.2, we need to compute the derivatives of $f$. Recall that as $0=\frac{d}{d t} M(t) M(t)^{-1}=\frac{d M(t)}{d t} M(t)^{-1}+M(t) \frac{d M(t)^{-1}}{d t}$ by the chain rule, we have the matrix identity $\frac{d}{d t} M(t)^{-1}=-M(t)^{-1} \frac{d M(t)}{d t} M(t)^{-1}$. Therefore,
$$
\frac{d}{d X_{i j}}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}=-\frac{1}{\sqrt{n}}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1} E_{i j}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1},
$$
where $E_{i j}=\frac{d X}{d X_{i j}}$ is the matrix whose $(i, j)$ and $(j, i)$ entries are one and the remaining entries are zero. In particular, we compute
$$
\begin{aligned}
& \frac{d^{3} f(X)}{d X_{i j}^{3}}= \\
& -\frac{6}{n^{5 / 2}} \operatorname{Tr}\left[\left(\frac{X}{\sqrt{n}}-z I\right)^{-1} E_{i j}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1} E_{i j}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1} E_{i j}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}\right] .
\end{aligned}
$$
But note that as $\left|(u-z)^{-1}\right|=1 /|u-z| \leq 1 /|\operatorname{Im}[z]|$ for every $u \in \mathbb{R}$, we have $\left\|(X / \sqrt{n}-z I)^{-1}\right\| \leq 1 /|\operatorname{Im}[z]|$ where $\|\cdot\|$ denotes the operator norm. Moreover, it is easily seen that $\left\|E_{i j}\right\| \leq \operatorname{Tr}\left[\left|E_{i j}\right|\right] \leq \operatorname{Tr}\left[E_{i j}^{2}\right]^{1 / 2} \leq 2$. We therefore obtain
$$
\left\|\frac{d^{3} f}{d X_{i j}^{3}}\right\|_{\infty} \lesssim \frac{1}{|\operatorname{Im}[z]|^{4} n^{5 / 2}}
$$
using $|\operatorname{Tr}[A B]| \leq \operatorname{Tr}[\mid A] \mid\|B\|$. The conclusion follows from Theorem 9.2. \(\square\)

Proposition 9.8 shows that any limit of the Stieltjes transforms $S_{\mu_{n}}(x)$ must be independent of the choice of distribution of the entries $X_{i j}$ of the underlying Wigner matrices: that is, we have explained the universality that appears in Theorem 9.4. In particular, we are now free to choose any convenient distribution of the entries in the remainder of the proof. We presently complete the proof in the case of Gaussian Wigner matrices, were we can take advantage of specifically Gaussian tools to simplify the computations.

Proposition 9.9. Let $X$ be a Gaussian Wigner matrix with $X_{i j} \sim N(0,1)$ for all $i \geq j$. Then $S_{\mu_{n}}(z) \rightarrow S_{\mu_{\mathrm{sc}}}(z)$ for every $z \in \mathbb{C} \backslash \mathbb{R}$ as $n \rightarrow \infty$.

Proof. The idea behind the proof is a simple algebraic computation. Note that $(Y-z I)(Y-z I)^{-1}=I$ implies $Y(Y-z I)^{-1}=I+z(Y-z I)^{-1}$. Thus
$$
1+z S_{\mu_{n}}(z)=\mathbf{E}\left[\frac{1}{n} \operatorname{Tr}\left[\frac{X}{\sqrt{n}}\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}\right]\right] .
$$
But $\mathbf{E}\left[X_{i j} f(X)\right]=\mathbf{E}\left[\frac{d f(X)}{d X_{i j}}\right]$ by Gaussian integration by parts (Lemma 2.23), so the derivative formula in the proof of Proposition 9.8 yields
$$
\begin{aligned}
& \mathbf{E}\left[X_{i j}\left(\frac{X}{\sqrt{n}}-z I\right)_{i j}^{-1}\right]= \\
& \quad-\frac{1}{\sqrt{n}} \mathbf{E}\left[\left(\frac{X}{\sqrt{n}}-z I\right)_{i i}^{-1}\left(\frac{X}{\sqrt{n}}-z I\right)_{j j}^{-1}+\left(\left(\frac{X}{\sqrt{n}}-z I\right)_{i j}^{-1}\right)^{2}\right]
\end{aligned}
$$
for every $i \neq j$ (for $i=j$, the same equation holds when the right-hand side is multiplied by a factor $\frac{1}{2}$ ). In particular, we obtain
$$
\begin{aligned}
1+z S_{\mu_{n}}(z)= & -\frac{1}{n^{2}} \mathbf{E}\left[\operatorname{Tr}\left[\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}\right]^{2}\right] \\
& -\frac{1}{n^{2}} \mathbf{E}\left[\operatorname{Tr}\left[\left(\frac{X}{\sqrt{n}}-z I\right)^{-2}\right]\right]+\frac{1}{n^{2}} \sum_{i=1}^{n} \mathbf{E}\left[\left(\left(\frac{X}{\sqrt{n}}-z I\right)_{i i}^{-1}\right)^{2}\right] .
\end{aligned}
$$
This expression is rather illuminating. Note first that both terms on the second line of this expression are of order $O\left(n^{-1}\right)$, as $u \mapsto(u-z)^{-1}$ is a bounded function when $z \in \mathbb{C} \backslash \mathbb{R}$. These terms are therefore negligible. On the other hand, the term on the first line is nearly equal to $-S_{\mu_{n}}(z)^{2}$ : it would be equal if we could move the square outside the expectation. To this end, note that
$$
\begin{aligned}
\left|\frac{1}{n^{2}} \mathbf{E}\left[\operatorname{Tr}\left[\left(\frac{X}{\sqrt{n}}-z I\right)^{-1}\right]^{2}\right]-S_{\mu_{n}}(z)^{2}\right| & =\left|\mathbf{E}\left[(f(X)-\mathbf{E} f(X))^{2}\right]\right| \\
& \lesssim \operatorname{Var}[\operatorname{Re} f(X)]+\operatorname{Var}[\operatorname{Im} f(X)],
\end{aligned}
$$
where the function $f$ is defined as in the proof of Proposition 9.8. But it is readily verified using the derivative formula in the proof of Proposition 9.8 that $\left|\frac{d f(X)}{d X_{i j}}\right| \lesssim n^{-3 / 2}$, so that $\operatorname{Var}[\operatorname{Re} f(X)]+\operatorname{Var}[\operatorname{Im} f(X)]=O\left(n^{-1}\right)$ by the Gaussian Poincaré inequality. We have therefore shown that
$$
1+z S_{\mu_{n}}(z)=-S_{\mu_{n}}(z)^{2}+O\left(n^{-1}\right) .
$$
That is, we have obtained an explicit equation for $S_{\mu_{n}}$ in the limit $n \rightarrow \infty$.
To complete the proof, suppose that a subsequence of $S_{\mu_{n}}(z)$ converges to the Stieltjes transform $S(z)$ of some sub-probability measure. Then we must have $1+z S(z)=-S(z)^{2}$, and solving using the quadratic formula yields
$$
S(z)=-\frac{z}{2} \pm \frac{1}{2} \sqrt{z^{2}-4} .
$$
But note that
$$
\begin{aligned}
\lim _{\varepsilon \downarrow 0} \operatorname{Im}[S(x+i \varepsilon)] & =\lim _{\varepsilon \downarrow 0}\left(-\frac{\varepsilon}{2} \pm \frac{1}{2} \operatorname{Im}\left[\sqrt{x^{2}-\varepsilon^{2}+2 i \varepsilon x-4}\right]\right) \\
& = \pm \frac{1}{2} \operatorname{Im}\left[\sqrt{x^{2}-4}\right]= \pm \frac{1}{2} \sqrt{4-x^{2}} \mathbf{1}_{|x| \leq 2}
\end{aligned}
$$
As we assumed that $S(z)$ is the Stieltjes transform of a subprobability measure, it follows that we must choose the positive solution of the quadratic formula, and we conclude using Lemma 9.6 that $S(z)$ is in fact the Stieltjes transform of the semicircle law. As the same law is obtained for any convergent subsequence of $S_{\mu_{n}}(z)$, the conclusion follows from Lemma 9.7. \(\square\)

\section*{Problems}
9.1 (Nonequal means and variances). The proof of Theorem 9.2 is easily extended to the case where $\mathbf{E}\left[X_{i}\right] \neq \mathbf{E}\left[Y_{i}\right]$ and $\mathbf{E}\left[X_{i}^{2}\right] \neq \mathbf{E}\left[Y_{i}^{2}\right]$.
\begin{itemize}
\item[a.] Prove the following generalized variant of Theorem 9.2:
$$
\begin{aligned}
& |\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]| \leq \sum_{i=1}^{n}\left\|\frac{\partial f}{\partial x_{i}}\right\|_{\infty}\left|\mathbf{E}\left[X_{i}\right]-\mathbf{E}\left[Y_{i}\right]\right|+ \\
& \quad \frac{1}{2} \sum_{i=1}^{n}\left\|\frac{\partial^{2} f}{\partial x_{i}^{2}}\right\|_{\infty}\left|\mathbf{E}\left[X_{i}^{2}\right]-\mathbf{E}\left[Y_{i}^{2}\right]\right|+\frac{1}{6} \sum_{i=1}^{n}\left\|\frac{\partial^{3} f}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}+\left|Y_{i}\right|^{3}\right] .
\end{aligned}
$$
\item[b.] Show that the conclusion of Theorem 9.4 continues to hold when the diagonal entries of $X$ have arbitrary mean $\left|\mathbf{E}\left[X_{i i}\right]\right| \leq C$ and variance $\mathbf{E}\left[X_{i i}^{2}\right] \leq C$.
\end{itemize}
9.2 (Better convergence rate in the central limit theorem). We saw in section 9.1.1 that convergence in the central limit theorem occurs with rate $n^{-1 / 2}$ for i.i.d. random variables with zero mean, unit variance, and finite third moment (at least for smooth test functions $g$ ). The aim of this problem is to show that the rate of convergence can sometimes be much faster.
\begin{itemize}
\item[a.] Let $k \geq 1$. Prove a variant of Theorem 9.2 that involves only $\left\|\frac{\partial^{k} f}{\partial x_{i}^{k}}\right\|_{\infty}$.
\item[b.] Let $g \sim N(0,1)$, and suppose that $X_{i}$ are i.i.d. random variables such that the first $k-1$ moments satisfy $\mathbf{E}\left[X_{i}^{\ell}\right]=\mathbf{E}\left[g^{\ell}\right]$ for $\ell<k$, and $\mathbf{E}\left[\left|X_{i}\right|^{k}\right]<\infty$. Then the convergence rate in the central limit theorem is of order $\sim n^{1-k / 2}$ : we obtain fast rates if we match more moments of the Gaussian distribution.
\end{itemize}
9.3 (Sherrington-Kirkpatrick ground state). To define a statistical mechanics model of $n$ spins (particles that can be in one of two states \{-1, 1\}), we must specify for every configuration $\sigma \in\{-1,1\}^{n}$ of spins the energy $H(\sigma)$ of that configuration. Particularly challenging are systems like glass in which the energy landscape is very rough or "disordered". A classical model due to Sherrington and Kirkpatrick models such a rough energy landscape by introducing random interactions between the spins. To this end, let $X_{i j}, 1 \leq i, j \leq n$ be independent random variables with zero mean and unit variance, and define
$$
H(\sigma)=\frac{1}{n^{3 / 2}} \sum_{1 \leq i<j \leq n} X_{i j} \sigma_{i} \sigma_{j} .
$$
The ground-state energy, that is, the energy the system attains at zero temperature (assuming it is in thermal equilibrium), is given by
$$
Z=\min _{\sigma \in\{-1,1\}^{n}} H(\sigma) .
$$
(The scaling of the energy function was chosen so that $Z$ is of order unity.)
One of the basic questions one can ask about this model is whether the ground-state energy is universal, that is, does it depend significantly on the distribution of the variables $X_{i j}$ ? Universality is important from the physical perspective: it states that macroscopic observations are insensitive to the microscopic details in the description of physical systems. We would like to apply Theorem 9.2 to this setting. However, random variable $Z$ is not three times differentiable with respect to the variables $X_{i j}$. The solution to this problem is to introduce a suitable smooth approximation of the minimum.
\begin{itemize}
\item[a.] Show that for any $\beta>0$
$$
\left|Z-Z_{\beta}\right| \leq \frac{n \log 2}{\beta}, \quad Z_{\beta}=-\frac{1}{\beta} \log \left(\sum_{\sigma \in\{-1,1\}^{n}} e^{-\beta H(\sigma)}\right) .
$$
\item[b.] Combine part a. with Theorem 9.2 to show that the expected ground-state energy $\mathbf{E}[Z]$ is insensitive to the distribution of the variables $X_{i j}$.
\end{itemize}
9.4 (Vague convergence). Let $\sigma_{n}$ be a sequence of probability measures on [-1, 1]. As the interval [-1, 1] is compact, any such sequence is tight and therefore admits a subsequence that converges in distribution.
\begin{itemize}
\item[a.] Show that if every convergent subsequence of the sequence $\sigma_{n}$ converges to the same limiting probability measure $\sigma$, then $\sigma_{n} \Rightarrow \sigma$.
Hint: if the conclusion is false, there exists a bounded continuous $f$ such that $\liminf \sigma_{n}(f)<\limsup \sigma_{n}(f)$. Now extract convergent subsequences.
\end{itemize}

Now let $\mu_{n}$ be a sequence of probability measures on $\mathbb{R}$.
\begin{itemize}
\item[b.] Show by example that it is possible that there does not exist any subsequence of $\mu_{n}$ that converges in distribution.
\item[c.] Let $\iota(x):=\tanh (x)$ and define $\sigma_{n}=\mu_{n} \circ \iota^{-1}$. Then each $\sigma_{n}$ is a probability measure on ]-1, 1[, so there exists a subsequence such that $\sigma_{n_{k}} \Rightarrow \sigma$ for a probability measure $\sigma$ on [-1, 1]. Show that $\mu=\sigma_{n} \circ \iota$ is a sub-probability measure on $\mathbb{R}$ and that $\mu_{n_{k}}$ converges vaguely to $\mu$.
\item[d.] Show that if every vaguely convergent subsequence of the sequence $\mu_{n}$ converges to the same limiting sub-probability measure $\mu$, then $\mu_{n} \rightarrow \mu$ vaguely.
\item[e.] Show that if the sequence $\mu_{n}$ converges vaguely to $\mu$ and $\mu$ is a probability measure (as opposed to a sub-probability), then $\mu_{n} \Rightarrow \mu$.
Hint: let $\chi_{k} \in[0,1]$ be a smooth function that vanishes at infinity such that $\chi_{k}(x)=1$ for $|x| \leq k$. Then $f \chi_{k}$ is continuous and vanishes at infinity for every bounded continuous function $f$, and $\left|f-f \chi_{k}\right| \leq\|f\|_{\infty}\left(1-\chi_{k}\right)$.
\end{itemize}
9.5 (Almost sure convergence in the semicircle law). In Theorem 9.4, we have seen that the expected fraction of eigenvalues of $X / \sqrt{n}$ that lie in the interval $[a, b]$ converges to $\mu_{\mathrm{sc}}([a, b])$ as $n \rightarrow \infty$. It turns out there is no need to average: the fraction of eigenvalues of $X / \sqrt{n}$ that lie in the interval $[a, b]$ converges a.s. to $\mu_{\mathrm{sc}}([a, b])$. That is, the histogram of the eigenvalues of a single realization of a large random matrix already looks like a semicircle.
\begin{itemize}
\item[a.] Show that $(A-z I)^{-1}-(B-z I)^{-1}=(A-z I)^{-1}(B-A)(B-z I)^{-1}$.
\item[b.] Deduce that if $A$ and $B$ are matrices that differ only in a single row and column, then $\operatorname{rank}\left((A-z I)^{-1}-(B-z I)^{-1}\right) \leq 2$.
\item[c.] Conclude that if $A$ and $B$ differ only in a single row and column, then $\left|\operatorname{Tr}\left[(A-z I)^{-1}\right]-\operatorname{Tr}\left[(B-z I)^{-1}\right]\right| \leq 4 / \operatorname{Im}[z]$. Hint: use $|\operatorname{Tr}[A]| \leq \operatorname{rank}(A)\|A\|$.
\item[d.] Use McDiarmid's inequality and a Borel-Cantelli argument to show that $\frac{1}{n} \operatorname{Tr}\left[(X / \sqrt{n}-z I)^{-1}\right]-S_{\mu_{n}}(z) \rightarrow 0$ a.s. as $n \rightarrow \infty$.
\item[e.] Conclude in the setting of Theorem 9.4 that the fraction of eigenvalues of $X / \sqrt{n}$ that lie in the interval $[a, b]$ converges a.s. to $\mu_{\mathrm{sc}}([a, b])$.
\end{itemize}

\subsection*{9.2 Stein's method}

In the previous section we developed a very elementary approach-the Lindeberg method-for bounding $|\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]|$ when $X, Y$ are random vectors with independent coordinates. The key idea behind this method was to interpolate between the distributions of $X$ and $Y$ by switching one coordinate at a time: we introduced a sequence of random vectors $Z^{i}$ such that $Z^{0}=X$, $Z^{n}=Y$, and $Z^{i}-Z^{i-1}$ depends only on $X_{i}-Y_{i}$. By writing $\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]$ as a telescoping sum, we could apply a trivial one-dimensional bound to each term in the sum. This idea is reminiscent of the approach that we used to prove tensorization of the variance. This is however by no means the only way in which one can interpolate between two distributions.

In this section, we develop another natural approach that relies on a different notion of interpolation. To interpolate between the distributions of random vectors $X$ and $Y$, we will introduce an ergodic Markov semigroup whose stationary measure is the distribution of $Y$. If $\left(X_{t}\right)_{t \geq 0}$ is the associated Markov process that is started in the initial distribution $X_{0} \sim X$, then $X_{t}$ has the distribution of $X$ at $t=0$ and the distribution of $Y$ as $t \rightarrow \infty$ (we emphasize that in contrast to earlier chapters, here we do not start the Markov process in its stationary distribution). Thus we can view $t \mapsto X_{t}$ as a continuous path that interpolates between these two distributions. This construction enables us to use semigroup methods to develop universality results. As was the case for Poincaré inequalities, the semigroup approach (known as Stein's method in the present setting) provides a powerful tool to investigate universality phenomena that goes significantly beyond the simple tensorization methods. For concreteness, we will focus on the case that $Y$ is Gaussian, though the basic approach can be extended to many other distributions.

Throughout this section, we let $X$ be a random vector on $\mathbb{R}^{n}$ with distribution $\mu$ (unlike in the previous section, we do not assume that $X$ has independent coordinates). We let $G$ be a standard Gaussian vector on $\mathbb{R}^{n}$ with distribution $\gamma:=N(0, I)$, and we denote by
$$
P_{t} f(x):=\mathbf{E}\left[f\left(e^{-t} x+\sqrt{1-e^{-2 t}} G\right)\right]
$$
the Ornstein-Uhlenbeck semigroup with stationary measure $\gamma$. Recall that the generator of $P_{t}$ is given by $\mathscr{L} f(x)=\Delta f(x)-\langle x, \nabla f(x)\rangle$ (see Example 8.13). We can now easily interpolate between the distributions of $X$ and $G$ by using, instead of a telescoping sum as in the Lindeberg method, the fundamental theorem of calculus. To this end, note that we can write
$$
\mathbf{E}[f(G)]-f(x)=P_{\infty} f(x)-P_{0} f(x)=\int_{0}^{\infty} \frac{d}{d t} P_{t} f(x) d t=\int_{0}^{\infty} \mathscr{L} P_{t} f(x) d t .
$$
Substituting $X$ into this identity gives immediately
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|=\left|\mathbf{E}\left[\int_{0}^{\infty} \mathscr{L} P_{t} f(X) d t\right]\right|
$$

This identity is surely an excellent starting point for bounding the quantity $|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|$. However, it is far from clear in first instance how one might control this expression. In particular, the presence of an infinite integral may appear somewhat ominous: if one is not careful when bounding the integrand, the integral may diverge. It will therefore be very useful to begin by simplifying the appearance of this identity by eliminating the infinite integral. To this end, we introduce the following definition.

Definition 9.10 (Potential). The potential operator $\mathscr{G}$ is defined as
$$
\mathscr{G} f:=\int_{0}^{\infty}\left(P_{t} f-\gamma f\right) d t
$$

Of course, this definition achieves little more than hiding the infinite integral in the notation $\mathscr{G} f$. This is useful, however, as we will be able to take care of convergence of the integral once and for all in a single lemma.

Lemma 9.11. Let $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ be an L-Lipschitz function. Then:
\begin{itemize}
\item[1.] The integral in the definition of $\mathscr{G} f$ converges uniformly on compacts.
\item[2.] $\left\|\frac{\partial^{k} \mathscr{G} f}{\partial x_{i}^{k}}\right\|_{\infty} \leq \frac{1}{k}\left\|\frac{\partial^{k} f}{\partial x_{i}^{k}}\right\|_{\infty}$ for every $k \geq 1$ and $1 \leq i \leq n$.
\item[3.] $\|\nabla \mathscr{G} f(x)\| \leq L$ and $\left\|\nabla^{2} \mathscr{G} f(x)\right\| \leq L \sqrt{\frac{2}{\pi}}$ for every $x \in \mathbb{R}^{n}$.
\item[4.] $f-\gamma f=-\mathscr{L} \mathscr{G} f$ (Poisson equation).
\end{itemize}

Proof. To prove convergence, note that
$$
\begin{aligned}
\left|P_{t} f(x)-\gamma f\right| & =\left|\mathbf{E}\left[f\left(e^{-t} x+\sqrt{1-e^{-2 t}} G\right)-f(G)\right]\right| \\
& \leq L \mathbf{E}\left[e^{-t}\|x\|+\left(1-\sqrt{1-e^{-2 t}}\right)\|G\|\right] \leq L e^{-t}(\|x\|+\sqrt{n}),
\end{aligned}
$$
where we used $1-\sqrt{1-e^{-2 t}} \leq e^{-2 t}$ and $\mathbf{E}\|G\| \leq \sqrt{n}$. Thus clearly the integral in the definition of $\mathscr{G} f$ converges uniformly on any compact set.

To bound the derivatives, first note that
$$
\frac{\partial^{k}}{\partial x_{i}^{k}} \mathscr{G} f(x)=\int_{0}^{\infty} \frac{\partial^{k}}{\partial x_{i}^{k}} P_{t} f(x) d t=\int_{0}^{\infty} e^{-k t} P_{t}\left(\frac{\partial^{k} f}{\partial x_{i}^{k}}\right)(x) d t
$$
where we used that $\nabla P_{t} f=e^{-t} P_{t} \nabla f$. Thus the uniform derivative bound follows from $\int_{0}^{\infty} e^{-k t} d t=\frac{1}{k}$. The bound $\|\nabla \mathscr{G} f(x)\| \leq L$ follows similarly as
$$
\|\nabla \mathscr{G} f(x)\|=\left\|\int_{0}^{\infty} e^{-t} P_{t} \nabla f(x) d t\right\| \leq \int_{0}^{\infty} e^{-t} P_{t}\|\nabla f\|(x) d t \leq L .
$$
So far, we have bounded the $k$ th derivatives of $\mathscr{G} f$ by the $k$ th derivatives of $f$. Now, however, we would like to bound the second derivative $\nabla^{2} \mathscr{G} f$ by the Lipschitz constant $L$, which controls the first derivative of $f$. To this end, we use Gaussian integration by parts (Lemma 2.23) to eliminate one derivative:
$$
\begin{aligned}
\frac{\partial^{2}}{\partial x_{i} \partial x_{j}} \mathscr{G} f(x) & =\int_{0}^{\infty} e^{-2 t} \mathbf{E}\left[\frac{\partial^{2} f}{\partial x_{i} \partial x_{j}}\left(e^{-t} x+\sqrt{1-e^{-2 t}} G\right)\right] d t \\
& =\int_{0}^{\infty} \frac{e^{-2 t}}{\sqrt{1-e^{-2 t}}} \mathbf{E}\left[G_{j} \frac{\partial f}{\partial x_{i}}\left(e^{-t} x+\sqrt{1-e^{-2 t}} G\right)\right] d t
\end{aligned}
$$
We can therefore compute (here $B$ is the unit ball in $\mathbb{R}^{n}$ )
$$
\begin{aligned}
& \left\|\nabla^{2} \mathscr{G} f(x)\right\|=\sup _{v, w \in B}\left\langle v, \nabla^{2} \mathscr{G} f(x) w\right\rangle \\
& =\sup _{v, w \in B} \int_{0}^{\infty} \frac{e^{-2 t}}{\sqrt{1-e^{-2 t}}} \mathbf{E}\left[\langle w, G\rangle\left\langle v, \nabla f\left(e^{-t} x+\sqrt{1-e^{-2 t}} G\right)\right\rangle\right] d t \\
& \leq L \sup _{w \in B} \mathbf{E}[|\langle w, G\rangle|] \int_{0}^{\infty} \frac{e^{-2 t}}{\sqrt{1-e^{-2 t}}} d t \leq L \sqrt{\frac{2}{\pi}},
\end{aligned}
$$
where we used that $\mathbf{E}[|\xi|]=\sqrt{\frac{2}{\pi}}$ for $\xi \sim N(0,1)$ and $\frac{e^{-2 t}}{\sqrt{1-e^{-2 t}}}=\frac{d}{d t} \sqrt{1-e^{-2 t}}$.
Finally, to prove the Poisson equation, we simply note that
$$
\mathscr{L} \mathscr{G} f=\int_{0}^{\infty} \mathscr{L} P_{t} f d t=\int_{0}^{\infty} \frac{d}{d t} P_{t} f d t=\gamma f-f
$$
where we used that $\mathscr{L} \gamma f=0$. The proof is complete. \(\square\)

Now that we have established that $\mathscr{G} f$ is a well-defined (and very regular) operator, we can formulate the core principle of Stein's method.

Corollary 9.12 (C. Stein). For every Lipschitz function $f$, we have
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|=|\mathbf{E}[\mathscr{L} \mathscr{G} f(X)]| .
$$
In particular, we have for any probability measure $\mu$ on $\mathbb{R}^{n}$
$$
W_{1}(\mu, \gamma) \leq \sup _{\|\nabla g\| \leq 1,\left\|\nabla^{2} g\right\| \leq \sqrt{\frac{2}{\pi}}}\left|\mathbf{E}_{\mu}[\mathscr{L} g]\right| .
$$
Proof. The first identity follows immediately from the Poisson equation, while the second identity follows from the definition of Wasserstein distance $W_{1}(\mu, \gamma):=\sup _{f \in \operatorname{Lip}\left(\mathbb{R}^{n}\right)}|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|$ and Lemma 9.11. \(\square\)

Corollary 9.12 provides us with a powerful "master theorem" for proving results about Gaussian approximation. In particular, we will see that it can be used both for proving universality results, and for proving central limit theorems in complex situations. At first sight, however, its significance is far from clear: why should $\mathbf{E}_{\mu}[\mathscr{L} g]=\mathbf{E}[\Delta g(X)-\langle X, \nabla g(X)\rangle]$ be small, and what does this have to do with Gaussian distributions? To shed some light on the significance of Corollary 9.12, let us first investigate a trivial situation.

Example 9.13 (Integration by parts characterizes the Gaussian distribution). If $X$ is itself a standard Gaussian random vector, then Lemma 2.23 shows that it satisfies the following Gaussian integration by parts identity:
$$
\mathbf{E}\left[X_{i} \frac{\partial g}{\partial x_{i}}(X)\right]=\mathbf{E}\left[\frac{\partial^{2} g}{\partial^{2} x_{i}}(X)\right]
$$
for every $i, g$. It turns out that the Gaussian integration by parts identity uniquely characterizes the Gaussian distribution. Indeed, if $\mu$ is any distribution such that $X \sim \mu$ satisfies the above identity, then
$$
W_{1}(\mu, \gamma) \leq \sup \left|\mathbf{E}_{\mu}[\mathscr{L} g]\right|=\sup |\mathbf{E}[\Delta g(X)-\langle X, \nabla g(X)\rangle]|=0
$$
by Corollary 9.12, where the supremum is taken over all functions $g$ such that $\|\nabla g\| \leq 1$ and $\left\|\nabla^{2} g\right\| \leq \sqrt{2 / \pi}$. Thus in this case we must have $\mu=\gamma$.

Example 9.13 suggests a rather intuitive interpretation of Stein's method. If a measure $\mu$ possesses the Gaussian integration by parts property, we have seen that $\mu=\gamma$ must be Gaussian. In essence, Corollary 9.12 states that if $\mu$ approximately satisfies the Gaussian integration by parts property, then $\mu \approx \gamma$ must be approximately Gaussian (in a precise quantitative sense). This idea played an important role in the historical development of Stein method.

What remains to be understood is how one might establish, in any given situation, that $\mathbf{E}[\Delta g(X)-\langle X, \nabla g(X)\rangle]$ is small. In many cases, this can be accomplished by a clever use of Taylor expansion in the spirit of Lemma 9.1. We will illustrate this approach presently in two simple examples. In the next section, we will encounter another method for controlling the Stein identity that will allow us to derive a very general nonlinear central limit theorem.

As a first example, let us give an alternative proof of Theorem 9.2 using Stein's method. This shows that the universality principle developed in the previous section can be recovered as a special case of the present approach.

Example 9.14 (Universality). In this example, we assume that $X_{1}, \ldots, X_{n}$ are independent random variables with mean zero and unit variance, and we let $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ be a given function. We would like to bound
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|=|\mathbf{E}[\mathscr{L} g(X)]|=\left|\sum_{i=1}^{n} \mathbf{E}\left[\frac{\partial^{2} g}{\partial x_{i}^{2}}(X)-X_{i} \frac{\partial g}{\partial x_{i}}(X)\right]\right|,
$$
where we defined $g:=\mathscr{G} f$. To this end, define
$$
X^{(i)}:=\left(X_{1}, \ldots, X_{i-1}, 0, X_{i+1}, \ldots, X_{n}\right) .
$$
We first Taylor expand $\frac{\partial g}{\partial x_{i}}$ to second order:
$$
\frac{\partial g}{\partial x_{i}}(X)=\frac{\partial g}{\partial x_{i}}\left(X^{(i)}\right)+X_{i} \frac{\partial^{2} g}{\partial x_{i}^{2}}\left(X^{(i)}\right)+O\left(X_{i}^{2}\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty}\right) .
$$

Multiplying by $X_{i}$ and taking the expectation gives
$$
\begin{aligned}
\mathbf{E}\left[X_{i} \frac{\partial g}{\partial x_{i}}(X)\right] & =\mathbf{E}\left[X_{i} \frac{\partial g}{\partial x_{i}}\left(X^{(i)}\right)+X_{i}^{2} \frac{\partial^{2} g}{\partial x_{i}^{2}}\left(X^{(i)}\right)\right]+O\left(\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}\right]\right) \\
& =\mathbf{E}\left[\frac{\partial^{2} g}{\partial x_{i}^{2}}\left(X^{(i)}\right)\right]+O\left(\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}\right]\right),
\end{aligned}
$$
where we used that $\mathbf{E}\left[X_{i}\right]=0$ and $\mathbf{E}\left[X_{i}^{2}\right]=1$, and that $X_{i}$ and $X^{(i)}$ are independent. The approximate Gaussian integration by parts property is already clearly visible here! The only problem is that the second derivative on the right depends on $X^{(i)}$ rather than on $X$. To resolve this issue, we simply Taylor expand this term as well, which yields another remainder term
$$
\frac{\partial^{2} g}{\partial x_{i}^{2}}\left(X^{(i)}\right)=\frac{\partial^{2} g}{\partial x_{i}^{2}}(X)+O\left(\left|X_{i}\right|\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty}\right) .
$$
Putting everything together yields the bound
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]| \lesssim \sum_{i=1}^{n}\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty} \mathbf{E}\left[\left|X_{i}\right|^{3}\right]
$$
(we used $\mathbf{E}\left[\left|X_{i}\right|\right] \leq 1 \leq \mathbf{E}\left[\left|X_{i}\right|^{3}\right]$ as $\mathbf{E}\left[X_{i}^{2}\right]=1$ ). But as $\left\|\frac{\partial^{3} g}{\partial x_{i}^{3}}\right\|_{\infty} \lesssim\left\|\frac{\partial^{3} f}{\partial x_{i}^{3}}\right\|_{\infty}$ by Lemma 9.11, we essentially recover the conclusion of Theorem 9.2.

Remark 9.15. Note that the statement of Theorem 9.2 was formulated for any pair of random vectors $X, Y$ with independent entries, while in the present setting one of the vectors was assumed to be Gaussian. However, this is not an issue: if $Y$ is another random vector whose entries are independent with mean zero and unit variance, we can simply estimate
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(Y)]| \leq|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|+|\mathbf{E}[f(Y)]-\mathbf{E}[f(G)]|
$$
and apply the above bound to each term to recover Theorem 9.2 (the statement is also easily extended to arbitrary means and variances by scaling and centering $X$ and $Y$ ). Therefore, even though the Gaussian distribution played a central role in our development of Stein's method (through the choice of semigroup), we nonetheless recover a genuine universality statement.

As a second example, we will use Stein's method to bound the rate of convergence in the central limit theorem with respect to the Wasserstein distance. In this setting, we will use Stein's method in a very different manner than when we proved universality: in particular, here the Gaussian distribution plays a special role. (One can apply similar ideas to prove quantitative bounds in limit theorems with other limiting distributions, such as Poisson limits; however, each distribution requires its own variant of Stein's method for the associated semigroup, which can be developed along the same lines.)

Example 9.16 (Wasserstein convergence rate in the central limit theorem). Let $Z_{1}, \ldots, Z_{k}$ be independent random variables with zero mean and unit variance. The central limit theorem states that the random variable
$$
X:=\frac{1}{\sqrt{k}} \sum_{i=1}^{k} Z_{i}
$$
is approximately Gaussian. The aim of this example is to prove a strong quantitative form of this statement. We will denote the distribution of $X$ as $X \sim \mu_{k}$, and we denote by $\gamma$ the standard Gaussian measure on $\mathbb{R}$.

Proposition 9.17. In the present setting
$$
W_{1}\left(\mu_{k}, \gamma\right) \lesssim \frac{1}{k^{3 / 2}} \sum_{i=1}^{k} \mathbf{E}\left[\left|Z_{i}\right|^{3}\right] .
$$

Unlike in the case of universality, our aim here is not to understand what happens to the distribution of $X$ when we change the distribution of the random vector $Z_{1}, \ldots, Z_{k}$ to that of a Gaussian vector. Rather, we would like to understand how far is the distribution of the one-dimensional random variable $X$ itself from a one-dimensional Gaussian $G \sim N(0,1)$. We will therefore apply Stein's method in the one-dimensional setting $n=1$.

Proof (Proposition 9.17). Let $f: \mathbb{R} \rightarrow \mathbb{R}$ be any 1 -Lipschitz function, and let $g=\mathscr{G} f$ be its (one-dimensional) potential. By Corollary 9.12, we have
$$
\begin{aligned}
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]| & =\left|\mathbf{E}\left[g^{\prime \prime}(X)-X g^{\prime}(X)\right]\right| \\
& =\left|\mathbf{E}\left[g^{\prime \prime}(X)\right]-\frac{1}{\sqrt{k}} \sum_{i=1}^{k} \mathbf{E}\left[Z_{i} g^{\prime}(X)\right]\right|
\end{aligned}
$$
To make this expression small, we would like to express $\mathbf{E}\left[Z_{i} g^{\prime}(X)\right]$ in terms of $g^{\prime \prime}$. For our present purposes, it will be convenient to use the following exact expression for the first-order Taylor expansion of $g^{\prime}$.

Lemma 9.18. Let $U \sim \operatorname{Unif}([0,1])$ be a uniform random variable. Then
$$
g^{\prime}(x)-g^{\prime}(y)=(x-y) \mathbf{E}\left[g^{\prime \prime}(y+U(x-y))\right] .
$$
Proof. We clearly have
$$
g^{\prime}(x)-g^{\prime}(y)=\int_{0}^{1} \frac{d}{d t} g^{\prime}(t x+(1-t) y) d t=(x-y) \int_{0}^{1} g^{\prime \prime}(y+t(x-y)) d t
$$
by the fundamental theorem of calculus. \(\square\)

If we use Lemma 9.18 to Taylor expand $g^{\prime}$ around a point $X^{i}$, we obtain
$$
\mathbf{E}\left[Z_{i} g^{\prime}(X)\right]=\mathbf{E}\left[Z_{i} g^{\prime}\left(X^{i}\right)\right]+\mathbf{E}\left[Z_{i}\left(X-X^{i}\right) g^{\prime \prime}\left(X^{i}+U\left(X-X^{i}\right)\right)\right]
$$
with $U \sim \operatorname{Unif}([0,1])$ independent of $Z_{1}, \ldots, Z_{n}, X^{i}$. How do we choose $X^{i}$ ? The main idea to keep in mind is that we would like to mimic the Gaussian integration by parts formula, so only $g^{\prime \prime}$ should appear on the right-hand side. We should therefore choose $X^{i}$ such that $\mathbf{E}\left[Z_{i} g^{\prime}\left(X^{i}\right)\right]=0$. In the present setting, this is easily accomplished by choosing
$$
X^{i}:=\frac{1}{\sqrt{k}} \sum_{j \neq i} Z_{j},
$$
so that $X^{i}$ is independent of $Z_{i}$ and $X-X^{i}=\frac{Z_{i}}{\sqrt{k}}$. Then $\mathbf{E}\left[Z_{i} g^{\prime}\left(X^{i}\right)\right]$ vanishes as $\mathbf{E}\left[Z_{i}\right]=0$, and we obtain the approximate integration by parts identity
$$
\mathbf{E}\left[Z_{i} g^{\prime}(X)\right]=\mathbf{E}\left[\frac{Z_{i}^{2}}{\sqrt{k}} g^{\prime \prime}\left(X^{i}+\frac{U Z_{i}}{\sqrt{k}}\right)\right] .
$$
We have therefore shown that
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]|=\left|\frac{1}{k} \sum_{i=1}^{k} \mathbf{E}\left[g^{\prime \prime}\left(X^{i}+\frac{Z_{i}}{\sqrt{k}}\right)-Z_{i}^{2} g^{\prime \prime}\left(X^{i}+\frac{U Z_{i}}{\sqrt{k}}\right)\right]\right| .
$$
At this stage, the remainder of the proof should be almost obvious. Suppose $g^{\prime \prime}$ was evaluated at the point $X^{i}$ (rather than $X^{i}+Z_{i} / \sqrt{k}$ and $X^{i}+U Z_{i} / \sqrt{k}$ ) in this expression. Then the right-hand side would vanish as $\mathbf{E}\left[Z_{i}^{2}\right]=1$ and as $Z_{i}$ is independent of $X^{i}$. Therefore, if we could Taylor expand $g^{\prime \prime}$ to first order around $X^{i}$, then we could bound the right-hand side by the remainder terms which are precisely of the order suggested by Proposition 9.17. The problem with this approach is that we do not know that $g^{\prime \prime \prime}$ is bounded: this does not follow from Lemma 9.11 as we only assumed that $f$ is Lipschitz. Fortunately, it will suffice to use the following slightly weaker property.

Lemma 9.19. $\left|g^{\prime \prime}(x)-g^{\prime \prime}(y)\right| \lesssim(1+|y|)|x-y|$ for every $x, y \in \mathbb{R}$.
Proof. By construction, $g$ satisfies the Poisson equation
$$
g^{\prime \prime}(x)-x g^{\prime}(x)=\gamma f-f(x) .
$$
We therefore obtain
$$
\left|g^{\prime \prime}(x)-g^{\prime \prime}(y)\right| \leq|f(x)-f(y)|+\left|g^{\prime}(x)\right||x-y|+|y|\left|g^{\prime}(x)-g^{\prime}(y)\right| .
$$
But $f$ is 1 -Lipschitz, $\left|g^{\prime}\right| \leq 1$ and $g^{\prime}$ is $\sqrt{\frac{2}{\pi}}$-Lipschitz by Lemma 9.11. \(\square\)

Using this lemma, we estimate
$$
\begin{aligned}
\left|g^{\prime \prime}\left(X^{i}+\frac{Z_{i}}{\sqrt{k}}\right)-g^{\prime \prime}\left(X^{i}\right)\right| & \lesssim\left(1+\left|X^{i}\right|\right) \frac{\left|Z_{i}\right|}{\sqrt{k}}, \\
\left|g^{\prime \prime}\left(X^{i}+\frac{U Z_{i}}{\sqrt{k}}\right)-g^{\prime \prime}\left(X^{i}\right)\right| & \lesssim\left(1+\left|X^{i}\right|\right) \frac{U\left|Z_{i}\right|}{\sqrt{k}} .
\end{aligned}
$$
We therefore obtain
$$
|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]| \lesssim \frac{1}{k^{3 / 2}} \sum_{i=1}^{k} \mathbf{E}\left[\left(1+\left|X^{i}\right|\right)\left(\left|Z_{i}\right|+U\left|Z_{i}\right|^{3}\right)\right]
$$
But as $X^{i}$ and $Z_{i}$ are independent and $\mathbf{E}\left[\left|X^{i}\right|^{2}\right] \leq 1$ and $\mathbf{E}\left[Z_{i}^{2}\right]=1$, we have
$$
\mathbf{E}\left[\left(1+\left|X^{i}\right|\right)\left(\left|Z_{i}\right|+U\left|Z_{i}\right|^{3}\right)\right]=\mathbf{E}\left[1+\left|X^{i}\right|\right] \mathbf{E}\left[\left|Z_{i}\right|+U\left|Z_{i}\right|^{3}\right] \lesssim \mathbf{E}\left[\left|Z_{i}\right|^{3}\right] .
$$
We have therefore shown that
$$
W_{1}\left(\mu_{n}, \gamma\right)=\sup _{f \in \operatorname{Lip}(\mathbb{R})}|\mathbf{E}[f(X)]-\mathbf{E}[f(G)]| \lesssim \frac{1}{k^{3 / 2}} \sum_{i=1}^{k} \mathbf{E}\left[\left|Z_{i}\right|^{3}\right],
$$
and the proof is complete. \(\square\)

It should be emphasized that we applied Stein's method in a very different manner when we proved universality and the Wasserstein central limit theorem, even though both were based on the same "master principle" (Corollary 9.12). These ideas extend in orthogonal directions. As we already discussed, universality arises in many situations that have no particular relation to the Gaussian distribution. On the other hand, Stein's method for Gaussian approximation can be used to prove central limit theorems in complex situations where other methods are not easily applicable, such as in the presence of non-trivial dependence structures or highly nonlinear interactions. We will develop an interesting principle of the latter type in the next section.

\section*{Problems}
9.6 (Uniqueness). We have seen in Example 9.13 that the integration by parts identity uniquely characterizes the Gaussian measure. The aim of this problem is to investigate the significance of this fact from another perspective.
\begin{itemize}
\item[a.] Let $P_{t}$ be the Ornstein-Uhlenbeck semigroup and $\gamma$ be the standard Gaussian measure. Show that $\gamma$ is the unique stationary distribution for $P_{t}$. Hint: use that $P_{t} f \rightarrow \gamma f$ pointwise as $t \rightarrow \infty$.
\item[b.] Argue that $\mu$ is a stationary measure for a Markov semigroup $P_{t}$ with generator $\mathscr{L}$ if and only if $\mathbf{E}_{\mu}[\mathscr{L} f]=0$ for all $f \in \operatorname{Dom}(\mathscr{L})$.
\end{itemize}
Thus the conclusion of Example 9.13 is simply a reformulation of the fact that the Ornstein-Uhlenbeck semigroup has a unique stationary measure.
9.7 (Regularity of the third derivative). Let $f$ be a Lipschitz function. We have shown in Lemma 9.11 that the potential $\mathscr{G} f$ has bounded first and second derivatives. Unfortunately, the integration by parts trick that was used in the proof of Lemma 9.11 does not allow us to obtain any meaningful information on the third derivatives of $\mathscr{G} f$ (why?)

While one cannot expect to control the third derivatives in any dimension, it turns out that the one-dimensional case hase a very special property: we always have $\left\|(\mathscr{G} f)^{\prime \prime \prime}\right\|_{\infty} \leq 4\left\|f^{\prime}\right\|_{\infty}$ for any Lipschitz function $f: \mathbb{R} \rightarrow \mathbb{R}$. This property is much more delicate than the general regularity properties that were developed in Lemma 9.11. Nonetheless, this special one-dimensional property is extremely useful. For example, it would have simplified the proof of Proposition 9.17, and is crucial for extensions of the latter result to dependent situations. The aim of this problem is to develop the relevant estimate.
\begin{itemize}
\item[a.] Let $f: \mathbb{R} \rightarrow \mathbb{R}$ be Lipschitz and $g:=\mathscr{G} f$. Show that
$$
\mathscr{L} g^{\prime}(x)=g^{\prime}(x)-f^{\prime}(x) .
$$
Hint: take inspiration from Lemma 9.19.
\item[b.] Show that the above identity implies that
$$
g^{\prime}(x)-\gamma g^{\prime}=\mathscr{G} h(x), \quad h(x):=f^{\prime}(x)-g^{\prime}(x) .
$$
Hint: what is $\mathscr{G} \mathscr{L} f$ for a Lipschitz function $f$ ?
\item[c.] Show that $\|h-\gamma h\|_{\infty} \leq 2\left\|f^{\prime}\right\|_{\infty}$.
\end{itemize}
In view of what we have just shown, the estimate $\left\|(\mathscr{G} f)^{\prime \prime \prime}\right\|_{\infty} \leq 4\left\|f^{\prime}\right\|_{\infty}$ would follow from the equally interesting estimate $\left\|(\mathscr{G} h)^{\prime \prime}\right\|_{\infty} \leq 2\|h-\gamma h\|_{\infty}$. The remainder of this problem is devoted to establishing the latter inequality.
\begin{itemize}
\item[d.] Show that
$$
(\mathscr{G} h)^{\prime}(x)=e^{x^{2} / 2} \int_{x}^{\infty} e^{-y^{2} / 2}(h(y)-\gamma h) d y
$$
Hint: denote by $\tilde{h}^{\prime}(x)$ the right-hand side in the above expression. First show that $\mathscr{L} \tilde{h}(x)=\gamma h-h$. Now conclude as in part b. that $\mathscr{G} h=\tilde{h}-\gamma \tilde{h}$.
\item[e.] Prove the Mills ratio estimate
$$
\int_{x}^{\infty} e^{-y^{2} / 2} d y \leq \frac{e^{-x^{2} / 2}}{x}, \quad x>0
$$
\item[f.] Conclude that for $x \geq 0$
$$
\left|(\mathscr{G} h)^{\prime \prime}(x)\right|=\left|x(\mathscr{G} h)^{\prime}(x)-h(x)+\gamma h\right| \leq 2\|h-\gamma h\|_{\infty} .
$$
\item[g.] Extend the conclusion to $x \leq 0$. Hint: consider $\mathscr{G} h^{-}$where $h^{-}(x):=h(-x)$.
\end{itemize}
9.8 (Counting triangles in Erdős-Rényi graphs). Let $G \sim G(n, p)$ an Erdős-Rényi graph with $n$ vertices and edge probability $p$. That is, $G=(V, E)$ is a random graph with vertices $V=\{1, \ldots, n\}$, and where each potential edge between two vertices is chosen to be present in the graph independently with probability $p$. We will write $\tilde{X}_{e}=1$ if $e \in E$, and $\tilde{X}_{e}=0$ otherwise.

We are interested in the total number of triangles $\tilde{Z}$ in $G$, that is,
$$
\tilde{Z}:=\sum_{\tau \in T} \prod_{e \in E_{\tau}} \tilde{X}_{e},
$$
where we defined $T:=\{\tau \subseteq V:|\tau|=3\}$ and $E_{\tau}:=\{e \subset \tau:|e|=2\}$.
a. Compute $\mathbf{E}[\tilde{Z}]$ and $\operatorname{Var}[\tilde{Z}]$.

While the edge variables $\tilde{X}_{e}$ are independent, the triangle count $\tilde{Z}$ is a sum of dependent random variables. Nonetheless, $\tilde{Z}$ will typically satisfy a central limit theorem when $n$ is large: the standardized triangle count $Z$ defined by
$$
Z:=\frac{\tilde{Z}-\mathbf{E}[\tilde{Z}]}{\operatorname{Var}[\tilde{Z}]^{1 / 2}}=\sum_{\tau \in T} X_{\tau}, \quad X_{\tau}:=\frac{\prod_{e \in E_{\tau}} \tilde{X}_{e}-p^{3}}{\operatorname{Var}[\tilde{Z}]^{1 / 2}}
$$
is approximately $N(0,1)$ distributed when $n$ is sufficiently large. Stein's method provides us with a powerful method to quantify this approximation as a function of $n$ and $p$. The aim of this problem is to adapt the proof of Proposition 9.17 to obtain a bound on $W_{1}\left(\mu_{n, p}, \gamma\right)$, where $\mu_{n, p}$ denotes the distribution of $Z$ and $\gamma$ is the standard Gaussian measure on $\mathbb{R}$.
b. Let $f: \mathbb{R} \rightarrow \mathbb{R}$ be 1 -Lipschitz and $g:=\mathscr{G} f$. Show that
$$
\left|\mu_{n, p} f-\gamma f\right|=\left|\mathbf{E}\left[g^{\prime \prime}(Z)\right]-\sum_{\tau \in T} \mathbf{E}\left[X_{\tau} g^{\prime}(Z)\right]\right| .
$$
\begin{itemize}
\item[c.] Define
$$
Z^{\tau}:=\sum_{\tau^{\prime} \in T:\left|\tau^{\prime} \cap \tau\right| \leq 1} X_{\tau^{\prime}},
$$
so that $Z^{\tau}$ is independent of $X_{\tau}$. Show that
$$
\mathbf{E}\left[X_{\tau} g^{\prime}(Z)\right]=\mathbf{E}\left[X_{\tau}\left(Z-Z^{\tau}\right) g^{\prime \prime}(Z)\right]+O\left(\mathbf{E}\left[\left|X_{\tau}\right|\left(Z-Z^{\tau}\right)^{2}\right]\right) .
$$
Hint: use the third derivative estimate of Problem 9.7.
\item[d.] Define
$$
\Gamma:=\sum_{\tau \in T} X_{\tau}\left(Z-Z^{\tau}\right) .
$$
Show that $\mathbf{E}[\Gamma]=\mathbf{E}\left[Z^{2}\right]=1$, and conclude that
$$
\left|\mu_{n, p} f-\gamma f\right| \lesssim \sqrt{\operatorname{Var}[\Gamma]}+\sum_{\tau \in T} \mathbf{E}\left[\left|X_{\tau}\right|\left(Z-Z^{\tau}\right)^{2}\right] .
$$
\end{itemize}
\begin{itemize}
\item[e.] Show that
$$
\begin{aligned}
& \operatorname{Var}[\Gamma] \lesssim \frac{n^{3} p^{3}+n^{4} p^{5}+n^{5} p^{7}+n^{6} p^{9}}{\operatorname{Var}[\tilde{Z}]^{2}} \\
& \sum_{\tau \in T} \mathbf{E}\left[\left|X_{\tau}\right|\left(Z-Z^{\tau}\right)^{2}\right] \lesssim \frac{n^{3} p^{3}+n^{4} p^{5}+n^{5} p^{7}}{\operatorname{Var}[\tilde{Z}]^{3 / 2}} .
\end{aligned}
$$
\item[f.] Conclude that if $p \leq \frac{1}{2}$ and $n p \geq 1$, then
$$
W_{1}\left(\mu_{n, p}, \gamma\right) \lesssim \frac{1}{n p} .
$$
In particular, the central limit theorem $\mu_{n, p} \Rightarrow \gamma$ holds as $n p \rightarrow \infty$.
Hint: $\operatorname{Var}[\tilde{Z}] \gtrsim n^{3} p^{3}\left(1+n p^{2}\right.$ ) and $n^{3} p^{3}+n^{4} p^{5}+n^{5} p^{7} \lesssim n^{3} p^{3}\left(1+n p^{2}\right)^{2}$.
\item[g.] Argue that the central limit theorem $\mu_{n, p} \Rightarrow \gamma$ cannot hold if $n p \nrightarrow \infty$.
\end{itemize}
9.9 (The Stein-Chen method). While we have developed Stein's method in the Gaussian setting, it should be clear that the basic principle behind this method is not specific to the Gaussian distribution: one can develop an analogous theory for many other distributions by starting with an appropriate semigroup. As an illustration, we will develop in this problem a classical variant of Stein's method for the Poisson distribution due to Chen.

We denote by $\nu_{\lambda}$ the Poisson distribution on $\mathbb{Z}_{+}$with rate $\lambda>0$. We first construct a Markov semigroup on $\mathbb{Z}_{+}$for which $\nu_{\lambda}$ is stationary. To this end, consider the Markov process $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$with transition rates (cf. Example 2.12)
$$
\begin{aligned}
\mathbf{P}\left[X_{t+\delta}=k+1 \mid X_{t}\right. & =k]=\lambda \delta+o(\delta), \\
\mathbf{P}\left[X_{t+\delta}=k-1 \mid X_{t}\right. & =k]=k \delta+o(\delta), \\
\mathbf{P}\left[X_{t+\delta}=j \mid X_{t}\right. & =k]=o(\delta) \quad \text { for }|j-k|>1 .
\end{aligned}
$$
Denote by $P_{t}$ the associated Markov semigroup and by $\mathscr{L}$ its generator.
\begin{itemize}
\item[a.] Show that $\mathscr{L} f(k)=\lambda \Delta f(k+1)-k \Delta f(k)$, where $\Delta f(k):=f(k)-f(k-1)$.
\item[b.] Show that $\nu_{\lambda}$ is a stationary measure for $P_{t}$. Hint: $\nu_{\lambda}(\mathscr{L} f)=0$.
\end{itemize}
The main challenge in establishing analogues of Stein's method for other distributions is to obtain a suitable replacement for Lemma 9.11. In the present setting, we will accomplish this using an elementary coupling argument.
\begin{itemize}
\item[c.] Let $\left(X_{t}\right)_{t \in \mathbb{R}_{+}}$be a Markov process with semigroup $P_{t}$ started at $X_{0}=k$, and let $T \sim \operatorname{Expon}(1)$ be independent of $X$. Define $Y_{t}=X_{t}+\mathbf{1}_{T>t}$. Show that $\left(Y_{t}\right)_{t \in \mathbb{R}_{+}}$is Markov with the same semigroup $P_{t}$ but started at $Y_{0}=k+1$.
\item[d.] Conclude that $\Delta P_{t} f=e^{-t} P_{t} \Delta f$.
\end{itemize}
\begin{itemize}
\item[e.] For any function $f: \mathbb{Z}_{+} \rightarrow \mathbb{R}$, define
$$
\mathscr{S} f(k):=\int_{0}^{\infty} \Delta P_{t} f(k) d t
$$
Show that $\mathscr{S} f$ is well defined, $\|\mathscr{S} f\|_{\infty} \leq\|\Delta f\|_{\infty}$, and
$$
k \mathscr{S} f(k)-\lambda \mathscr{S} f(k+1)=f(k)-\nu_{\lambda} f .
$$
\item[f.] Conclude that for any $\mathbb{Z}_{+}$-valued random variable $X \sim \mu$, we have
$$
\left\|\mu-\nu_{\lambda}\right\|_{\mathrm{TV}} \leq \sup _{\|g\|_{\infty} \leq 1}|\mathbf{E}[\lambda g(X+1)-X g(X)]| .
$$
\end{itemize}
We now develop a simple application. Let $X_{1}, \ldots, X_{n}$ be independent Bernoulli variables with $\mathbf{P}\left[X_{i}=1\right]=p_{i}$ and $\mathbf{P}\left[X_{i}=0\right]=1-p_{i}$. Define
$$
Z:=\sum_{i=1}^{n} X_{i}, \quad \lambda=\mathbf{E}[Z]=\sum_{i=1}^{n} p_{i},
$$
and denote the distribution of $Z$ by $\mu$.
\begin{itemize}
\item[g.] Show that
$$
\mathbf{E}[\lambda g(Z+1)-Z g(Z)]=\sum_{i=1}^{n} p_{i}^{2} \mathbf{E}\left[g(Z+1)-g(Z) \mid X_{i}=1\right] .
$$
\item[h.] Prove the law of small numbers
$$
\left\|\mu-\nu_{\lambda}\right\|_{\mathrm{TV}} \lesssim \sum_{i=1}^{n} p_{i}^{2} .
$$
In particular, if $\lambda=O(1)$ and $\max _{i} p_{i}=o(1)$, then the distribution of $Z$ converges as $n \rightarrow \infty$ to a Poisson distribution with rate $\lambda$.
\end{itemize}

\subsection*{9.3 A second-order Poincaré inequality}

Stein's method as developed in the previous section provides a "master theorem" for proving both universality statements and quantitative central limit theorems. In the case of universality, we derived a general principle that explains when the distribution of a given function $f\left(X_{1}, \ldots, X_{n}\right)$ of independent random variables is insensitive to the distribution of the underlying variables $X_{i}$ (Theorem 9.2). In contrast, when we applied Stein's method to prove central limit theorems, we used more problem-specific arguments to perform the analysis. To improve both our understanding and the utility of Stein's
method, it will be of significant interest to discover general principles that explain when the distribution of a given function $f\left(X_{1}, \ldots, X_{n}\right)$ of independent random variables is itself close to Gaussian.

We will presently develop such a principle in the special case that $X_{i}$ are themselves standard Gaussian variables. This by no means trivializes the problem, as there is no reason in general why a nonlinear function $f\left(X_{1}, \ldots, X_{n}\right)$ of Gaussian random variables should be Gaussian. The setting where the underlying variables $X_{i}$ are themselves Gaussian is already of significant interest and allows for a particularly clean formulation of a general principle.

Theorem 9.20 (Chatterjee). Let $X_{1}, \ldots, X_{n} \sim N(0,1)$ be i.i.d. standard Gaussian variables. If $f: \mathbb{R}^{n} \rightarrow \mathbb{R}$ satisfies $\mathbf{E}[f(X)]=0, \operatorname{Var}[f(X)]=1$, then
$$
W_{1}(\operatorname{Law}(f(X)), N(0,1)) \lesssim \mathbf{E}\left[\|\nabla f(x)\|^{4}\right]^{1 / 4} \mathbf{E}\left[\left\|\nabla^{2} f(x)\right\|^{4}\right]^{1 / 4} .
$$

This remarkably general nonlinear central limit theorem is reminiscent in appearance of the Poincaré inequality. The Poincaré inequality states that $f(X)$ has bounded variance if $\|\nabla f\|=O(1)$. Theorem 9.20 refines this to a second-order statement: if in addition $\left\|\nabla^{2} f\right\|=o(1)$, then $f(X)$ obeys a central limit theorem. For this reason, Theorem 9.20 is often referred to as a "second-order Poincaré inequality" (as we will see, the proof also has much in common with the Poincaré inequality). The role of the Hessian of $f$ could be viewed as a quantitative measure of nonlinearity: if the Hessian vanishes, then $f$ is a linear function and Theorem 9.20 reduces to the trivial statement that a linear function of independent Gaussian variables is Gaussian.

Proof (Theorem 9.20). We begin by using Corollary 9.12 to estimate
$$
W_{1}(\operatorname{Law}(f(X)), N(0,1)) \leq \sup _{\left|\phi^{\prime \prime}\right| \leq \sqrt{\frac{2}{\pi}}}\left|\mathbf{E}\left[\phi^{\prime \prime}(f(X))-f(X) \phi^{\prime}(f(X))\right]\right|,
$$
that is, we use Stein's method in its one-dimensional form. As usual, we would like to replace $\phi^{\prime}$ by $\phi^{\prime \prime}$ to show that the right-hand side is small. We previously accomplished this by Taylor expansion around a cleverly chosen point. In the present case, however, we will take a different route that exploits the fact that the variables $X_{i}$ are Gaussian. To this end, we begin by noting that
$$
\begin{aligned}
\mathbf{E}\left[f(X) \phi^{\prime}(f(X))\right] & =\mathbf{E}\left[f(X)\left(\phi^{\prime}(f(X))-\mathbf{E}\left[\phi^{\prime}(f(X))\right]\right)\right] \\
& =\operatorname{Cov}\left[f(X), \phi^{\prime}(f(X))\right],
\end{aligned}
$$
where we used that $\mathbf{E}[f(X)]=0$. The main idea behind the proof is the following observation: just as the Poincaré inequality bounds the variance of a function of Gaussian variables by its gradient, we can obtain an expression for the covariance of two functions of Gaussian variables in terms of their gradients (in fact, we already did this in Problem 2.11, but we will give an independent proof presently). As $\nabla \phi^{\prime}(f(X))=\phi^{\prime \prime}(f(X)) \nabla f(X)$, the resulting expression involves $\phi^{\prime \prime}$ only, which is precisely what we aim to accomplish!

Let us now proceed to implement this idea. While we could mimic the proof of the Poincaré inequality to obtain the requisite covariance identity, we can actually use Stein's method to take an easy shortcut.

Lemma 9.21. Let $X_{1}, \ldots, X_{n} \sim N(0,1)$ be i.i.d. standard Gaussian variables. Then we have for any functions $g: \mathbb{R}^{n} \rightarrow \mathbb{R}$ and $h: \mathbb{R}^{n} \rightarrow \mathbb{R}$
$$
\operatorname{Cov}[g(X), h(X)]=\mathbf{E}[\langle\nabla g(X), \nabla \mathscr{G} h(X)\rangle] .
$$
Proof. Let $\gamma$ be the standard Gaussian measure in $\mathbb{R}^{n}$. Then
$$
\operatorname{Cov}_{\gamma}[g, h]=\mathbf{E}_{\gamma}[g(h-\gamma h)]=-\mathbf{E}_{\gamma}[g \mathscr{L} \mathscr{G} h]=\mathcal{E}(g, \mathscr{G} h),
$$
where we used the Poisson equation (Lemma 9.11). Here $\mathscr{L}, \mathcal{E}$ are the generator and Dirichlet form of the $n$-dimensional Ornstein-Uhlenbeck process. \(\square\)

Remark 9.22. The reader should verify that the covariance identity obtained here coincides with the identity obtained from first principles in Problem 2.11.

Using Lemma 9.21, we obtain
$$
\begin{aligned}
\mathbf{E}_{\gamma}\left[\phi^{\prime \prime}(f)-f \phi^{\prime}(f)\right] & =\mathbf{E}_{\gamma}\left[\phi^{\prime \prime}(f)\right]-\operatorname{Cov}_{\gamma}\left[\phi^{\prime}(f), f\right] \\
& =\mathbf{E}_{\gamma}\left[(1-\langle\nabla f, \nabla \mathscr{G} f\rangle) \phi^{\prime \prime}(f)\right]
\end{aligned}
$$
for any function $\phi$, where $\gamma$ is the standard Gaussian measure in $\mathbb{R}^{n}$. On the other hand, for the special case $\phi(x)=x^{2}$ this expression reduces to
$$
\mathbf{E}_{\gamma}[\langle\nabla f, \nabla \mathscr{G} f\rangle]=1,
$$
where we used $\mathbf{E}\left[f(X)^{2}\right]=1$. We can therefore estimate
$$
\begin{aligned}
W_{1}(\operatorname{Law}(f(X)), N(0,1)) & \leq \sqrt{\frac{2}{\pi}} \mathbf{E}_{\gamma}[|1-\langle\nabla f, \nabla \mathscr{G} f\rangle|] \\
& \leq \sqrt{\frac{2}{\pi}} \operatorname{Var}_{\gamma}[\langle\nabla f, \nabla \mathscr{G} f\rangle]^{1 / 2} .
\end{aligned}
$$
To complete the proof, we simply apply the Poincaré inequality to the variance on the right-hand side of this expression. This gives
$$
\begin{aligned}
& W_{1}(\operatorname{Law}(f(X)), N(0,1)) \lesssim \mathbf{E}_{\gamma}\left[\|\nabla\langle\nabla f, \nabla \mathscr{G} f\rangle\|^{2}\right]^{1 / 2} \\
& \left.\quad=\mathbf{E}_{\gamma}\left[\| \nabla^{2} f \nabla \mathscr{G} f+\nabla^{2} \mathscr{G} f \nabla f\right\rangle \|^{2}\right]^{1 / 2} \\
& \quad \leq \mathbf{E}_{\gamma}\left[\left\|\nabla^{2} f\right\|^{4}\right]^{1 / 4} \mathbf{E}_{\gamma}\left[\|\nabla \mathscr{G} f\|^{4}\right]^{1 / 4}+\mathbf{E}_{\gamma}\left[\left\|\nabla^{2} \mathscr{G} f\right\|^{4}\right]^{1 / 4} \mathbf{E}_{\gamma}\left[\|\nabla f\|^{4}\right]^{1 / 4},
\end{aligned}
$$
where we used the triangle inequality and Cauchy-Schwarz. It finally remains to eliminate the potential operator $\mathscr{G}$ from this expression. This is easily done following the proof of Lemma 9.11. Indeed, as
$$
\nabla \mathscr{G} f=\int_{0}^{\infty} e^{-t} P_{t} \nabla f d t
$$
we can estimate
$$
\mathbf{E}_{\gamma}\left[\|\nabla \mathscr{G} f\|^{4}\right] \leq \int_{0}^{\infty} e^{-t} \mathbf{E}_{\gamma}\left[P_{t}\|\nabla f\|^{4}\right] d t=\mathbf{E}_{\gamma}\left[\|\nabla f\|^{4}\right]
$$
using Jensen's inequality and that $\gamma$ is the stationary distribution of the Ornstein-Uhlenbeck semigroup $P_{t}$. Applying the identical argument to $\nabla^{2} \mathscr{G} f$ yields $\mathbf{E}_{\gamma}\left[\left\|\nabla^{2} \mathscr{G} f\right\|^{4}\right] \leq \mathbf{E}_{\gamma}\left[\left\|\nabla^{2} f\right\|^{4}\right]$, which completes the proof. \(\square\)

Remark 9.23. Note that we applied Stein's method in two different ways in the above proof. We first used the one-dimensional form of Stein's method to bound the Wasserstein distance. We subsequently used the $n$-dimensional form of Stein's method to prove Lemma 9.21 and to control $\mathscr{G} f$.

To illustrate the power of Theorem 9.20, we will apply it to obtain a central limit theorem for the eigenvalues of Gaussian Wigner matrices.

Example 9.24 (Central limit theorem for Gaussian Wigner matrices). Let $X$ be an $n \times n$ symmetric matrix whose entries $X_{i j} \sim N(0,1)$ are i.i.d. standard Gaussian random variables for $i \geq j$. That is, $X$ is a Gaussian Wigner matrix. We showed in Theorem 9.4 and Problem 9.5 that
$$
\lim _{n \rightarrow \infty} \frac{1}{n} \sum_{i=1}^{n} h\left(\lambda_{i}(X / \sqrt{n})\right)=\int h(x) \mu_{\mathrm{sc}}(d x)
$$
for all nice functions $h$. This could be interpreted as a sort of law of large numbers for the eigenvalues of Wigner matrices. It is therefore natural to wonder whether the eigenvalues of Wigner matrices also satisfy an analogue of the central limit theorem? It turns out that this is indeed the case despite that the random variables $\lambda_{i}(X / \sqrt{n})$, far from being independent, exhibit a very complicated dependence structure. For simplicity, we will restrict attention to Gaussian Wigner matrices and to functions of the form $h(x)=x^{q}$ for $q \geq 1$ (the proof is easily extended to the case that $h$ is any polynomial).

Proposition 9.25. In the present setting, let
$$
Z:=\sum_{i=1}^{n} \lambda_{i}(X / \sqrt{n})^{q}, \quad \bar{Z}:=\frac{Z-\mathbf{E} Z}{\operatorname{Var}[Z]^{1 / 2}} .
$$
Then there is a universal constant $C(q)$ depending only on $q$ such that
$$
W_{1}(\operatorname{Law}(\bar{Z}), N(0,1)) \leq \frac{C(q)}{n} .
$$

The simplification provided by the choice $h(x)=x^{q}$ is that we can easily express $Z=\operatorname{Tr}\left[(X / \sqrt{n})^{q}\right]$ as a function of the entries of the matrix $X$. As the latter were assumed to be independent Gaussians, we are immediately in the setting of Theorem 9.20. The proof of Proposition 9.25 will follow once we bound the derivatives of the function $f(X):=\left(\operatorname{Tr}\left[(X / \sqrt{n})^{q}\right]-\mathbf{E} Z\right) / \operatorname{Var}[Z]^{1 / 2}$. This is easily accomplished using the tools developed in previous chapters.

Lemma 9.26. There is a constant $C(q)$ depending only on $q$ such that
$$
\mathbf{E}\left[\|\nabla f(X)\|^{4}\right]^{1 / 4} \leq \frac{C(q)}{\operatorname{Var}[Z]^{1 / 2}}, \quad \mathbf{E}\left[\left\|\nabla^{2} f(X)\right\|^{4}\right]^{1 / 4} \leq \frac{C(q)}{n \operatorname{Var}[Z]^{1 / 2}} .
$$
Proof. We first bound the gradient $\mathbf{E}\|\nabla f(X)\|^{4}$. We readily compute
$$
\frac{\partial f(X)}{\partial X_{i j}}=\frac{\operatorname{Tr}\left[q(X / \sqrt{n})^{q-1} E_{i j}\right]}{\sqrt{n} \operatorname{Var}[Z]^{1 / 2}},
$$
where $E_{i j}$ is as defined in the proof of Proposition 9.8. So
$$
\|\nabla f(X)\|^{2}=\frac{q^{2} \operatorname{Tr}\left[(X / \sqrt{n})^{2 q-2}\right]}{n \operatorname{Var}[Z]} \leq \frac{q^{2}\|X / \sqrt{n}\|^{2 q-2}}{\operatorname{Var}[Z]} .
$$
To bound $\mathbf{E}\|\nabla f(X)\|^{4}$, it remains to estimate $\mathbf{E}\|X / \sqrt{n}\|^{4 q-4}$. But a trivial modification of Example 5.10 already shows that $\mathbf{E}\|X\| \lesssim \sqrt{n}$. Moreover, as $\|X-Y\| \leq \operatorname{Tr}\left[(X-Y)^{2}\right]^{1 / 2}=\left[\sum_{i j}\left(X_{i j}-Y_{i j}\right)^{2}\right]^{1 / 2}$, the random variable $\|X\|$ is 1-subgaussian by Gaussian concentration. Therefore
$$
\mathbf{E}\left[\|X\|^{4 q-4}\right]^{1 /(4 q-4)} \leq \mathbf{E}\|X\|+\mathbf{E}\left[(\|X\|-\mathbf{E}\|X\|)^{4 q-4}\right]^{1 /(4 q-4)} \leq \sqrt{n}+K(q)
$$
for a universal constant $K(q)$ that depends only on $q$ (cf. Problem 3.1). This readily gives the claimed bound on the gradient $\mathbf{E}\|\nabla f(X)\|^{4}$.

The Hessian case $\mathbf{E}\left\|\nabla^{2} f(X)\right\|^{4}$ is almost identical. We readily compute
$$
\frac{\partial^{2} f(X)}{\partial X_{i j} \partial X_{k l}}=\sum_{u=0}^{q-2} \frac{\operatorname{Tr}\left[q E_{i j}(X / \sqrt{n})^{u} E_{k l}(X / \sqrt{n})^{q-2-u}\right]}{n \operatorname{Var}[Z]^{1 / 2}} .
$$
Therefore
$$
\left\|\nabla^{2} f(X)\right\|=\sup \sum_{u=0}^{q-2} \frac{\operatorname{Tr}\left[q M(X / \sqrt{n})^{u} N(X / \sqrt{n})^{q-2-u}\right]}{n \operatorname{Var}[Z]^{1 / 2}},
$$
where the supremum is taken over all symmetric matrices $M, N$ with $\operatorname{Tr}\left[M^{2}\right]=$ $\operatorname{Tr}\left[N^{2}\right]=1$. But note that by the matrix Hölder inequality
$$
\operatorname{Tr}\left[M(X / \sqrt{n})^{u} N(X / \sqrt{n})^{q-2-u}\right] \leq\|X / \sqrt{n}\|^{q-2} \operatorname{Tr}\left[M^{2}\right]^{1 / 2} \operatorname{Tr}\left[N^{2}\right]^{1 / 2},
$$
so we have
$$
\left\|\nabla^{2} f(X)\right\| \leq \frac{q(q-1)\|X / \sqrt{n}\|^{q-2}}{n \operatorname{Var}[Z]^{1 / 2}} .
$$
The rest of the proof is identical to the gradient case. \(\square\)

We now readily conclude the proof of Proposition 9.25.
Proof (Proposition 9.25). Combining Theorem 9.20 and Lemma 9.26 yields
$$
W_{1}(\operatorname{Law}(\bar{Z}), N(0,1)) \lesssim \frac{C(q)}{n \operatorname{Var}[Z]} .
$$
It therefore remains to show that $\operatorname{Var}[Z] \geq C^{\prime}(q)$ for a constant $C^{\prime}(q)>0$ that depends only on $q$. To this end, we first write
$$
\begin{aligned}
\operatorname{Var}[Z] & =\operatorname{Var}\left[\frac{1}{n^{q / 2}} \sum_{i_{1}, \ldots, i_{q}=1}^{n} X_{i_{1} i_{2}} X_{i_{2} i_{3}} \cdots X_{i_{q} i_{1}}\right] \\
& =\frac{1}{n^{q}} \sum_{i_{1}, \ldots, i_{q}=1}^{n} \sum_{j_{1}, \ldots, j_{q}=1}^{n} \operatorname{Cov}\left[X_{i_{1} i_{2}} X_{i_{2} i_{3}} \cdots X_{i_{q} i_{1}}, X_{j_{1} j_{2}} X_{j_{2} j_{3}} \cdots X_{j_{q} j_{1}}\right] .
\end{aligned}
$$
We need the following simple lemma.
Lemma 9.27. Let $g_{1}, \ldots, g_{k} \sim N(0,1)$ be independent standard Gaussian random variables, and let $n_{1}, \ldots, n_{k}, m_{1}, \ldots, m_{k} \in \mathbb{Z}_{+}$. Then
$$
\operatorname{Cov}\left[g_{1}^{n_{1}} \cdots g_{k}^{n_{k}}, g_{1}^{m_{1}} \cdots g_{k}^{m_{k}}\right] \geq 0 .
$$
Proof. It suffices to note that
$$
\operatorname{Cov}\left[g_{1}^{n_{1}} \cdots g_{k}^{n_{k}}, g_{1}^{m_{1}} \cdots g_{k}^{m_{k}}\right]=\prod_{i=1}^{n} \mathbf{E}\left[g_{i}^{n_{i}+m_{i}}\right]-\prod_{i=1}^{n} \mathbf{E}\left[g_{i}^{n_{i}}\right] \mathbf{E}\left[g_{i}^{m_{i}}\right],
$$
and $\mathbf{E}\left[g_{i}^{n_{i}}\right] \mathbf{E}\left[g_{i}^{m_{i}}\right] \leq \mathbf{E}\left[g_{i}^{n_{i}+m_{i}}\right]^{\frac{n_{i}}{n_{i}+m_{i}}} \mathbf{E}\left[g_{i}^{n_{i}+m_{i}}\right]^{\frac{m_{i}}{n_{i}+m_{i}}}=\mathbf{E}\left[g_{i}^{n_{i}+m_{i}}\right]$. \(\square\)

In view of this lemma, we can estimate
$$
\operatorname{Var}[Z] \geq \frac{1}{n^{q}} \sum_{i_{1}, \ldots, i_{q}=1}^{n} \operatorname{Var}\left[X_{i_{1} i_{2}} X_{i_{2} i_{3}} \cdots X_{i_{q} i_{1}}\right] \geq \frac{n(n-1) \cdots(n-q+1)}{n^{q}},
$$
where we used that $\operatorname{Var}\left[X_{i_{1} i_{2}} X_{i_{2} i_{3}} \cdots X_{i_{q} i_{1}}\right]=1$ when $i_{k}$ are all distinct. \(\square\)

\section*{Problems}
9.10 (Stein's method and the Gaussian Poincaré inequality). Show that Stein's method provides a very short proof of the Gaussian Poincaré inequality by combining Lemma 9.21 and Cauchy-Schwarz.
9.11 (A simple dependent central limit theorem). Let $X_{1}, \ldots, X_{n} \sim$ $N(0,1)$ be independent standard Gaussian variables, and define
$$
Z:=\frac{1}{\sqrt{n}} \sum_{i=1}^{n} X_{i} X_{i+1}
$$
(we define $X_{n+1}:=X_{1}$ for simplicity). This is a sum of dependent random variables. Nonetheless, it obeys a central limit theorem.
\begin{itemize}
\item[a.] Use Theorem 9.20 to show that
$$
W_{1}(\operatorname{Law}(Z), N(0,1)) \lesssim \frac{1}{\sqrt{n}} .
$$
In particular, the distribution of $Z$ converges to $N(0,1)$ as $n \rightarrow \infty$.
\end{itemize}

Now suppose $Y_{1}, \ldots, Y_{n}$ are arbitrary independent random variables with zero mean, unit variance, and $\mathbf{E}\left[\left|Y_{i}\right|^{3}\right] \leq C$, and define
$$
\tilde{Z}:=\frac{1}{\sqrt{n}} \sum_{i=1}^{n} Y_{i} Y_{i+1} .
$$
\begin{itemize}
\item[b.] Use universality to show that $\tilde{Z}$ converges in distribution to $N(0,1)$.
Hint: show that $|\mathbf{E}[g(\tilde{Z})]-\mathbf{E}[g(Z)]| \rightarrow 0$ as $n \rightarrow \infty$ for any smooth function $g$ with compact support. You will have to prove a slight generalization of Theorem 9.2 that does not require a uniform bound on the third derivative.
\item[c.] Give a direct proof of the quantitative bound
$$
W_{1}(\operatorname{Law}(\tilde{Z}), N(0,1)) \lesssim \frac{1}{\sqrt{n}}
$$
along the lines of Problem 9.8.
\end{itemize}

\section*{Notes}
§9.1. The principle behind Theorem 9.2 was invented by Lindeberg [87] in 1922 in order to give an elementary proof of the central limit theorem. That this method applies almost verbatim to arbitrary nonlinear functions was emphasized by Chatterjee [33] and Mossel, O'Donnell, and Oleszkiewicz [99]. The uniform bound on the third derivatives in Theorem 9.2 is often too crude, and it is useful to work with the exact form of the remainder term in the Taylor expansion; see [99] and [81] for various interesting applications. The proof of Theorem 9.4 given here is a combination of the Gaussian proof in [7] and the universality principle in [33]. A much more sophisticated application of the Lindeberg principle in random matrix theory can be found in [139]. Problem 9.3 is taken from [32], and Problem 9.5 is taken from [18].
§9.2. Stein's method was introduced by Charles Stein [120] in order to prove quantitative central limit theorems for dependent random variables, and was developed in detail in his monograph [121]. The method was originally developed by Stein only in the one-dimensional case on an ad-hoc basis. That this method can be naturally interpreted as a semigroup interpolation scheme was realized by Barbour [11, 12] and Götze [71], making the connection with classical notions of potential and the Poisson equation in Markov process theory
[44]. The semigroup approach provides a systematic method to extend Stein's method to other distributions, which was previously done on a case by case basis. Of course, the use of semigroups to interpolate between distributions appeared much earlier (for example, we already used this idea in Lemma 6.9). Excellent treatments of Stein's method can be found in [39, 102, 111]. Example 9.14 was taken from [36] (a more sophisticated form of the semigroup method plays an important role in the universality problem in random matrix theory [60]). Our treatment of the proof of Proposition 9.17 is taken from [102]. The third derivative bound in Problem 9.7 is due to Stein [121]. Problem 9.8 is taken from [13], while Problem 9.9 has its origin in Chen [38].
§9.3. Theorem 9.20 is due to Chatterjee [35], from whom we have also taken Example 9.24. We followed the presentation in [102]. Unfortunately, the clean and simple statement of Theorem 9.20 does not extend readily to functions of non-Gaussian random variables, but a partial analogue can be found in [34].

\section*{References}
1. Adamczak, R., Wolff, P.: Concentration inequalities for non-Lipschitz functions with bounded derivatives of higher order. Probab. Theory Related Fields 162(3-4), 531-586 (2015)
2. Adler, R.J.: An introduction to continuity, extrema, and related topics for general Gaussian processes. Institute of Mathematical Statistics Lecture Notes-Monograph Series, 12. Institute of Mathematical Statistics, Hayward, CA (1990)
3. Adler, R.J., Taylor, J.E.: Random fields and geometry. Springer Monographs in Mathematics. Springer, New York (2007)
4. Ajtai, M., Komlós, J., Tusnády, G.: On optimal matchings. Combinatorica 4(4), 259-264 (1984)
5. Alon, N., Ben-David, S., Cesa-Bianchi, N., Haussler, D.: Scale-sensitive dimensions, uniform convergence, and learnability. J. ACM 44(4), 615-631 (1997)
6. Alonso-Gutiérrez, D., Bastero, J.: Approaching the Kannan-Lovász-Simonovits and variance conjectures, Lecture Notes in Mathematics, vol. 2131. Springer, Cham (2015)
7. Anderson, G.W., Guionnet, A., Zeitouni, O.: An introduction to random matrices, Cambridge Studies in Advanced Mathematics, vol. 118. Cambridge University Press, Cambridge (2010)
8. Artstein, S., Milman, V., Szarek, S.J.: Duality of metric entropy. Ann. of Math. (2) 159(3), 1313-1328 (2004)
9. Assouad, P.: Densité et dimension. Ann. Inst. Fourier (Grenoble) 33(3), 233-282 (1983)
10. Bakry, D., Gentil, I., Ledoux, M.: Analysis and geometry of Markov diffusion operators, Grundlehren der Mathematischen Wissenschaften, vol. 348. Springer, Cham (2014)
11. Barbour, A.D.: Stein's method and Poisson process convergence. J. Appl. Probab. (Special Vol. 25A), 175-184 (1988). A celebration of applied probability
12. Barbour, A.D.: Stein's method for diffusion approximations. Probab. Theory Related Fields 84(3), 297-322 (1990)
13. Barbour, A.D., Karoński, M., Ruciński, A.: A central limit theorem for decomposable random variables with applications to random graphs. J. Combin. Theory Ser. B 47(2), 125-145 (1989)
\begin{itemize}
\item[14.] Beckner, W.: Inequalities in Fourier analysis. Ann. of Math. (2) 102(1), 159-182 (1975)
\item[15.] Bednorz, W.: A theorem on majorizing measures. Ann. Probab. 34(5), 1771-1781 (2006)
\item[16.] Bednorz, W., Latała, R.: On the suprema of Bernoulli processes. C. R. Math. Acad. Sci. Paris 351(3-4), 131-134 (2013)
\item[17.] Ben-Or, M., Linial, N.: Collective coin flipping, robust voting schemes and minima of banzhaf values. In: Proceedings of the 26th Annual Symposium on Foundations of Computer Science, SFCS '85, pp. 408-416. IEEE Computer Society, Washington, DC, USA (1985)
\item[18.] Benaych-Georges, F., Knowles, A.: Lectures on the local semicircle law for Wigner matrices (2016). Preprint arXiv:1601.04055
\item[19.] Benjamini, I., Kalai, G., Schramm, O.: First passage percolation has sublinear distance variance. Ann. Probab. 31(4), 1970-1978 (2003)
\item[20.] Bobkov, S., Ledoux, M.: Poincaré's inequalities and Talagrand's concentration phenomenon for the exponential distribution. Probab. Theory Related Fields 107(3), 383-400 (1997)
\item[21.] Bobkov, S.G., Götze, F.: Exponential integrability and transportation cost related to logarithmic Sobolev inequalities. J. Funct. Anal. 163(1), 1-28 (1999)
\item[22.] Bobkov, S.G., Tetali, P.: Modified logarithmic Sobolev inequalities in discrete settings. J. Theoret. Probab. 19(2), 289-336 (2006)
\item[23.] Bollobás, B., Thomason, A.: Threshold functions. Combinatorica 7(1), 35-38 (1987)
\item[24.] Bonami, A.: Étude des coefficients de Fourier des fonctions de $L^{p}(G)$. Ann. Inst. Fourier (Grenoble) 20(fasc. 2), 335-402 (1971) (1970)
\item[25.] Boucheron, S., Lugosi, G., Massart, P.: Concentration inequalities. Oxford University Press, Oxford (2013)
\item[26.] Boucheron, S., Thomas, M.: Concentration inequalities for order statistics. Electron. Commun. Probab. 17, no. 51, 12 (2012)
\item[27.] Bourgain, J., Kahn, J., Kalai, G., Katznelson, Y., Linial, N.: The influence of variables in product spaces. Israel J. Math. 77(1-2), 55-64 (1992)
\item[28.] Bousquet, O., Koltchinskii, V., Panchenko, D.: Some local measures of complexity of convex hulls and generalization bounds. In: J. Kivinen, R.H. Sloan (eds.) Computational Learning Theory, Lecture Notes in Computer Science, vol. 2375, pp. 59-73. Springer Berlin Heidelberg (2002)
\item[29.] Bouyrie, R.: On quantitative noise stability and influences for discrete and continuous models (2014). Preprint arXiv:1401.7337
\item[30.] Brazitikos, S., Giannopoulos, A., Valettas, P., Vritsiou, B.H.: Geometry of isotropic convex bodies, Mathematical Surveys and Monographs, vol. 196. American Mathematical Society, Providence, RI (2014)
\item[31.] Chafaï, D.: Entropies, convexity, and functional inequalities: on $\Phi$-entropies and $\Phi$-Sobolev inequalities. J. Math. Kyoto Univ. 44(2), 325-363 (2004)
\item[32.] Chatterjee, S.: A simple invariance theorem (2005). Preprint arXiv:math/0508213
\item[33.] Chatterjee, S.: A generalization of the Lindeberg principle. Ann. Probab. 34(6), 2061-2076 (2006)
\item[34.] Chatterjee, S.: A new method of normal approximation. Ann. Probab. 36(4), 1584-1610 (2008)
\item[35.] Chatterjee, S.: Fluctuations of eigenvalues and second order Poincaré inequalities. Probab. Theory Related Fields 143(1-2), 1-40 (2009)
\end{itemize}
\begin{itemize}
\item[36.] Chatterjee, S.: A short survey of Stein's method (2014). Preprint arXiv:1404.1392
\item[37.] Chatterjee, S.: Superconcentration and related topics. Springer Monographs in Mathematics. Springer, Cham (2014)
\item[38.] Chen, L.H.Y.: Poisson approximation for dependent trials. Ann. Probability 3(3), 534-545 (1975)
\item[39.] Chen, L.H.Y., Goldstein, L., Shao, Q.M.: Normal approximation by Stein's method. Probability and its Applications (New York). Springer, Heidelberg (2011)
\item[40.] Chentsov, N.N.: Weak convergence of stochastic processes whose trajectories have no discontinuities of the second kind and the "heuristic" approach to the Kolmogorov-Smirnov tests. Theor. Probab. Appl. 1, 140-144 (1956)
\item[41.] Cordero-Erausquin, D., Ledoux, M.: Hypercontractive measures, Talagrand's inequality, and influences. In: Geometric aspects of functional analysis, Lecture Notes in Math., vol. 2050, pp. 169-189. Springer, Heidelberg (2012)
\item[42.] Csiszár, I., Körner, J.: Information theory, second edn. Cambridge University Press, Cambridge (2011)
\item[43.] Davies, E.B., Gross, L., Simon, B.: Hypercontractivity: a bibliographic review. In: Ideas and methods in quantum and statistical physics (Oslo, 1988), pp. 370-389. Cambridge Univ. Press, Cambridge (1992)
\item[44.] Dellacherie, C., Meyer, P.A.: Probabilities and potential. C, North-Holland Mathematics Studies, vol. 151. North-Holland Publishing Co., Amsterdam (1988). Potential theory for discrete and continuous semigroups, Translated from the French by J. Norris
\item[45.] Dembo, A.: Information inequalities and concentration of measure. Ann. Probab. 25(2), 927-939 (1997)
\item[46.] Dembo, A., Zeitouni, O.: Large deviations techniques and applications, Stochastic Modelling and Applied Probability, vol. 38. Springer-Verlag, Berlin (2010)
\item[47.] Diaconis, P., Saloff-Coste, L.: Logarithmic Sobolev inequalities for finite Markov chains. Ann. Appl. Probab. 6(3), 695-750 (1996)
\item[48.] Ding, J., Lee, J.R., Peres, Y.: Cover times, blanket times, and majorizing measures. Ann. of Math. (2) 175(3), 1409-1471 (2012)
\item[49.] Djellout, H., Guillin, A., Wu, L.: Transportation cost-information inequalities and applications to random dynamical systems and diffusions. Ann. Probab. 32(3B), 2702-2732 (2004)
\item[50.] Dobrušin, R.L.: Definition of a system of random variables by means of conditional distributions. Teor. Verojatnost. i Primenen. 15, 469-497 (1970)
\item[51.] Dubhashi, D.P., Panconesi, A.: Concentration of measure for the analysis of randomized algorithms. Cambridge University Press, Cambridge (2009)
\item[52.] Dudley, R.M.: The sizes of compact subsets of Hilbert space and continuity of Gaussian processes. J. Functional Analysis 1, 290-330 (1967)
\item[53.] Dudley, R.M.: Sample functions of the Gaussian process. Ann. Probability 1(1), 66-103 (1973)
\item[54.] Dudley, R.M.: Central limit theorems for empirical measures. Ann. Probab. 6(6), 899-929 (1979) (1978)
\item[55.] Dudley, R.M.: Uniform central limit theorems, Cambridge Studies in Advanced Mathematics, vol. 63. Cambridge University Press, Cambridge (1999)
\item[56.] Dudley, R.M.: Real analysis and probability, Cambridge Studies in Advanced Mathematics, vol. 74. Cambridge University Press, Cambridge (2002)
\end{itemize}
\begin{itemize}
\item[57.] Dudley, R.M., Giné, E., Zinn, J.: Uniform and universal Glivenko-Cantelli classes. J. Theoret. Probab. 4(3), 485-510 (1991)
\item[58.] Efron, B., Stein, C.: The jackknife estimate of variance. Ann. Statist. 9(3), 586-596 (1981)
\item[59.] Elton, J.: Sign-embeddings of $l_{1}^{n}$. Trans. Amer. Math. Soc. 279(1), 113-124 (1983)
\item[60.] Erdős, L., Yau, H.T.: Universality of local spectral statistics of random matrices. Bull. Amer. Math. Soc. (N.S.) 49(3), 377-414 (2012)
\item[61.] Falik, D., Samorodnitsky, A.: Edge-isoperimetric inequalities and influences. Combin. Probab. Comput. 16(5), 693-712 (2007)
\item[62.] Fernique, X.: Regularité des trajectoires des fonctions aléatoires gaussiennes. In: École d'Été de Probabilités de Saint-Flour, IV-1974, pp. 1-96. Lecture Notes in Math., Vol. 480. Springer, Berlin (1975)
\item[63.] Friedgut, E.: Boolean functions with low average sensitivity depend on few coordinates. Combinatorica 18(1), 27-35 (1998)
\item[64.] Friedgut, E., Kalai, G.: Every monotone graph property has a sharp threshold. Proc. Amer. Math. Soc. 124(10), 2993-3002 (1996)
\item[65.] Garban, C., Steif, J.E.: Noise sensitivity of Boolean functions and percolation. Institute of Mathematical Statistics Textbooks. Cambridge University Press, New York (2015)
\item[66.] Gärtner, B., Matoušek, J.: Understanding and Using Linear Programming. Universitext. Springer-Verlag, Berlin (2007)
\item[67.] van de Geer, S.: Oracle inequalities and regularization. In: Lectures on empirical processes, EMS Ser. Lect. Math., pp. 191-252. Eur. Math. Soc., Zürich (2007)
\item[68.] van de Geer, S.A.: Applications of empirical process theory, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 6. Cambridge University Press, Cambridge (2000)
\item[69.] Gibbs, J.W.: Elementary Principles in Statistical Mechanics. Charles Scribner's Sons, New York (1902)
\item[70.] Giné, E., Zinn, J.: Some limit theorems for empirical processes. Ann. Probab. 12(4), 929-998 (1984)
\item[71.] Götze, F.: On the rate of convergence in the multivariate CLT. Ann. Probab. 19(2), 724-739 (1991)
\item[72.] Gozlan, N.: A characterization of dimension free concentration in terms of transportation inequalities. Ann. Probab. 37(6), 2480-2498 (2009)
\item[73.] Gross, L.: Logarithmic Sobolev inequalities. Amer. J. Math. 97(4), 1061-1083 (1975)
\item[74.] Guédon, O., Zvavitch, A.: Supremum of a process in terms of trees. In: Geometric aspects of functional analysis, Lecture Notes in Math., vol. 1807, pp. 136-147. Springer, Berlin (2003)
\item[75.] Guionnet, A., Zegarlinski, B.: Lectures on logarithmic Sobolev inequalities. In: Séminaire de Probabilités, XXXVI, Lecture Notes in Math., vol. 1801, pp. 1-134. Springer, Berlin (2003)
\item[76.] van Handel, R.: The universal Glivenko-Cantelli property. Probab. Theory Related Fields 155(3-4), 911-934 (2013)
\item[77.] Kahn, J., Kalai, G., Linial, N.: The influence of variables on boolean functions. In: Proceedings of the 29th Annual Symposium on Foundations of Computer Science, SFCS '88, pp. 68-80. IEEE Computer Society, Washington, DC, USA (1988)
\end{itemize}
\begin{itemize}
\item[78.] Kalai, G., Safra, S.: Threshold phenomena and influence: perspectives from mathematics, computer science, and economics. In: Computational complexity and statistical physics, St. Fe Inst. Stud. Sci. Complex., pp. 25-60. Oxford Univ. Press, New York (2006)
\item[79.] Karatzas, I., Shreve, S.E.: Brownian motion and stochastic calculus, Graduate Texts in Mathematics, vol. 113, second edn. Springer-Verlag, New York (1991)
\item[80.] Kolmogorov, A.N., Tihomirov, V.M.: $\varepsilon$-entropy and $\varepsilon$-capacity of sets in function spaces. Uspehi Mat. Nauk 14(2 (86)), 3-86 (1959)
\item[81.] Korada, S.B., Montanari, A.: Applications of the Lindeberg principle in communications and statistical learning. IEEE Trans. Inform. Theory 57(4), 2440-2450 (2011)
\item[82.] Ledoux, M.: On Talagrand's deviation inequalities for product measures. ESAIM Probab. Statist. 1, 63-87 (electronic) (1995/97)
\item[83.] Ledoux, M.: Isoperimetry and Gaussian analysis. In: Lectures on probability theory and statistics (Saint-Flour, 1994), Lecture Notes in Math., vol. 1648, pp. 165-294. Springer, Berlin (1996)
\item[84.] Ledoux, M.: The concentration of measure phenomenon, Mathematical Surveys and Monographs, vol. 89. American Mathematical Society, Providence, RI (2001)
\item[85.] Ledoux, M., Talagrand, M.: Probability in Banach spaces, Ergebnisse der Mathematik und ihrer Grenzgebiete, vol. 23. Springer-Verlag, Berlin (1991)
\item[86.] Liggett, T.M.: Continuous time Markov processes, Graduate Studies in Mathematics, vol. 113. American Mathematical Society, Providence, RI (2010)
\item[87.] Lindeberg, J.W.: Eine neue Herleitung des Exponentialgesetzes in der Wahrscheinlichkeitsrechnung. Math. Z. 15(1), 211-225 (1922)
\item[88.] Marcus, M.B., Rosen, J.: Markov processes, Gaussian processes, and local times, Cambridge Studies in Advanced Mathematics, vol. 100. Cambridge University Press, Cambridge (2006)
\item[89.] Margulis, G.A.: Probabilistic characteristics of graphs with large connectivity. Problemy Peredači Informacii 10(2), 101-108 (1974)
\item[90.] Marton, K.: Bounding $\bar{d}$-distance by informational divergence: a method to prove measure concentration. Ann. Probab. 24(2), 857-866 (1996)
\item[91.] Marton, K.: A measure concentration inequality for contracting Markov chains. Geom. Funct. Anal. 6(3), 556-571 (1996)
\item[92.] Matoušek, J.: Lectures on discrete geometry, Graduate Texts in Mathematics, vol. 212. Springer-Verlag, New York (2002)
\item[93.] Maurey, B.: Some deviation inequalities. Geom. Funct. Anal. 1(2), 188-197 (1991)
\item[94.] McDiarmid, C.: On the method of bounded differences. In: Surveys in combinatorics, 1989 (Norwich, 1989), London Math. Soc. Lecture Note Ser., vol. 141, pp. 148-188. Cambridge Univ. Press, Cambridge (1989)
\item[95.] Mendel, M., Naor, A.: Ultrametric skeletons. Proc. Natl. Acad. Sci. USA 110(48), 19,256-19,262 (2013)
\item[96.] Mendelson, S., Vershynin, R.: Entropy and the combinatorial dimension. Invent. Math. 152(1), 37-55 (2003)
\item[97.] Mendelson, S., Vershynin, R.: Remarks on the geometry of coordinate projections in $\mathbb{R}^{n}$. Israel J. Math. 140, 203-220 (2004)
\item[98.] Milman, V.D., Schechtman, G.: Asymptotic theory of finite-dimensional normed spaces, Lecture Notes in Mathematics, vol. 1200. Springer-Verlag, Berlin (1986)
\end{itemize}
\begin{itemize}
\item[99.] Mossel, E., O'Donnell, R., Oleszkiewicz, K.: Noise stability of functions with low influences: invariance and optimality. Ann. of Math. (2) 171(1), 295-341 (2010)
\item[100.] Nelson, E.: A quartic interaction in two dimensions. In: Mathematical Theory of Elementary Particles (Proc. Conf., Dedham, Mass., 1965), pp. 69-73. M.I.T. Press, Cambridge, Mass. (1966)
\item[101.] Nelson, E.: The free Markoff field. J. Functional Analysis 12, 211-227 (1973)
\item[102.] Nourdin, I., Peccati, G.: Normal approximations with Malliavin calculus, Cambridge Tracts in Mathematics, vol. 192. Cambridge University Press, Cambridge (2012). From Stein's method to universality
\item[103.] O'Donnell, R.: Analysis of Boolean functions. Cambridge University Press, New York (2014)
\item[104.] Pajor, A.: Sous-espaces $l_{1}^{n}$ des espaces de Banach, Travaux en Cours [Works in Progress], vol. 16. Hermann, Paris (1985)
\item[105.] Panchenko, D.: Symmetrization approach to concentration inequalities for empirical processes. Ann. Probab. 31(4), 2068-2081 (2003)
\item[106.] de la Peña, V.H., Lai, T.L., Shao, Q.M.: Self-normalized processes. Probability and its Applications (New York). Springer-Verlag, Berlin (2009)
\item[107.] Pisier, G.: Some applications of the metric entropy condition to harmonic analysis. In: Banach spaces, harmonic analysis, and probability theory (Storrs, Conn., 1980/1981), Lecture Notes in Math., vol. 995, pp. 123-154. Springer, Berlin (1983)
\item[108.] Pisier, G.: Probabilistic methods in the geometry of Banach spaces. In: Probability and analysis (Varenna, 1985), Lecture Notes in Math., vol. 1206, pp. 167-241. Springer, Berlin (1986)
\item[109.] Pollard, D.: Convergence of stochastic processes. Springer Series in Statistics. Springer-Verlag, New York (1984)
\item[110.] Rosenthal, H.P.: A characterization of Banach spaces containing $l^{1}$. Proc. Nat. Acad. Sci. U.S.A. 71, 2411-2413 (1974)
\item[111.] Ross, N.: Fundamentals of Stein's method. Probab. Surv. 8, 210-293 (2011)
\item[112.] Rossignol, R.: Threshold for monotone symmetric properties through a logarithmic Sobolev inequality. Ann. Probab. 34(5), 1707-1725 (2006)
\item[113.] Rudelson, M., Vershynin, R.: Combinatorics of random processes and sections of convex bodies. Ann. of Math. (2) 164(2), 603-648 (2006)
\item[114.] Russo, L.: An approximate zero-one law. Z. Wahrsch. Verw. Gebiete 61(1), 129-139 (1982)
\item[115.] Saloff-Coste, L.: Lectures on finite Markov chains. In: Lectures on probability theory and statistics (Saint-Flour, 1996), Lecture Notes in Math., vol. 1665, pp. 301-413. Springer, Berlin (1997)
\item[116.] Samson, P.M.: Concentration of measure inequalities for Markov chains and $\Phi$-mixing processes. Ann. Probab. 28(1), 416-461 (2000)
\item[117.] Sauer, N.: On the density of families of sets. J. Combinatorial Theory Ser. A 13, 145-147 (1972)
\item[118.] Slepian, D.: The one-sided barrier problem for Gaussian noise. Bell System Tech. J. 41, 463-501 (1962)
\item[119.] Steele, J.M.: Empirical discrepancies and subadditive processes. Ann. Probability 6(1), 118-127 (1978)
\item[120.] Stein, C.: A bound for the error in the normal approximation to the distribution of a sum of dependent random variables. In: Proceedings of the Sixth
\end{itemize}

Berkeley Symposium on Mathematical Statistics and Probability (Univ. California, Berkeley, Calif., 1970/1971), Vol. II: Probability theory, pp. 583-602. Univ. California Press, Berkeley, Calif. (1972)
121. Stein, C.: Approximate computation of expectations. Institute of Mathematical Statistics Lecture Notes-Monograph Series, 7. Institute of Mathematical Statistics, Hayward, CA (1986)
122. Stroock, D.W.: An introduction to the theory of large deviations. Universitext. Springer-Verlag, New York (1984)
123. Talagrand, M.: Regularity of Gaussian processes. Acta Math. 159(1-2), 99-149 (1987)
124. Talagrand, M.: An isoperimetric theorem on the cube and the Kintchine-Kahane inequalities. Proc. Amer. Math. Soc. 104(3), 905-909 (1988)
125. Talagrand, M.: A simple proof of the majorizing measure theorem. Geom. Funct. Anal. 2(1), 118-125 (1992)
126. Talagrand, M.: Constructions of majorizing measures, Bernoulli processes and cotype. Geom. Funct. Anal. 4(6), 660-717 (1994)
127. Talagrand, M.: On Russo's approximate zero-one law. Ann. Probab. 22(3), 1576-1587 (1994)
128. Talagrand, M.: The supremum of some canonical processes. Amer. J. Math. 116(2), 283-325 (1994)
129. Talagrand, M.: Concentration of measure and isoperimetric inequalities in product spaces. Inst. Hautes Études Sci. Publ. Math. 81, 73-205 (1995)
130. Talagrand, M.: Applying a theorem of Fernique. Ann. Inst. H. Poincaré Probab. Statist. 32(6), 779-799 (1996)
131. Talagrand, M.: The Glivenko-Cantelli problem, ten years later. J. Theoret. Probab. 9(2), 371-384 (1996)
132. Talagrand, M.: Majorizing measures: the generic chaining. Ann. Probab. 24(3), 1049-1103 (1996)
133. Talagrand, M.: A new look at independence. Ann. Probab. 24(1), 1-34 (1996)
134. Talagrand, M.: Transportation cost for Gaussian and other product measures. Geom. Funct. Anal. 6(3), 587-600 (1996)
135. Talagrand, M.: Majorizing measures without measures. Ann. Probab. 29(1), 411-417 (2001)
136. Talagrand, M.: Vapnik-Chervonenkis type conditions and uniform Donsker classes of functions. Ann. Probab. 31(3), 1565-1582 (2003)
137. Talagrand, M.: The generic chaining. Springer Monographs in Mathematics. Springer-Verlag, Berlin (2005)
138. Talagrand, M.: Upper and lower bounds for stochastic processes, Ergebnisse der Mathematik und ihrer Grenzgebiete, vol. 60. Springer, Heidelberg (2014)
139. Tao, T., Vu, V.: Random matrices: universality of local eigenvalue statistics. Acta Math. 206(1), 127-204 (2011)
140. Tsirelson, B.S., Ibragimov, I.A., Sudakov, V.N.: Norms of Gaussian sample functions. In: Proceedings of the Third Japan-USSR Symposium on Probability Theory (Tashkent, 1975), pp. 20-41. Lecture Notes in Math., Vol. 550. Springer, Berlin (1976)
141. van der Vaart, A.W., Wellner, J.A.: Weak convergence and empirical processes. Springer Series in Statistics. Springer-Verlag, New York (1996)
142. Vapnik, V.N., Červonenkis, A.J.: The uniform convergence of frequencies of the appearance of events to their probabilities. Teor. Verojatnost. i Primenen. 16, 264-279 (1971)
\begin{itemize}
\item[143.] Vapnik, V.N., Chervonenkis, A.Y.: Necessary and sufficient conditions for the uniform convergence of empirical means to their true values. Teor. Veroyatnost. i Primenen. 26(3), 543-563 (1981)
\item[144.] Varopoulos, N.T.: Hardy-Littlewood theory for semigroups. J. Funct. Anal. 63(2), 240-260 (1985)
\item[145.] Vershik, A.M.: Long history of the Monge-Kantorovich transportation problem. Math. Intelligencer 35(4), 1-9 (2013)
\item[146.] Vershynin, R.: Introduction to the non-asymptotic analysis of random matrices. In: Compressed sensing, pp. 210-268. Cambridge Univ. Press, Cambridge (2012)
\item[147.] Vershynin, R.: High-dimensional probability (2016). http://www-personal.umich.edu/~romanv/papers/HDP-book/HDP-book.html
\item[148.] Viens, F.G., Vizcarra, A.B.: Supremum concentration inequality and modulus of continuity for sub- $n$th chaos processes. J. Funct. Anal. 248(1), 1-26 (2007)
\item[149.] Villani, C.: Topics in optimal transportation, Graduate Studies in Mathematics, vol. 58. American Mathematical Society, Providence, RI (2003)
\item[150.] Villani, C.: Optimal transport, Grundlehren der Mathematischen Wissenschaften, vol. 338. Springer-Verlag, Berlin (2009)
\item[151.] Wu, L.: Poincaré and transportation inequalities for Gibbs measures under the Dobrushin uniqueness condition. Ann. Probab. 34(5), 1960-1989 (2006)
\end{itemize}