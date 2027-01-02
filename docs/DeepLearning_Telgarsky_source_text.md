\section*{Deep learning theory lecture notes}

Matus Telgarsky mjt@illinois.edu
2021-10-27 v0.0-e7150f2d (alpha)

\section*{Contents}
Preface ..... 3
Basic setup: feedforward networks and test error decomposition ..... 4
Highlights ..... 6
Missing topics and references ..... 6
Acknowledgements ..... 7
1 Approximation: preface ..... 7
1.1 Omitted topics ..... 8
2 Classical approximations and "universal approximation" ..... 8
2.1 Elementary folklore constructions ..... 9
2.2 Universal approximation with a single hidden layer ..... 12
3 Infinite-width Fourier representations and the Barron norm ..... 14
3.1 Infinite-width univariate approximations ..... 15
3.2 Barron's construction for infinite-width multivariate approximation ..... 15
3.3 Sampling from infinite width networks ..... 19
4 Approximation near initialization and the Neural Tangent Kernel ..... 23
4.1 Basic setup: Taylor expansion of shallow networks ..... 23
4.2 Networks near initialization are almost linear ..... 26
4.3 Properties of the kernel at initialization ..... 30
5 Benefits of depth ..... 33
5.1 The humble $\Delta$ mapping. ..... 34
5.2 Separating shallow and deep networks ..... 35
5.3 Approximating $x^{2}$ ..... 39
5.4 Sobolev balls ..... 42
6 Optimization: preface ..... 47
6.1 Omitted topics ..... 48
7 Semi-classical convex optimization ..... 49
7.1 Smooth objectives in ML ..... 49
7.1.1 Convergence to stationary points ..... 50
7.1.2 Convergence rate for smooth \& convex ..... 53
7.2 Strong convexity ..... 56
7.2.1 Rates when strongly convex and smooth ..... 57
7.3 Stochastic gradients ..... 59
8 Two NTK-based optimization proofs near initializatikon ..... 63
8.1 Strong convexity style NTK optimization proof ..... 63
8.2 Smoothness-based proof ..... 71
9 Nonsmoothness, Clarke differentials, and positive homogeneity ..... 71
9.1 Positive homogeneity ..... 72
9.2 Positive homogeneity and the Clarke differential ..... 73
9.3 Norm preservation ..... 75
9.4 Smoothness inequality adapted to ReLU ..... 76
10 Margin maximization and implicit bias ..... 77
10.1 Separability and margin maximization ..... 78
10.2 Gradient flow maximizes margins of linear predictors ..... 80
10.3 Smoothed margins are nondecreasing for homogeneous functions ..... 83
11 Generalization: preface ..... 85
11.1 Omitted topics ..... 85
12 Concentration of measure ..... 86
12.1 sub-Gaussian random variables and Chernoff's bounding technique ..... 86
12.2 Hoeffding's inequality and the need for uniform deviations ..... 88
13 Rademacher complexity ..... 89
13.1 Generalization without concentration; symmetrization ..... 92
13.1.1 Symmetrization with a ghost sample ..... 92
13.1.2 Symmetrization with random signs ..... 93
13.2 Generalization with concentration ..... 94
13.3 Example: basic logistic regression generalization analysis ..... 95
13.4 Margin bounds ..... 97
13.5 Finite class bounds ..... 98
13.6 Weaknesses of Rademacher complexity ..... 99
14 Two Rademacher complexity proofs for deep networks ..... 99
14.1 First "layer peeling" proof: ( $1, \infty$ ) norm ..... 99
14.2 Second "layer peeling" proof: Frobenius norm ..... 102
15 Covering numbers ..... 105
15.1 Basic Rademacher-covering relationship ..... 105
15.2 Second Rademacher-covering relationship: Dudley's entropy integral ..... 106
16 Two deep network covering number bounds ..... 109
16.1 First covering number bound: Lipschitz functions ..... 109
16.2 "Spectrally-normalized" covering number bound ..... 110
17 VC dimension ..... 113
17.1 VC dimension of linear predictors ..... 115
17.2 VC dimension of threshold networks ..... 117
17.3 VC dimension of ReLU networks ..... 118
References ..... 120
Preface
Philosophy of these notes. Two key ideas determined what has been included so far.
1. I aim to provide simplified proofs over what appears in the literature, ideally reducing difficult things to something that fits in a single lecture.
2. I have primarily focused on a classical perspective of achieving a low test error for binary classification with IID data via standard (typically ReLU) feedforward networks.
Organization. Following the second point above, the classical view decomposes the test error into three parts.
1. Approximation (starts in section 1): given a classification problem, there exists a deep network which achieves low error over the distribution.
2. Optimization (starts in section 6): given a finite training set for a classification problem, there exist algorithms to find predictors with low training error and low complexity.
3. Generalization (starts in section 11): the gap between training and testing error is small for low complexity networks.
Remark 0.1 (weaknesses of this "classical" approach)
\begin{itemize}
\begin{itemize}
\item[-] Recent influential work suggests that the classical perspective is hopelessly loose, and has poor explanatory power (Neyshabur, Tomioka, and Srebro 2014; Zhang et al. 2017). Follow-ups highlight this looseness and its lack of correlation with good test error performance (Dziugaite and Roy 2017), and even suggest the basic approach is flawed (Nagarajan and Kolter 2019); please see section 11.1 for further discussion and references.
\item[-] The reasons for keeping with this approach here are as follows:
\item[1.] It appears that all of these negative results consider the consequences of worst-case behavior in one of these three terms on the other two. Here instead we study how they inter-connect in a favorable way. A common them is how they all work together with low complexity models on reasonable data.
\item[2.] Even if the preceding point is overly optimistic at times, this decomposition still gives us a way to organize and categorize much of what is known in the field, and secondly these ideas will always be useful at least as tools in a broader picture.
\end{itemize}
\end{itemize}
Formatting.
\begin{itemize}
\item[-] These notes use pandoc markdown with various extensions. A current html version is always at https://mjt.cs.illinois.edu/dlt/, and a current pdf version is always at https: //mjt.cs.illinois.edu/dlt/index.pdf.
\item[-] Owing to my unfamiliarity with pandoc, there are still various formatting bugs.
\item[-] [ mjt®: Various todo notes are marked throughout the text like this.]
\end{itemize}

Feedback. I'm very eager to hear any and all feedback!
How to cite. Please consider using a format which makes the version clear:
```
@misc{mjt_dlt,
    author = {Matus Telgarsky},
    title = {Deep learning theory lecture notes},
howpublished = {\url{https://mjt.cs.illinois.edu/dlt/}},
    year = {2021},
    note = {Version: 2021-10-27 v0.0-e7150f2d (alpha)},
}
```


\section*{Basic setup: feedforward networks and test error decomposition}

In his section we outline our basic setup, which can be summarized as follows:
\begin{itemize}
\item[1.] We consider standard shallow and deep feedforward networks.
\item[2.] We study mainly binary classification in the supervised learning setup.
\item[3.] As above, we study an error decomposition into three parts.
\end{itemize}

Although this means we exclude many settings, as discussed above, much of the work in other settings uses tools from this most standard one.

Basic shallow network. Consider the mapping
$$
x \mapsto \sum_{j=1}^{m} a_{j} \sigma\left(w_{j}^{\top} x+b_{j}\right) .
$$
\begin{itemize}
\item[-] $\sigma$ is the nonlinearity/activation/transfer. Typical choices: ReLU $z \mapsto \max \{0, z\}$, sigmoid $z \mapsto \frac{1}{1+\exp (-z)}$.
\item[-] $\left(\left(a_{j}, w_{j}, b_{j}\right)\right)_{j=1}^{m}$ are trainable parameters; varying them defines the function class. Sometimes in this shallow setting we freeze $\left(a_{j}\right)_{j=1}^{m}$, which gives a simple model that is still difficult to analyze (e.g., nonconvex).
\item[-] We can think of this as a directed graph of width $m$ : we have a hidden layer of $m$ nodes, where the $j$ th computes $x \mapsto \sigma\left(w_{j}^{\top} x+b_{j}\right)$.
\item[-] Define weight matrix $W \in \mathbb{R}^{m \times d}$ and bias vector $v \in \mathbb{R}^{m}$ as $W_{j:}=w_{j}^{\top}$ and $v_{j}:=b_{j}$. The first layer computes $h:=\sigma(W x+b) \in \mathbb{R}^{m}$ ( $\sigma$ applied coordinate-wise), the second computes $h \mapsto a^{\top} h$.
\end{itemize}

Basic deep network. Extending the matrix notation, given parameters $w=\left(W_{1}, b_{1}, \ldots, W_{L}, b_{L}\right)$,
$$
\begin{equation*}
f(x ; w):=\sigma_{L}\left(W_{L} \sigma_{L-1}\left(\cdots W_{2} \sigma_{1}\left(W_{1} x+b_{1}\right)+b_{2} \cdots\right)+b_{L}\right) . \tag{1}
\end{equation*}
$$
\begin{itemize}
\item[-] $\sigma_{j}$ is now a multivariate mapping; in addition to coordinate-wise ReLU and sigmoid, we can do softmax $z^{\prime} \propto \exp (z)$, max-pooling (a few coordinates of input replaced with their maximum), attention layers, and many others.
\item[-] We can replace $x \mapsto W x+b$ with some compact representation while still preservering linearity, e.g., the standard implementation of a convolution layer. [ mjt : Maybe I will add the explicit formalisms somewhere?].
\end{itemize}
\begin{itemize}
\item[-] Often biases $\left(b_{1}, \ldots, b_{L}\right)$ are dropped; the handling of these biases can change many elements of the story.
\item[-] Typically $\sigma_{L}$ is identity, so we refer to $L$ as the number of affine layers, and $L-1$ the number of activation or hidden layers.
\item[-] Width now means the maximum output dimension of each activation. (For technical reasons, sometimes need to also take max or input dimension, or treat inputs as a fake layer.)
\item[-] Once again we can describe the computation via an acyclic graph. Classically, the activations were univariate mappings applied coordinate-wise, and single rows of the weight matrix were composed with univariate activations to give a node. Now, however, activations are often multivariate (and in particular can not be written as identical univariate mappins, applied coordinate-wise), and for computation reasons we prefer not to break the matrices into vectors, giving a more general graph with each matrix and activation as its own node.
\end{itemize}

Basic supervised learning setup; test error decomposition.
\begin{itemize}
\item[-] Given pairs $\left(\left(x_{i}, y_{i}\right)\right)_{i=1}^{n}$ (training set), our job is to produce a mapping $x \mapsto y$ which performs well on future examples.
\item[-] If there is no relationship between past and future data, we can't hope for much.
\item[-] The standard classical learning assumption is that both the training set, and future data, are drawn IID from some distribution on $(x, y)$.
\item[-] This IID assumption is not practical: it is not satisfied by real data. Even so, the analysis and algorithms here have many elements that carry over to more practical settings.
\end{itemize}

How do we define "performs well on future examples?"
\begin{itemize}
\item[-] Given one $(x, y)$ and a prediction $\hat{y}=f(x)$, we suffer a loss $\ell(\hat{y}, y)$, e.g., logistic $\ln (1+\exp (-\hat{y} y))$, or squared $(\hat{y}-y)^{2} / 2$.
\item[-] On a training set, we suffer empirical risk $\widehat{\mathcal{R}}(f)=\frac{1}{n} \sum_{i} \ell\left(f\left(x_{i}\right), y_{i}\right)$.
\item[-] For future (random!) data, we consider (population) risk $\mathcal{R}(f)=\mathbb{E} \ell(f(x), y)=$ $\int \ell(f(x), y) \mathrm{d} \mu(x, y)$.
\end{itemize}
"Performs well on future examples" becomes "minimize $\mathcal{R}(f)$." We can decompose $\mathcal{R}(f)$ into three separate concerns: given a training algorithm's choice $\hat{f}$ in some class of functions/predictors $\mathcal{F}$, as well as some reference solution $\bar{f} \in \mathcal{F}$,
$$
\begin{array}{rlr}
\mathcal{R}(\hat{f})= & \mathcal{R}(\hat{f})-\widehat{\mathcal{R}}(\hat{f}) & \text { (generalization) } \\
& +\widehat{\mathcal{R}}(\hat{f})-\widehat{\mathcal{R}}(\bar{f}) & \text { (optimization) } \\
& +\widehat{\mathcal{R}}(\bar{f})-\mathcal{R}(\bar{f}) & \text { (concentration/generalization) } \\
& +\mathcal{R}(\bar{f}) . & \text { (approximation) }
\end{array}
$$
These notes are organized are organized into separately considering these three terms (treating "generalization" and "concentration/generalization" together).

Remark 0.2 (sensitivity to complexity) As discussed, we aim to circumvent the aforementioned pitfalls by working with notions of low complexity model which work well with all three parts. There is still very little understanding of the right way to measure complexity, however here are some informal comments.
\begin{itemize}
\begin{itemize}
\item[-] First suppose there exists a low complexity $\bar{f} \in \mathcal{F}$ so that the approximation term $\mathcal{R}(\bar{f})$ is small. Since the complexity is low, then the concentration/generalization term $\widehat{\mathcal{R}}(\bar{f})-\mathcal{R}(\bar{f})$ is small.
\item[-] Since $\bar{f}$ has low complexity, then hopefully we can find $\hat{f}$ with not much larger complexity via an algorithm that balances the optimization term $\widehat{\mathcal{R}}(\hat{f})-\widehat{\mathcal{R}}(\bar{f})$ with the complexity of $\hat{f}$; if $\hat{f}$ has low complexity, then the generalization term $\mathcal{R}(\hat{f})-\widehat{\mathcal{R}}(\hat{f})$ will be small.
\end{itemize}
\end{itemize}

Remark 0.3 The two-argument form $\ell(\hat{y}, y)$ is versatile. We will most often consider binary classification $y \in\{ \pm 1\}$, where we always use the product $\hat{y} y$, even for the squared loss:
$$
[\hat{y}-y]^{2}=[y(y \hat{y}-1)]^{2}=(y \hat{y}-1)^{2} .
$$
This also means binary classification networks have output dimension one, not two.

\section*{Highlights}

Here are a few of the shortened and/or extended proofs in these notes.
\begin{itemize}
\item[1.] Approximation.
\begin{itemize}
\item[-] (Section 2.2) Succinct universal approximation via Stone-Weierstrass.
\item[-] (Section 3) Succinct Barron's theorem (Fourier representation), with an explicit infinite width form.
\item[-] (Section 5) Shorter depth separation proof.
\end{itemize}
\item[2.] Optimization.
\begin{itemize}
\item[-] (Section 8.1) Short re-proof of gradient flow convergence in the shallow NTK regime, due to (Chizat and Bach 2019).
\item[-] (Section 10.3) Short proof that smooth margins are non-decreasing for homogeneous networks; originally due to (Lyu and Li 2019), this short proof is due to (Ji 2020).
\end{itemize}
\item[3.] Generalization.
\begin{itemize}
\item[-] (Section 16.2) Shortened "spectrally-normalized bound" proof (P. Bartlett, Foster, and Telgarsky 2017).
\item[-] (Section 17.3) Shortened ReLU network VC dimension proof.
\end{itemize}
\end{itemize}

\section*{Missing topics and references}

Due to the above philosophy, many topics are currently omitted. Over time I hope to fill the gaps.
Here are some big omissions, hopefully resolved soon:
\begin{itemize}
\item[-] Architectures:
\begin{itemize}
\item[-] Non-feedforward, e.g., recurrent (Siegelmann and Sontag 1994).
\item[-] Specific feedforward architecture choices like convolutional layers and skip connections.
\end{itemize}
\end{itemize}
\begin{itemize}
\begin{itemize}
\item[-] Continuous depth, for instance various neural ODE frameworks (R. T. Q. Chen et al. 2018; Tzen and Raginsky 2019).
\end{itemize}
\item[-] Other learning paradigms:
\begin{itemize}
\item[-] Data augmentation, self-training, and distribution shift.
\item[-] Unsupervised learning (e.g., GANs), Adversarial ML, RL.
\end{itemize}
\end{itemize}
Further omitted topics, in a bit more detail, are discussed separately for approximation (section 1.1), optimization (section 6.1), and generalization (section 11.1).

\section*{Acknowledgements}

Thanks to Ziwei Ji for extensive comments, discussion, and the proof of Theorem 10.3; thanks to Daniel Hsu for extensive comments and discussion; thanks to Francesco Orabona for detailed comments spanning many sections; thanks to Ohad Shamir for extensive comments on many topics; thanks to Karolina Dziugaite and Dan Roy for extensive comments on the generalization material; thanks to Thien Nguyen for extensive and detailed comments and corrections on many sections. Further thanks to Nadav Cohen, Quanquan Gu, Suriya Gunasekar, Frederic Koehler, Justin Li, Akshayaa Magesh, Maxim Raginsky, David Rolnick, Kartik Sreenivasan, Matthieu Terris, and Alex Wozniakowski for various comments and feedback.

\section*{1 Approximation: preface}

As above, we wish to ensure that our predictors $\mathcal{F}$ (e.g., networks of a certain architecture) have some element $\bar{f} \in \mathcal{F}$ which simultaneously has small $\mathcal{R}(f)$ and small complexity; we can re-interpret our notation and suppose $\mathcal{F}$ already is some constrained class of low-complexity predictors, and aim to make $\inf _{f \in \mathcal{F}} \mathcal{R}(f)$ small.

What is $\mathcal{F}$ ? In keeping with the earlier theme, it should be some convenient notion of "low complexity model"; but what is that?
\begin{itemize}
\item[1.] Models reached by gradient descent. Since standard training methods are variants of simple first-order methods, it seems this might be a convenient candidate for $\mathcal{F}$ which is tight with practice. Unfortunately, firstly we only have understanding of these models very close to initialization and very late in training, whereas practice seems to lie somewhere between. Secondly, we can't just make this our definition as it breaks things in the standard approach to generalization.
\item[2.] Models of low norm, where norm is typically measured layer-wise, and also typically the "origin" is initialization. This is the current most common setup, though it doesn't seem to be able to capture the behavior of gradient descent that well, except perhaps when very close to initialization.
\item[3.] All models of some fixed architecture, meaning the weights can be arbitrary. This is the classical setup, and we'll cover it here, but it can often seem loose or insensitive to data, and was a key part of the criticisms against the general learning-theoretic approach (Zhang et al. 2017). The math is still illuminating and still key parts can be used as tools in a more sensitive analysis, e.g., by compressing a model and then applying one of these results.
\end{itemize}

The standard classical setup ("all models of some fixed architecture") is often stated with a goal of competing with all continuous functions:
$$
\inf _{f \in \mathcal{F}} \mathcal{R}(f) \quad \text { vs. } \quad \inf _{g \text { continuous }} \mathcal{R}(g) .
$$
E.g.,
$$
\sup _{g \text { cont. }} \inf _{f \in \mathcal{F}} \mathcal{R}(f)-\mathcal{R}(g) .
$$
To simplify further, if $\ell$ is $\rho$-Lipschitz (and still $y= \pm 1$ ),
$$
\begin{aligned}
& \mathcal{R}(f)-\mathcal{R}(g)=\int(\ell(y f(x))-\ell(y g(x))) \mathrm{d} \mu(x, y) \\
& \leq \int \rho|y f(x)-y g(x)| \mathrm{d} \mu(x, y)=\rho \int|f(x)-g(x)| \mathrm{d} \mu(x, y),
\end{aligned}
$$
and in particular we have reduced the approximation question to one about studying $\|f-g\|$ with function space norms.

Remark 1.1 (Is this too strenuous?) Most of the classical work uses the uniform norm: $\|f-g\|_{\mathrm{u}}=\sup _{x \in S}|f(x)-g(x)|$ where $S$ is some compact set, and compares against continuous functions. Unfortunately, already if the target is Lipschitz continuous, this means our function class needs complexity which scales exponentially with dimension (Luxburg and Bousquet 2004): this highlights the need for more refined target functions and approximation measures.
(Lower bounds.) The uniform norm has certain nice properties for proving upper bounds, but is it meaningful for a lower bound? Functions can be well-separated in uniform norm even if they are mostly the same: they just need one point of large difference. For this reason, $L_{1}$ norms, for instance $\int_{[0,1]^{d}}|f(x)-g(x)| \mathrm{d} x$ are prefered for lower bounds.

Remark 1.2 While norms have received much recent attention as a way to measure complexity, this idea is quite classical. For instance, a resurgence of interest in the 1990s led to the proof of many deep network VC dimension bounds, however very quickly it was highlighted (and proved) in (P. L. Bartlett 1996) that one has situations where the architecture (and connection cardinality) stays fixed (along with the VC dimension), yet the norms (and generalization properties) vary.

\subsection*{1.1 Omitted topics}
\begin{itemize}
\item[-] Full proofs for sobolev space approximation (Yarotsky 2016; Schmidt-Hieber 2017). [ mjt : Planning to add in Fall 2021!!!]
\item[-] Approximation of distributions and other settings.
\item[-] Approximation power of low-norm functions.
\end{itemize}

\section*{2 Classical approximations and "universal approximation"}

We start with two types of standard approximation results, in the "classical" regime where we only care about the number of nodes and not the magnitude of the weights, and also the worst-case goal of competing with an arbitrary continuous function using some function space norm.
\begin{itemize}
\item[1.] Elementary folklore results: univariate approximation with one hidden layer, and multivariate approximation with two hidden layers, just by stacking bricks. Latter use $L_{1}$ metric, which is disappointing.
\item[2.] Celebrated "universal approximation" result: fitting continuous functions over compact sets in uniform norm with a single hidden layer (Hornik, Stinchcombe, and White 1989).
\end{itemize}
There are weaknesses in these results (e.g., curse of dimension), and thus they are far from the practical picture. Still, they are very interesting and influential.

\subsection*{2.1 Elementary folklore constructions}

We can handle the univariate case by gridding the line and taking steps appropriately.
Proposition 2.1 Suppose $g: \mathbb{R} \rightarrow \mathbb{R}$ is $\rho$-Lipschitz. For any $\epsilon>0$, there exists a 2 -layer network $f$ with $\left\lceil\frac{\rho}{\epsilon}\right\rceil$ threshold nodes $z \mapsto \mathbf{1}[z \geq 0]$ so that $\sup _{x \in[0,1]}|f(x)-g(x)| \leq \epsilon$.

Proof. Define $m:=\left\lceil\frac{\rho}{\epsilon}\right\rceil$, and for and $b_{i}:=i \epsilon / \rho$ for $i \in\{0, \ldots, m-1\}$, and
$$
a_{0}=g(0), \quad a_{i}=g\left(b_{i}\right)-g\left(b_{i-1}\right),
$$
and lastly define $f(x):=\sum_{i=0}^{m-1} a_{i} \mathbf{1}\left[x_{i} \geq b_{i}\right]$. Then for any $x \in[0,1]$, letting $k$ be the largest index so that $b_{k} \leq x$, then $f$ is constant along $\left[b_{k}, x\right]$, and
$$
\begin{aligned}
|g(x)-f(x)| & \leq\left|g(x)-g\left(b_{k}\right)\right|+\left|g\left(b_{k}\right)-f\left(b_{k}\right)\right|+\left|f\left(b_{k}\right)-f(x)\right| \\
& \leq \rho\left|x-b_{k}\right|+\left|g\left(b_{k}\right)-\sum_{i=0}^{k} a_{i}\right|+0 \\
& \leq \rho(\epsilon / \rho)+\left|g\left(b_{k}\right)-g\left(b_{0}\right)-\sum_{i=1}^{k}\left(g\left(b_{i}\right)-g\left(b_{i-1}\right)\right)\right| \\
& =\epsilon .
\end{aligned}
$$

Remark 2.1 This is standard, but we've lost something! We are paying for flat regions, which are a specialty of standard networks! A more careful proof only steps when it needs to and pays in total variation.

Now let's handle the multivariate case. We will replicate the univariate approach: we will increment function values when the target function changes. In the univariate case, we could "localize" function modifications, but in the multivariate case by default we will modify an entire halfspace at once. To get around this, we use an additional layer.

Remark 2.2
\begin{itemize}
\item[-] Note the problem is easy for finite point-sets: can reduce to univariate apx after projection onto a random line (homework 1?). But our goal is approximation over a distribution of points.
\item[-] We will not get any nice theorem that says, roughly: "the exact complexity of shallow approximation depends on this function of the first $\mathcal{O}(d)$ derivatives" (see also (Yarotsky 2016) for the deep case). This is part of why I like discussing the univariate case, where we have nice characterizations with total variation distance.
\end{itemize}

Theorem 2.1 Let continuous $g: \mathbb{R}^{d} \rightarrow \mathbb{R}$ and an $\epsilon>0$ be given, and choose $\delta>0$ so that $\left\|x-x^{\prime}\right\|_{\infty} \leq \delta$ implies $\left|g(x)-g\left(x^{\prime}\right)\right| \leq \epsilon$. Then there exists a 3-layer network $f$ with $\Omega\left(\frac{1}{\delta^{d}}\right)$ ReLU with $\int_{[0,1]^{d}}|f(x)-g(x)| \mathrm{d} x \leq 2 \epsilon$.

Remark 2.3
\begin{itemize}
\item[-] Note the curse of dimension (exponential dependence on $d$, which also appears in lower bounds (Luxburg and Bousquet 2004)). Note CIFAR has $d=3072$. This issue is inherent in approximating arbitrary continuous functions, and makes this irrelevant in practice.
\item[-] Construction also has large weights and Lipschitz constant.
\item[-] Later in Theorem 2.3 ((Hornik, Stinchcombe, and White 1989)) we'll give another approach that controls $\sup _{x}|f(x)-g(x)|$ and uses only one activation layer, but it will not be a constructive proof, and trying to obtain estimates from it has all the preceding weaknesses as well.
\end{itemize}
The proof uses the following lemma (omitted in class), approximating continuous functions by piecewise constant functions.

Lemma 2.1 Let $g, \delta, \epsilon$ be given as in Theorem 2.1. Let any set $U \subset \mathbb{R}^{d}$ be given, along with a partition $\mathcal{P}$ of $U$ into rectangles (products of intervals) $\mathcal{P}=\left(R_{1}, \ldots, R_{N}\right)$ with all side lengths not exceeding $\delta$. Then there exist scalars $\left(\alpha_{1}, \ldots, \alpha_{N}\right)$ so that
$$
\sup _{x \in U}|g(x)-h(x)| \leq \epsilon, \quad \text { where } \quad h=\sum_{i=1}^{N} \alpha_{i} \mathbf{1}_{R_{i}} .
$$

Proof. Let partition $\mathcal{P}=\left(R_{1}, \ldots, R_{N}\right)$ be given, and for each $R_{i}$, pick some $x_{i} \in R_{i}$, and set $\alpha_{i}:=g\left(x_{i}\right)$. Since each side length of each $R_{i}$ is at most $\delta$,
$$
\begin{aligned}
\sup _{x \in U}|g(x)-h(x)| & =\sup _{i \in\{1, \ldots, N\}} \sup _{x \in R_{i}}|g(x)-h(x)| \\
& \leq \sup _{i \in\{1, \ldots, N\}} \sup _{x \in R_{i}}\left(\left|g(x)-g\left(x_{i}\right)\right|+\left|g\left(x_{i}\right)-h(x)\right|\right) \\
& \leq \sup _{i \in\{1, \ldots, N\}} \sup _{x \in R_{i}}\left(\epsilon+\left|g\left(x_{i}\right)-\alpha_{i}\right|\right)=\epsilon .
\end{aligned}
$$

Proof of Theorem 2.1. For convenience, throughout this proof define a norm $\|f\|_{1}=$ $\int_{[0,2)^{d}}|f(x)| \mathrm{d} x$. Let $\mathcal{P}$ denote a partition of $[0,2)^{d}$ into rectangles of the form $\prod_{j=1}^{d}\left[a_{j}, b_{j}\right)$ with $b_{j}-a_{j} \leq \delta$; the final result follows by restricting consideration to $[0,1]^{d}$, but we include an extra region to work with half-open intervals in a lazy way. Let $h=\sum_{i} \alpha_{i} \mathbf{1}_{R_{i}}$ denote the piecewise-constant function provided by Lemma 2.1 with the given partition $\mathcal{P}$, which satisfies $\|g-h\|_{1} \leq \epsilon$. Our final network $f$ will be of the form $f(x):=\sum_{i} \alpha_{i} g_{i}(x)$, where each $g_{i}$ will be a ReLU network with two hidden layers and $\mathcal{O}(d)$ nodes; since $|\mathcal{P}| \geq 1 / \delta^{d}$, then $f$ also uses at least $1 / \delta^{d}$ nodes as stated. Our goal is to show $\|f-g\|_{1} \leq 2 \epsilon$; to this end, note by the preceding
choices and the triangle inequality that
$$
\begin{aligned}
\|f-g\|_{1} & \leq\|f-h\|_{1}+\|h-g\|_{1} \\
& =\left\|\sum_{i} \alpha_{i}\left(\mathbf{1}_{R_{i}}-g_{i}\right)\right\|_{1}+\epsilon \\
& \leq \sum_{i}\left|\alpha_{i}\right| \cdot\left\|\mathbf{1}_{R_{i}}-g_{i}\right\|_{1}+\epsilon .
\end{aligned}
$$
As such, if we can construct each $g_{i}$ so that $\left\|\mathbf{1}_{R_{i}}-g_{i}\right\|_{1} \leq \frac{\epsilon}{\sum_{i}\left|\alpha_{i}\right|}$, then the proof is complete. (If $\sum_{i}\left|\alpha_{i}\right|=0$, we can set $f$ to be the constant 0 network and the proof is again complete.)
Now fix $i$ and let rectangle $R_{i}$ be given of the form $R_{i}:=\times_{j=1}^{d}\left[a_{j}, b_{j}\right)$, and define $g_{i}$ as follows. Letting $\gamma>0$ denote a free parameter to be optimized at the end of the proof, for each $j \in\{1, \ldots, d\}$ define
$$
\begin{aligned}
g_{\gamma, j}(z): & =\sigma\left(\frac{z-\left(a_{j}-\gamma\right)}{\gamma}\right)-\sigma\left(\frac{z-a_{j}}{\gamma}\right)-\sigma\left(\frac{z-b_{j}}{\gamma}\right)+\sigma\left(\frac{z-\left(b_{j}+\gamma\right)}{\gamma}\right) \\
& \in \begin{cases}\{1\} & z \in\left[a_{j}, b_{j}\right], \\
\{0\} & x \notin\left[a_{j}-\gamma, b_{j}+\gamma\right], \\
{[0,1]} & \text { otherwise },\end{cases}
\end{aligned}
$$
and additionally
$$
g_{\gamma}(x):=\sigma\left(\sum_{j} g_{\gamma, j}\left(x_{j}\right)-(d-1)\right) .
$$
(Note that a second hidden layer is crucial in this construction, it is not clear how to proceed without it, certainly with only $\mathcal{O}(d)$ nodes. Later proofs can use only a single hidden layer, but they are not constructive, and need $\mathcal{O}(d)$ nodes.) Note that $g_{\gamma} \approx \mathbf{1}_{R_{i}}$ as desired, specifically
$$
g_{\gamma}(x)= \begin{cases}1 & x \in R_{i}, \\ 0 & x \notin \times_{j}\left[a_{j}-\gamma, b_{j}+\gamma\right], \\ {[0,1]} & \text { otherwise },\end{cases}
$$
From which it follows that
$$
\begin{aligned}
\left\|g_{\gamma}(x)-\mathbf{1}_{R_{i}}(x)\right\|_{1} & =\int_{R_{i}}\left|g_{\gamma}-\mathbf{1}_{R_{i}}\right|+\int_{\times_{j}\left[a_{j}-\gamma, b_{j}+\gamma\right] \backslash R_{i}}\left|g_{\gamma}-\mathbf{1}_{R_{i}}\right|+\int_{[0,2)^{d} \backslash \times_{j}\left[a_{j}-\gamma, b_{j}+\gamma\right]}\left|g_{\gamma}-\mathbf{1}_{R_{i}}\right| \\
& \leq 0+\prod_{j=1}^{d}\left(b_{j}-a_{j}+2 \gamma\right)-\prod_{j=1}^{d}\left(b_{j}-a_{j}\right)+0 \\
& \leq \mathcal{O}(\gamma),
\end{aligned}
$$
which means we can ensure $\left\|\mathbf{1}_{R_{i}}-g_{\gamma}\right\|_{1} \leq \sum_{i}{ }_{i}\left|\alpha_{i}\right|$ by choosing sufficiently small $\gamma$, which completes the proof.

\subsection*{2.2 Universal approximation with a single hidden layer}

The proof of Theorem 2.1 use two layers to construct $g_{\gamma}$ such that $g_{\gamma}(x) \approx \mathbf{1}\left[x \in \times_{i}\left[a_{i}, b_{i}\right]\right]$. If instead we had a way to approximate multiplication we could instead approximate
$$
x \mapsto \prod_{i} \mathbf{1}\left[x_{i} \in\left[a_{i}, b_{i}\right]\right]=\mathbf{1}\left[x \in \times_{i}\left[a_{i}, b_{i}\right]\right] .
$$
Can we do this and then form a linear combination, all with just one hidden layer?
The answer will be yes, and we will use this to resolve the classical universal approximation question with a single hidden layer.

Definition 2.1 A class of functions $\mathcal{F}$ is a universal approximator over a compact set $S$ if for every continuous function $g$ and target accuracy $\epsilon>0$, there exists $f \in \mathcal{F}$ with
$$
\sup _{x \in S}|f(x)-g(x)| \leq \epsilon .
$$

Remark 2.4 Typically we will take $S=[0,1]^{d}$; we can then reduce arbitrary compact sets to this case by defining a new function which re-scales the input. The compactness is in a sense necessary: as in the homework, consider approximating the sin function with a finite-size ReLU network over all of $\mathbb{R}$. Lastly, universal approximation is often stated more succinctly as some class being dense in all continuous functions over compact sets.

Consider unbounded width networks with one hidden layer:
$$
\begin{aligned}
\mathcal{F}_{\sigma, d, m} & :=\mathcal{F}_{d, m}:=\left\{x \mapsto a^{\top} \sigma(W x+b): a \in \mathbb{R}^{m}, W \in \mathbb{R}^{m \times d}, b \in \mathbb{R}^{m}\right\} . \\
\mathcal{F}_{\sigma, d} & :=\mathcal{F}_{d}:=\bigcup_{m \geq 0} \mathcal{F}_{\sigma, d, m} .
\end{aligned}
$$
Note that $\mathcal{F}_{\sigma, m, 1}$ denotes networks with a single node, and $\mathcal{F}_{\sigma, d}$ is the linear span (in function space) of single-node networks.

First consider the (unusual) activation $\sigma=\cos$. Since $2 \cos (y) \cos (z)=\cos (y+z)+\cos (y-z)$, then
$$
\begin{aligned}
& 2\left[\sum_{i=1}^{m} a_{i} \cos \left(w_{i}^{\top} x+b_{i}\right)\right] \cdot\left[\sum_{j=1}^{n} c_{j} \cos \left(u_{j}^{\top} x+v_{j}\right)\right]= \\
& \sum_{i=1}^{m} \sum_{j=1}^{n} a_{i} c_{j}\left(\cos \left(\left(w_{i}+u_{j}\right)^{\top} x+\left(b_{i}+v_{j}\right)\right)+\cos \left(\left(w_{i}-u_{j}\right)^{\top} x+\left(b_{i}-v_{j}\right)\right)\right),
\end{aligned}
$$
thus $f, g \in \mathcal{F}_{\cos , d} \Longrightarrow f g \in \mathcal{F}_{\cos , d}$ ! In other words, $\mathcal{F}_{\cos , d}$ is closed under multiplication, and since we know we can approximate univariate functions arbitrarily well, this suggests that we can approximate $x \mapsto \prod_{i} \mathbf{1}\left[x_{i} \in\left[a_{i}, b_{i}\right]\right]=\mathbf{1}\left[x \in \times_{i}\left[a_{i}, b_{i}\right]\right]$, and use it to achieve our more general approximation goal.

We're in good shape to give the general universal approximation result. The classical Weierstrass theorem establishes that polynomials are universal approximators (Weierstrass 1885), and its generalization, the Stone-Weierstrass theorem, says that any family of functions satisfying some of the same properties as polynomials will also be a universal approximator. Thus we will show $\mathcal{F}_{\sigma, d}$ is a universal approximator via Stone-Weierstrass, a key step being closure under multiplication as above; this proof scheme was first suggested in (Hornik, Stinchcombe, and White 1989), but is now a fairly standard way to prove universal approximation.

First, here is the statement of the Stone-Weierstrass Theorem.

Theorem 2.2 (Stone-Weierstrass; (Folland 1999, Theorem 4.45)) Let functions $\mathcal{F}$ be given as follows.
\begin{itemize}
\item[1.] Each $f \in \mathcal{F}$ is continuous.
\item[2.] For every $x$, there exists $f \in \mathcal{F}$ with $f(x) \neq 0$.
\item[3.] For every $x \neq x^{\prime}$ there exists $f \in \mathcal{F}$ with $f(x) \neq f\left(x^{\prime}\right)$ ( $\mathcal{F}$ separates points).
\item[4.] $\mathcal{F}$ is closed under multiplication and vector space operations ( $\mathcal{F}$ is an algebra).
\end{itemize}
Then $\mathcal{F}$ is a universal approximator: for every continuous $g: \mathbb{R}^{d} \rightarrow \mathbb{R}$ and $\epsilon>0$, there exists $f \in \mathcal{F}$ with $\sup _{x \in[0,1]^{d}}|f(x)-g(x)| \leq \epsilon$.

Remark 2.5
\begin{itemize}
\item[-] This is a heavyweight tool, but a convenient way to quickly check universal approximation.
\item[-] Proofs are not constructive, but the size lower bound $\Omega\left(\frac{1}{\epsilon^{d}}\right)$ seems to naturally appear in various places; e.g., to show closure under products as above, we double (or more) the number of terms for each dimension.
\item[-] Weierstrass theorem itself has interesting proofs:
\begin{itemize}
\item[-] The modern standard one is due to Bernstein; it picks a fine grid and then a convenient set of interpolating polynomials which behave stably off the grid.
\item[-] Weierstrass's original proof convolved the target with a Gaussian, which makes it analytic, and also leads to good polynomial approximation.
\end{itemize}
\item[-] The second and third conditions in Stone-Weierstrass are necessary; if there exists $x$ so that $f(x)=0 \forall f \in \mathcal{F}$, then we can't approximate $g$ with $g(x) \neq 0$; if we can't separate points $x \neq x^{\prime}$, then we can't approximate functions with $g(x) \neq g\left(x^{\prime}\right)$.
\end{itemize}
First, we go back to cos activations, which was the original choice in (Hornik, Stinchcombe, and White 1989); we can then handle arbitrary activations by univariate approximation of cos, without increasing the depth (but increasing the width).

Lemma 2.2 ((Hornik, Stinchcombe, and White 1989)) $\mathcal{F}_{\cos , d}$ is universal.
Proof. Let's check the Stone-Weierstrass conditions:
\begin{itemize}
\item[1.] Each $f \in \mathcal{F}_{\cos , d}$ is continuous.
\item[2.] For each $x, \cos \left(0^{\top} x\right)=1 \neq 0$.
\item[3.] For each $x \neq x^{\prime}, f(z):=\cos \left(\left(z-x^{\prime}\right)^{\top}\left(x-x^{\prime}\right) /\left\|x-x^{\prime}\right\|^{2}\right) \in \mathcal{F}_{d}$ satisfies
$$
f(x)=\cos (1) \neq \cos (0)=f\left(x^{\prime}\right) .
$$
\item[4.] $\mathcal{F}_{\cos , d}$ is closed under products and vector space operations as before.
\end{itemize}
We can work it out even more easily for $\mathcal{F}_{\text {exp }, d}$.
Lemma $2.3 \mathcal{F}_{\text {exp }, d}$ is universal.
Proof. Let's check the Stone-Weierstrass conditions:
\begin{itemize}
\item[1.] Each $f \in \mathcal{F}_{\text {exp }, d}$ is continuous.
\item[2.] For each $x, \exp \left(0^{\top} x\right)=1 \neq 0$.
\end{itemize}
\begin{itemize}
\item[3.] For each $x \neq x^{\prime}, f(z):=\exp \left(\left(z-x^{\prime}\right)^{\top}\left(x-x^{\prime}\right) /\left\|x-x^{\prime}\right\|^{2}\right) \in \mathcal{F}_{d}$ satisfies
$$
f(x)=\exp (1) \neq \exp (0)=f\left(x^{\prime}\right) .
$$
\item[4.] $\mathcal{F}_{\text {exp }, d}$ is closed under VS ops by construction; for products,
$$
\left(\sum_{i=1}^{n} r_{i} \exp \left(a_{i}^{\top} x\right)\right)\left(\sum_{j=1}^{m} s_{j} \exp \left(b_{j}^{\top} x\right)\right)=\sum_{i=1}^{m} \sum_{j=1}^{m} r_{i} s_{j} \exp \left((a+b)^{\top} x\right) .
$$
\end{itemize}
Now let's handle arbitrary activations.
Theorem 2.3 ((Hornik, Stinchcombe, and White 1989)) Suppose $\sigma: \mathbb{R} \rightarrow \mathbb{R}$ is sigmoidal: it is continuous, and
$$
\lim _{z \rightarrow-\infty} \sigma(z)=0, \quad \lim _{z \rightarrow+\infty} \sigma(z)=1 .
$$
Then $\mathcal{F}_{\sigma, d}$ is universal.
Proof sketch (details in hw1). Given $\epsilon>0$ and continuous $g$, use Lemma 2.2 ((Hornik, Stinchcombe, and White 1989)) (or Lemma 2.3) to obtain $h \in \mathcal{F}_{\cos , d}$ (or $\mathcal{F}_{\exp , d}$ ) with $\sup _{x \in[0,1]^{d}}|h(x)-g(x)| \leq \epsilon / 2$. To finish, replace all appearances of cos with an element of $\mathcal{F}_{\sigma, 1}$ so that the total additional error is $\epsilon / 2$.

Remark 2.6
\begin{itemize}
\item[-] ReLU is fine: use $z \mapsto \sigma(z)-\sigma(z-1)$ and split nodes.
\item[-] exp didn't need bias in the proof, but this seems natural due to $\exp \left(a^{\top} x+b\right)=e^{b} \cdot \exp \left(a^{\top} x\right)$. On the other hand, approximating exp with ReLU uses bias terms, so we don't obtain a trick via exp to remove biases in general.
\item[-] Weakest conditions on $\sigma$ (Leshno et al. 1993): universal apx iff not a polynomial.
\item[-] Carefully accounting within the proof seems to indicate curse of dimension again (size $\left.\Omega\left(\frac{1}{\epsilon^{d}}\right)\right)$, due for instance to expanding all terms in a product of $d$ terms.
\end{itemize}

Remark 2.7 (other universal approximation proofs)
\begin{itemize}
\item[-] (Cybenko 1989) Assume contradictorily you miss some functions. By duality, $0=$ $\int \sigma\left(a^{\top} x-b\right) \mathrm{d} \mu(x)$ for some signed measure $\mu$, all ( $a, b$ ). Using Fourier, can show this implies $\mu=0 \ldots$
\item[-] (Leshno et al. 1993) If $\sigma$ a polynomial, …; else can (roughly) get derivatives and polynomials of all orders (we'll have homework problems on this).
\item[-] (Barron 1993) Use inverse Fourier representation to construct an infinite-width network; we'll cover this next. It can beat the worst-case curse of dimension!
\item[-] (Funahashi 1989) [ mjt®: I'm sorry, I haven't read it. Also uses Fourier.]
\end{itemize}

\section*{3 Infinite-width Fourier representations and the Barron norm}

This section presents two ideas which have recently become very influential again.
\begin{itemize}
\item[1.] Using infinite-width networks. This may seem complicated, but in fact it simplifies many things, and better captures certain phenomena.
\item[2.] Barron's approximation theorem and norm (Barron 1993). Barron's original goal was an approximation result which requires few nodes in some favorable cases. Interestingly, his construction can be presented as an infinite-width representation with equality, and furthermore the construction gives approximation guarantees near initialization (e.g., for the NTK, the topic of the next section).
\end{itemize}
We will finish the section with a more general view of these infinite-width constructions, and a technique to sample finite-width networks from them.

\subsection*{3.1 Infinite-width univariate approximations}

Let's warm up with some univariate constructions.
Proposition 3.1 Suppose $g: \mathbb{R} \rightarrow \mathbb{R}$ is differentiable, and $g(0)=0$. If $x \in[0,1]$, then $g(x)=\int_{0}^{1} \mathbf{1}[x \geq b] g^{\prime}(b) \mathrm{d} b$.

Proof. By FTC and $g(0)=0$ and $x \in[0,1]$,
$$
g(x)=g(0)+\int_{0}^{x} g^{\prime}(b) \mathrm{d} b=0+\int_{0}^{1} \mathbf{1}[x \geq b] g^{\prime}(b) \mathrm{d} b .
$$
That's really it! We've written a differentiable function as a shallow infinite-width network, with equality, effortlessly.

Remark 3.1 In the last subsection, when we sample from infinite-width networks, The error for this univariate case will scale with $\int_{0}^{1}\left|g^{\prime}(x)\right| \mathrm{d} x$. This quantity is adaptive, e.g., correctly not paying for flat regions, which was discussed after our basic grid-based univariate approximation in Proposition 2.1. As mentioned before, this is a big point of contrast with polynomial approximation.

\subsection*{3.2 Barron's construction for infinite-width multivariate approximation}

This approach uses Fourier transforms; for those less familiar, it might seem daunting, but:
\begin{itemize}
\item[-] The approach will turn out to be natural.
\item[-] There is extensive literature on Fourier transforms, so it's an important connection to make.
\item[-] The original paper (Barron 1993) is over 30 years old now, and still this seems to be one of the best approaches, even with modern considerations like staying near initialization!
\end{itemize}
Let's first argue it's natural. Recall the Fourier transform (e.g., Folland 1999, Chapter 8):
$$
\hat{f}(w):=\int \exp \left(-2 \pi i w^{\top} x\right) f(x) \mathrm{d} x .
$$
We also have Fourier inversion: if $f \in L^{1}$ and $\hat{f} \in L^{1}$,
$$
f(x)=\int \exp \left(2 \pi i w^{\top} x\right) \hat{f}(w) \mathrm{d} w .
$$

The inversion formula rewrite $f$ as an infinite-width network! The only catch is that the activations are not only non-standard, they are over the complex plane.

Remark 3.2 Unfortunately, there are different conventions for the Fourier transform (in fact, the original work we reference uses a different one (Barron 1993)).

Barron's aproach is to convert these activations into something more normal; here we'll use threshold nodes, but others are fine as well. If our starting function $f$ is over the reals, then using $\Re$ to denote the real part of a complex number, meaning $\Re(a+b i)=a$, then
$$
f(x)=\Re f(x)=\int \Re \exp \left(2 \pi i w^{\top} x\right) \hat{f}(w) \mathrm{d} w .
$$
If we expand with $e^{i z}=\cos (z)+i \sin (z)$, we're left with cos, which is not compactly supported; to obtain an infinite-width form with threshold gates using a density which is compactly supported, Barron uses two tricks.
\begin{itemize}
\item[1.] Polar decomposition. Let's split up the Fourier transform $\hat{f}$ into magnitude and radial parts: write $\hat{f}(w)=|\hat{f}(w)| \exp (2 \pi i \theta(w))$ with $|\theta(w)| \leq 1$. Since $f$ is real-valued,
$$
\begin{aligned}
f(x) & =\Re \int \exp \left(2 \pi i w^{\top} x\right) \hat{f}(w) \mathrm{d} w \\
& =\int \Re\left(\exp \left(2 \pi i w^{\top} x\right) \exp (2 \pi i \theta(w))|\hat{f}(w)|\right) \mathrm{d} w \\
& =\int \Re\left(\exp \left(2 \pi i w^{\top} x+2 \pi i \theta(w)\right)|\hat{f}(w)| \mathrm{d} w\right. \\
& =\int \cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)|\hat{f}(w)| \mathrm{d} w .
\end{aligned}
$$
We've now obtained an infinite width network over real-valued activations! cos is neither compactly supported, no approaches a limit as its argument goes $\pm \infty$, which is where Barron's second trick comes in.
\item[2.] Turning cosines into bumps! We'll do two things to achieve our goal: subtracting $f(0)$, and scaling by $\|w\|$ :
$$
\begin{aligned}
& f(x)-f(0) \\
& =\int\left[\cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)-\cos \left(2 \pi w^{\top} 0+2 \pi \theta(w)\right)\right]|\hat{f}(w)| \mathrm{d} w \\
& =\int \frac{\cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)-\cos (2 \pi \theta(w))}{\|w\|}\|w\| \cdot|\hat{f}(w)| \mathrm{d} w .
\end{aligned}
$$
The fraction does not blow up: since cos is 1-Lipschitz,
$$
\begin{aligned}
& \left|\frac{\cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)-\cos (2 \pi \theta(w))}{\|w\|}\right| \\
& \leq \frac{\left|2 \pi w^{\top} x+2 \pi \theta(w)-2 \pi \theta(w)\right|}{\|w\|} \leq \frac{2 \pi\left|w^{\top} x\right|}{\|w\|} \leq 2 \pi\|x\| .
\end{aligned}
$$
This quantity is therefore well-behaved for bounded $\|x\|$ so long as $\|w\||\hat{f}(w)|$ is well-behaved.
\end{itemize}
Barron combined these ideas with the sampling technique in Lemma 3.1 (Maurey (Pisier 1980)) to obtain estimates on the number of nodes needed to approximate functions whenever $\|w\| \cdot|\hat{f}(w)|$
is well-behaved. We will follow a simpler approach here: we will give an explicit infinite-width form via only the first trick above and some algebra, and only then invoke sampling. The quantity $\|w\| \cdot|\hat{f}(w)|$ will appear in the estimate of the "mass" of the infinite-width network as used to estimate how much to sample, analogous to the quantity $\int_{0}^{1}\left|g^{\prime}(x)\right| \mathrm{d} x$ from Proposition 2.1.

Before continuing, let's discuss $\|w\| \cdot|\hat{f}(w)|$ a bit more, which can be simplified via $\widehat{\nabla f}(w)=2 \pi i w \hat{f}(w)$ into a form commonly seen in the literature.

Definition 3.1 The quantity
$$
\int\|\widehat{\nabla f}(w)\| \mathrm{d} w=2 \pi \int\|w\| \cdot|\hat{f}(w)| \mathrm{d} w
$$
is the Barron norm of a function $f$. The corresponding Barron class with norm $C$ is
$$
\mathcal{F}_{C}:=\left\{f: \mathbb{R}^{d} \rightarrow \mathbb{R} \quad: \quad \hat{f} \text { exists, } \int\|\widehat{\nabla f}(w)\| \mathrm{d} w \leq C\right\} .
$$

Remark 3.3 Barron's approximation bounds were on $\mathcal{F}_{C}$, and in particular the number of nodes needed scaled with $C / \epsilon^{2}$, where $\epsilon$ is the target accuracy. As we will see later, since threshold units are (kindof) the derivatives of ReLUs, then the Barron norm can also be used for complexity estimates of shallow networks near initialization (the NTK regime) (Ji, Telgarsky, and Xian 2020). [ mjt®: My friend Daniel Hsu told me that related ideas are in (Bach 2017) as well, though I haven't read closely and fleshed out this connection yet.]

Here is our approach in detail. Continuing with the previous Barron representation and using $\|x\| \leq 1$,
$$
\begin{aligned}
\cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)-\cos (2 \pi \theta(w)) & =\int_{0}^{w^{\top} x}-2 \pi \sin (2 \pi b+2 \pi \theta(w)) \mathrm{d} b \\
& =-2 \pi \int_{0}^{\|w\|} \mathbf{1}\left[w^{\top} x-b \geq 0\right] \sin (2 \pi b+2 \pi \theta(w)) \mathrm{d} b \\
& +2 \pi \int_{-\|w\|}^{0} \mathbf{1}\left[-w^{\top} x+b \geq 0\right] \sin (2 \pi b+2 \pi \theta(w)) \mathrm{d} b
\end{aligned}
$$
Plugging this into the previous form (before dividing by $\|w\|$ ),
$$
\begin{aligned}
f(x)-f(0) & =-2 \pi \iint_{0}^{\|w\|} \mathbf{1}\left[w^{\top} x-b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w \\
& +2 \pi \iint_{-\|w\|}^{0} \mathbf{1}\left[-w^{\top} x+b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w,
\end{aligned}
$$
an infinite width network with threshold nodes!
We'll tidy up with $\widehat{\nabla f}(w)=2 \pi i w \hat{f}(w)$ whereby $\|\widehat{\nabla f}(w)\|=2 \pi\|w\| \cdot|\hat{f}(w)|$ as mentioned before. Lastly, to estimate the "mass" of this infinite width network (the integral of the density part of the
integrand),
$$
\begin{aligned}
& \left|2 \pi \iint_{0}^{\|w\|}[\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w\right| \\
& +\left|2 \pi \iint_{-\|w\|}^{0}[\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w\right| \\
& \leq 2 \pi \iint_{-\|w\|}^{\|w\|}|\sin (2 \pi b+2 \pi \theta(w))||\hat{f}(w)| \mathrm{d} b \mathrm{~d} w \\
& \leq 2 \pi \int 2\|w\| \cdot|\hat{f}(w)| \mathrm{d} b \mathrm{~d} w \\
& =2 \int\|\widehat{\nabla} f(w)\| \mathrm{d} w .
\end{aligned}
$$
Summarizing this derivations gives the following version of Barron's approach.
Theorem 3.1 (based on (Barron 1993)) Suppose $\int\|\widehat{\nabla} f(w)\| \mathrm{d} w<\infty, f \in L_{1}, \hat{f} \in L_{1}$, and write $\hat{f}(w)=|\hat{f}(w)| \exp (2 \pi i \theta(w))$. For $\|x\| \leq 1$,
$$
\begin{aligned}
& f(x)-f(0)=\int \frac{\cos \left(2 \pi w^{\top} x+2 \pi \theta(w)\right)-\cos (2 \pi \theta(w))}{2 \pi\|w\|}\|\widehat{\nabla} f(w)\| \mathrm{d} w \\
& =-2 \pi \iint_{0}^{\|w\|} \mathbf{1}\left[w^{\top} x-b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w \\
& \quad+2 \pi \iint_{-\|w\|}^{0} \mathbf{1}\left[-w^{\top} x+b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w .
\end{aligned}
$$
The corresponding measure on weights has mass at most
$$
2 \int\|\widehat{\nabla f}(w)\| \mathrm{d} w .
$$
When combined with the sampling tools in 3.3, we will recover Barron's full result that the number of nodes needed to approximate $f$ to accuracy $\epsilon>0$ is roughly $\|\widehat{\nabla f}(w)\| \mathrm{d} w / \epsilon^{2}$.

Ideally, the Barron norm is small, for instance polynomial (rather than exponential) in dimension for interesting examples. Here are a few, mostly taken from (Barron 1993).
\begin{itemize}
\item[-] Gaussians. Since (e.g., Folland 1999, Prop 8.24)
$$
\begin{aligned}
f(x) & =\left(2 \pi \sigma^{2}\right)^{d / 2} \exp \left(-\frac{\|x\|^{2}}{2 \sigma^{2}}\right) \\
\Longrightarrow \quad \hat{f}(w) & =\exp \left(-2 \pi^{2} \sigma^{2}\|w\|^{2}\right),
\end{aligned}
$$
meaning $\hat{f}$ is an unnormalized Gaussian with variance $\left(4 \pi^{2} \sigma^{2}\right)^{-1}$. Using normalization $Z=\left(2 \pi \sigma^{2}\right)^{-d / 2}$ and Holder gives
$$
\begin{aligned}
\int\|w\||\hat{f}(w)| \mathrm{d} w & =Z \int Z^{-1}\|w\||\hat{f}(w)| \mathrm{d} w \\
& \leq Z\left(\int Z^{-1}\|w\|^{2}|\hat{f}(w)| \mathrm{d} w\right)^{1 / 2} \\
& =Z\left(\frac{d}{4 \pi^{2} \sigma^{2}}\right)^{1 / 2}=\frac{\sqrt{d}}{\sqrt{2 \pi}\left(2 \pi \sigma^{2}\right)^{(d+1) / 2}} .
\end{aligned}
$$
\end{itemize}

Consequently, if $2 \pi \sigma^{2} \geq 1$, then $\int\|\widehat{\nabla f}(w)\| \mathrm{d} w=\mathcal{O}(\sqrt{d})$. On the other hand, general radial functions have exponential $\|\widehat{\nabla f}(w)\|$ (Comment IX.9, Barron 1993); this is circumvented here since $\|x\| \leq 1$ and hence the Gaussian is quite flat.
\begin{itemize}
\item[-] Further brief example $\int\|\widehat{\nabla} f(w)\| \mathrm{d} w$ calculations:
\begin{itemize}
\item[-] A few more from (Barron 1993, sec. IX): radial functions (IX.9), compositions with polynomials (IX.12) and analytic functions (IX.13), functions with $\mathcal{O}(d)$ bounded derivatives (IX.15).
\item[-] Barron also gives a lower bound for a specific set of functions which is exponential in dimension.
\item[-] Further comments on Barron's constructions can be found in (H. Lee et al. 2017).
\item[-] General continuous functions can fail to satisfy $\int\|\widehat{\nabla} f(w)\| \mathrm{d} w<\infty$, but we can first convolve them with Gaussians and sample the resulting nearby function; this approach, along with a Barron theorem using ReLUs, can be found in (Ji, Telgarsky, and Xian 2020).
\end{itemize}
\end{itemize}

\subsection*{3.3 Sampling from infinite width networks}

Now we will show how to obtain a finite-width representation from an infinite-width representation. Coarsely, given a representation $\int \sigma\left(w^{\top} x\right) g(w) \mathrm{d} w$, we can form an estimate
$$
\sum_{j=1}^{m} s_{j} \tilde{\sigma}\left(w_{j}^{\top} x\right), \quad \text { where } s_{j} \in \pm 1, \tilde{\sigma}(z)=\sigma(z) \int|g(w)| \mathrm{d} w,
$$
by sampling $w_{j} \sim|g(w)| / \int|g(w)| \mathrm{d} w$, and letting $s_{j}:=\operatorname{sgn}\left(g\left(w_{j}\right)\right)$, meaning the sign corresponding to whether $w$ fell in a negative or positive region of $g$. In expectation, this estimate is equal to the original function.

Here we will give a more general construction where the integral is not necessarily over the Lebesgue measure, which is useful when it has discrete parts and low-dimensional sets. This section will follow the same approach as (Barron 1993), namely using Maurey's sampling method (cf. Lemma 3.1 (Maurey (Pisier 1980))), which gives an $L_{2}$ error; it is possible to use these techniques to obtain an $L_{\infty}$ error via the "co-VC dimension technique" (Gurvits and Koiran 1995), but this is not pursued here.

To build this up, first let us formally define these infinite-width networks and their mass.
Definition 3.2 An infinite-width shallow network is characterized by a signed measure $\nu$ over weight vectors in $\mathbb{R}^{p}$ :
$$
x \mapsto \int \sigma\left(w^{\top} x\right) \mathrm{d} \nu(w) .
$$
The mass of $\nu$ is the total positive and negative weight mass assigned by $\nu:|\nu|\left(\mathbb{R}^{p}\right)=$ $\nu_{-}\left(\mathbb{R}^{p}\right)+\nu_{+}\left(\mathbb{R}^{p}\right)$.
Remark 3.4 We can connect this to the initial discussion of $\int \sigma\left(w^{\top} x\right) g(w) \mathrm{d} w$ by defining a signed measure $\nu$ via $\mathrm{d} \nu=g$, and the mass is once again $|\nu|\left(\mathbb{R}^{p}\right)=\int|g(w)| \mathrm{d} w$, and the positive and negative parts $\nu_{-}$and $\nu_{+}$are simply the regions where $g$ is respectively negative (or just non-positive) and positive.

In the case of general measures, a decomposition into $\nu_{-}$and $\nu_{+}$is guaranteed to exist (Jordan decomposition, Folland 1999), and is unique up to null sets.
The notation here uses $\mathbb{R}^{p}$ not $\mathbb{R}^{d}$ since we might bake in biases and other feature mappings.
To develop sampling bounds, first we give the classical general Maurey sampling technique, which is stated as sampling in Hilbert spaces.

Suppose $X=\mathbb{E} V$, where r.v. $V$ is supported on a set $S$. A natural way to "simplify" X is to instead consider $\hat{X}:=\frac{1}{k} \sum_{i=1}^{k} V_{i}$, where $\left(V_{1}, \ldots, V_{k}\right)$ are sampled iid. We want to argue $\hat{X} \approx X$; since we're in a Hilbert space, we'll try to make the Hilbert norm $\|X-\hat{X}\|$ small.

Lemma 3.1 (Maurey (Pisier 1980)) Let $X=\mathbb{E} V$ be given, with $V$ supported on $S$, and let $\left(V_{1}, \ldots, V_{k}\right)$ be iid draws from the same distribution. Then
$$
\underset{V_{1}, \ldots, V_{k}}{\mathbb{E}}\left\|X-\frac{1}{k} \sum_{i} V_{i}\right\|^{2} \leq \frac{\mathbb{E}\|V\|^{2}}{k} \leq \frac{\sup _{U \in S}\|U\|^{2}}{k},
$$
and moreover there exist $\left(U_{1}, \ldots, U_{k}\right)$ in $S$ so that
$$
\left\|X-\frac{1}{k} \sum_{i} U_{i}\right\|^{2} \leq \underset{V_{1}, \ldots, V_{k}}{\mathbb{E}}\left\|X-\frac{1}{k} \sum_{i} V_{i}\right\|^{2} .
$$

Remark 3.5 After proving this, we'll get a corollary for sampling from networks.
This lemma is widely applicable; e.g., we'll use it for generalization too.
First used for neural networks by (Barron 1993) and (Jones 1992), attributed to Maurey by (Pisier 1980).

Proof of Lemma 3.1 (Maurey (Pisier 1980)). Let $\left(V_{1}, \ldots, V_{k}\right)$ be IID as stated. Then
$$
\begin{aligned}
& \underset{V_{1}, \ldots, V_{k}}{\mathbb{E}}\left\|X-\frac{1}{k} \sum_{i} V_{i}\right\|^{2} \\
& =\underset{V_{1}, \ldots, V_{k}}{\mathbb{E}}\left\|\frac{1}{k} \sum_{i}\left(V_{i}-X\right)\right\|^{2} \\
& =\underset{V_{1}, \ldots, V_{k}}{\mathbb{E}} \frac{1}{k^{2}}\left[\sum_{i}\left\|V_{i}-X\right\|^{2}+\sum_{i \neq j}\left\langle V_{i}-X, V_{j}-X\right\rangle\right] \\
& =\underset{V}{\mathbb{E}} \frac{1}{k}\|V-X\|^{2} \\
& =\underset{V}{\mathbb{E}} \frac{1}{k}\left(\|V\|^{2}-\|X\|^{2}\right) \\
& \leq \underset{V}{\mathbb{E}} \frac{1}{k}\|V\|^{2} \leq \sup _{U \in S} \frac{1}{k}\|U\|^{2} .
\end{aligned}
$$
To conclude, there must exist $\left(U_{1}, \ldots, U_{k}\right)$ in $S$ so that $\left\|X-k^{-1} \sum_{i} U_{i}\right\|^{2} \leq$ $\mathbb{E}_{V_{1}, \ldots, V_{k}}\left\|X-k^{-1} \sum_{i} V_{i}\right\|^{2}$. ("Probabilistic method.")

Now let's apply this to infinite-width networks in the generality of Definition 3.2. We have two issues to resolve.
\begin{itemize}
\item[-] Issue 1: what is the appropriate Hilbert space?
\begin{itemize}
\item[-] Answer: We'll use $\langle f, g\rangle=\int f(x) g(x) \mathrm{d} P(x)$ for some probability measure $P$ on $x$, so $\|f\|_{L_{2}(P)}^{2}=\int f(x)^{2} \mathrm{~d} P(x)$.
\end{itemize}
\item[-] Issue 2: our "distribution" on weights is not a probability!
\begin{itemize}
\item[-] Example: consider $x \in[0,1]$ and $\sin (2 \pi x)=\int_{0}^{1} \mathbf{1}[x \geq b] 2 \pi \cos (2 \pi b) \mathrm{d} b$. There are two issues: $\int_{0}^{1}|2 \pi \cos (2 \pi b)| \mathrm{d} b \neq 1$, and $\cos (2 \pi b)$ takes on negative and positive values.
\item[-] Answer: we'll correct this in detail shortly, but here is a sketch; recall also the discussion in Definition 3.2 of splitting a measure into positive and negative parts. First, we introduce a fake parameter $s \in\{ \pm 1\}$ and multiply $\mathbf{1}[x \geq b]$ with it, simulating positive and negative weights with only positive weights; now our distribution is on pairs $(s, b)$. Secondly, we'll normalize everything by $\int_{0}^{1}|2 \pi \cos (2 \pi b)| \mathrm{d} b$.
\end{itemize}
\end{itemize}

Let's write a generalized shallow network as $x \mapsto \int g(x ; w) \mathrm{d} \mu(w)$, where $\mu$ is a nonzero signed measure over some abstract parameter space $\mathbb{R}^{p}$. E.g., $w=(a, b, v)$ and $g(x ; w)=a \sigma\left(v^{\top} x+b\right)$.
\begin{itemize}
\item[-] Decompose $\mu=\mu_{+}-\mu_{-}$into nonnegative measures $\mu_{ \pm}$with disjoint support (this is the Jordan decomposition (Folland 1999), which was mentioned in Definition 3.2).
\item[-] For nonnegative measures, define total mass $\left\|\mu_{ \pm}\right\|_{1}=\mu_{ \pm}\left(\mathbb{R}^{p}\right)$, and otherwise $\|\mu\|_{1}=\left\|\mu_{+}\right\|_{1}+$ $\left\|\mu_{-}\right\|_{1}$.
\item[-] Define $\widetilde{\mu}$ to sample $s \in\{ \pm 1\}$ with $\operatorname{Pr}[s=+1]=\frac{\left\|\mu_{+}\right\|_{1}}{\|\mu\|_{1}}$, and then sample $g \sim \frac{\mu_{s}}{\left\|\mu_{s}\right\|_{1}}=: \tilde{\mu}_{s}$, and output $\tilde{g}(\cdot ; w, s)=s\|\mu\|_{1} g(\cdot ; w)$.
\end{itemize}

This sampling procedure has the correct mean:
$$
\begin{aligned}
\int g(x ; w) \mathrm{d} \mu(w) & =\int g(x ; w) \mathrm{d} \mu_{+}(w)-\int g(x ; w) \mathrm{d} \mu_{-}(w) \\
& =\left\|\mu_{+}\right\|_{1} \underset{\tilde{\mu}_{+}}{\mathbb{E}} g(x ; w)-\left\|\mu_{-}\right\|_{1} \underset{\tilde{\mu}_{-}}{\mathbb{E}} g(x ; w) \\
& =\|\mu\|_{1}\left[{\underset{\widetilde{\mu}}{\operatorname{Pr}}}^{\mathrm{r}}[s=+1] \underset{\tilde{\mu}_{+}}{\mathbb{E}} g(x ; w)-\underset{\tilde{\mu}^{\prime}}{\operatorname{Pr}}[s=-1] \underset{\tilde{\mu}_{-}}{\mathbb{E}} g(x ; w)\right]=\underset{\widetilde{\mu}}{\mathbb{E}} \tilde{g}(x ; w, s) .
\end{aligned}
$$

Lemma 3.2 (Maurey for signed measures) Let $\mu$ denote a nonzero signed measure supported on $S \subseteq \mathbb{R}^{p}$, and write $g(x):=\int g(x ; w) \mathrm{d} \mu(w)$. Let $\left(\tilde{w}_{1}, \ldots, \tilde{w}_{k}\right)$ be IID draws from the corresponding $\widetilde{\mu}$, and let $P$ be a probability measure on $x$. Then
$$
\begin{aligned}
\underset{\tilde{w}_{1}, \ldots, \tilde{w}_{k}}{\mathbb{E}}\left\|g-\frac{1}{k} \sum_{i} \tilde{g}\left(\cdot ; \tilde{w}_{i}\right)\right\|_{L_{2}(P)}^{2} & \leq \frac{\mathbb{E}\|\tilde{g}(\cdot ; \tilde{w})\|_{L_{2}(P)}^{2}}{k} \\
& \leq \frac{\|\mu\|_{1}^{2} \sup _{w \in S}\|g(\cdot ; w)\|_{L_{2}(P)}^{2}}{k},
\end{aligned}
$$
and moreover there exist $\left(w_{1}, \ldots, w_{k}\right)$ in $S$ and $s \in\{ \pm 1\}^{m}$ with
$$
\left\|g-\frac{1}{k} \sum_{i} \tilde{g}\left(\cdot ; w_{i}, s_{i}\right)\right\|_{L_{2}(P)}^{2} \leq \underset{\tilde{w}_{1}, \ldots, \tilde{w}_{k}}{\mathbb{E}}\left\|g-\frac{1}{k} \sum_{i} \tilde{g}\left(\cdot ; \tilde{w}_{i}\right)\right\|_{L_{2}(P)}^{2} .
$$

Proof. By the mean calculation we did earlier, $g=\mathbb{E}_{\widetilde{\mu}}\|\mu\| s g_{w}=\mathbb{E}_{\widetilde{\mu}} \tilde{g}$, so by the regular Maurey applied to $\widetilde{\mu}$ and Hilbert space $L_{2}(P)$ (i.e., writing $V:=\tilde{g}$ and $g=\mathbb{E} V$ ),
$$
\begin{aligned}
\underset{\tilde{w}_{1}, \ldots, \tilde{w}_{k}}{\mathbb{E}}\left\|g-\frac{1}{k} \sum_{i} \tilde{g}\left(\cdot ; \tilde{w}_{i}\right)\right\|_{L_{2}(P)}^{2} & \leq \frac{\mathbb{E}\|\tilde{g}(\cdot ; \tilde{w})\|_{L_{2}(P)}^{2}}{k} \\
& \leq \frac{\sup _{s \in\{ \pm 1\}} \sup _{w \in \mathcal{W}}\left\{\|\mu\|_{1} s g(\cdot ; w)\right\}_{L_{2}(P)}^{2}}{k} . \\
& \leq \frac{\|\mu\|_{1}^{2} \sup _{w \in S}\|g(\cdot ; w)\|_{L_{2}(P)}^{2}}{k},
\end{aligned}
$$
and the existence of the fixed $\left(w_{i}, s_{i}\right)$ is also from Maurey.
Example 3.1 (various infinite-width sampling bounds)
\begin{itemize}
\item[1.] Suppose $x \in[0,1]$ and $f$ is differentiable. Using our old univariate calculation,
$$
f(x)-f(0)=\int_{0}^{1} \mathbf{1}[x \geq b] f^{\prime}(b) \mathrm{d} b .
$$
Let $\mu$ denote $f^{\prime}(b) \mathrm{d} b$; then a sample $\left(\left(b_{i}, s_{i}\right)\right)_{i=1}^{k}$ from $\widetilde{\mu}$ satisfies
$$
\begin{aligned}
\left\|f(\cdot)-f(0)-\frac{\|\mu\|_{1}}{k} \sum_{i} s_{i} \mathbf{1}\left[\cdot \geq b_{i}\right]\right\|_{L_{2}(P)}^{2} & \leq \frac{\|\mu\|_{1}^{2} \sup _{b \in[0,1]}\|\mathbf{1}[\cdot \geq b]\|_{L_{2}(P)}^{2}}{k} \\
& =\frac{1}{k}\left(\int_{0}^{1}\left|f^{\prime}(b)\right| \mathrm{d} b\right)^{2} .
\end{aligned}
$$
\item[2.] Now consider the Fourier representation via Barron's theorem:
$$
\begin{aligned}
f(x)-f(0)= & -2 \pi \iint_{0}^{\|w\|} \mathbf{1}\left[w^{\top} x-b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w \\
& +2 \pi \iint_{-\|w\|}^{0} \mathbf{1}\left[-w^{\top} x+b \geq 0\right][\sin (2 \pi b+2 \pi \theta(w))|\hat{f}(w)|] \mathrm{d} b \mathrm{~d} w,
\end{aligned}
$$
and also our calculation that the corresponding measure $\mu$ on thresholds has $\|\mu\|_{1} \leq$ $2\|\widehat{\nabla f}(w)\|$. Then Maurey's lemma implies that there exist $\left(\left(w_{i}, b_{i}, s_{i}\right)\right)_{i=1}^{m}$ such that, for any probability measure $P$ support on $\|x\| \leq 1$,
$$
\begin{aligned}
\left\|f(\cdot)-f(0)-\frac{\|\mu\|_{1}}{k} \sum_{i} s_{i} \mathbf{1}\left[\left\langle w_{i}, \cdot\right\rangle \geq b_{i}\right]\right\|_{L_{2}(P)}^{2} & \leq \frac{\|\mu\|_{1}^{2} \sup _{w, b}\|\mathbf{1}[\langle w, \cdot\rangle \geq b]\|_{L_{2}(P)}^{2}}{k} \\
& \leq \frac{4\|\widehat{\nabla} f(w)\|^{2}}{k} .
\end{aligned}
$$
\end{itemize}

\section*{4 Approximation near initialization and the Neural Tangent Kernel}

In this section we consider networks close to their random initialization. Briefly, the core idea is to compare a network $f: \mathbb{R}^{d} \times \mathbb{R}^{p} \rightarrow \mathbb{R}$, which takes input $x \in \mathbb{R}^{d}$ and has parameters $W \in \mathbb{R}^{p}$, to its first-order Taylor approximation at random initialization $W_{0}$ :
$$
f_{0}(x ; W):=f\left(x ; W_{0}\right)+\left\langle\nabla f\left(x ; W_{0}\right), W-W_{0}\right\rangle .
$$
The key property of this simplification is that while it is nonlinear in $x$, it is affine in $W$, which will greatly ease analysis. This section is roughly organized as follows
\begin{itemize}
\item[-] 4.1 gives the basic setup in more detail, including the networks considered and the specific random initialization. The study is almost solely on shallow networks, since the deep case currently only leads to a degraded analysis and is not well understood.
\item[-] 4.2 shows that near initialization, with large width, $f \approx f_{0}$.
\item[-] 4.3 provides the "kernel view": since the previous part shows we are effectively linear over some feature space, it is natural to consider the kernel corresponding to that feature space. This provides many connections to the literature (via "neural tangent kernel" (NTK)), and also is used for a short proof that these functions near initialization are already universal approximators!
\end{itemize}

\subsection*{4.1 Basic setup: Taylor expansion of shallow networks}

As explained shortly, we will almost solely consider the shallow case:
$$
\begin{equation*}
f(x ; W):=\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j} \sigma\left(w_{j}^{\top} x\right), \quad W:=\left[\begin{array}{c}
\leftarrow w_{1}^{\top} \rightarrow \\
\vdots \\
\leftarrow w_{m}^{\top} \rightarrow
\end{array}\right] \in \mathbb{R}^{m \times d}, \tag{2}
\end{equation*}
$$
where $\sigma$ will either be a smooth activation or the ReLU, and we will treat $a \in \mathbb{R}^{m}$ as fixed and only allow $W \in \mathbb{R}^{m \times d}$ to vary. There are a number of reasons for this exact formalism, they are summarized below in Remark 4.1.

Now let's consider the corresponding first-order Taylor approximation $f_{0}$ in detail. Consider any univariate activation $\sigma$ which is differentiable except on a set of measure zero (e.g., countably many points), and Gaussian initialization $W_{0} \in \mathbb{R}^{m \times d}$ as before. Consider the Taylor expansion at initialization:
$$
\begin{aligned}
f_{0}(x ; W) & =f\left(x ; W_{0}\right)+\left\langle\nabla f\left(x ; W_{0}\right), W-W_{0}\right\rangle \\
& =\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j}\left(\sigma\left(w_{0, j}^{\top} x\right)+\sigma^{\prime}\left(w_{0, j}\right) x^{\top}\left(w_{j}-w_{0, j}\right)\right) \\
& =\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j}\left(\left[\sigma\left(w_{0, j}^{\top} x\right)-\sigma^{\prime}\left(w_{0, j}\right) w_{0, j}^{\top} x\right]+\sigma^{\prime}\left(w_{0, j}\right) w_{j}^{\top} x\right) .
\end{aligned}
$$
If $\sigma$ is nonlinear, then this mapping is nonlinear in $x$, despite being affine in $W!$ Indeed $\nabla f\left(\cdot ; W_{0}\right)$ defines a feature mapping:
$$
\nabla f\left(x ; W_{0}\right):=\left[\begin{array}{ccc}
\leftarrow & a_{1} \sigma^{\prime}\left(w_{0,1}^{\top} x\right) x^{\top} & \rightarrow \\
& \vdots & \\
\leftarrow & a_{m} \sigma^{\prime}\left(w_{0, m}^{\top} x\right) x^{\top} & \rightarrow
\end{array}\right] ;
$$
the predictor $f_{0}$ is affine is an affine function of the parameters, and is also affine in this featuremapped data.

Remark 4.1 (rationale for eq. 2) The factor $\frac{1}{\sqrt{m}}$ will make the most sense in 4.3, it gives a normalization that leads to a kernel. We only vary the inner layer $W$ and keep the outer layer $a$ fixed to have a nontrivial (nonlinear) model which still leads to non-convex training, but is arguably the simplest such. Random initialization is classical and used for many reasons, a classical one being a "symmetry break" which makes nodes distinct and helps with training (Hertz, Krogh, and Palmer 1991). A standard initialization, is to have the first layer Gaussian with standard deviation $1 / \sqrt{d}$, and the second layer Gaussian with standard deviation $1 / \sqrt{m}$; in the case of the ReLU, positive constants can be pulled through, and equivalently we can use standard Gaussian initialization and place a coefficient $1 / \sqrt{m d}$ out front; here we drop the $1 / \sqrt{d}$ since we want to highlight a behavior that varies with $m$, whereas $1 / \sqrt{d}$ is a constant. To simplify further, we will make the second layer ±1. pytorch initialization defaults to these standard deviations, but defaults to uniform distributions and not Gaussians. Lastly, some papers managed to set up analysis so that the final layer does most of the work (and the training problem is convex for the last layer), thus we follow the convention of some authors to train all but the last layer to rule out this possibility.

Remark 4.2 Many researchers use the term "overparameterization" to refer to a number of phenomena, but rooted at their core in the use of many more parameters than are seemingly necessary. E.g., we know from the earlier sections that some number of nodes suffice to approximate certain types of functions, but in this section we see we might as well take the width $m$ arbitrarily large. Mainly classical perspectives on the behavior of networks (e.g., their generalization properties) worsen with large width, so "overparameterization" also highlights many of these apparent contradictions.

Remark 4.3 (main bibliography for NTK) The paper that made the term "NTK" is (Jacot, Gabriel, and Hongler 2018), which also argued gradient descent follows the NTK; a kernel connection was observed earlier in (Cho and Saul 2009).

Another very influential work is (Allen-Zhu, Li, and Song 2018), which showed that one can achieve arbitrarily small training error by running gradient descent on a large-width network, which thus stays within the NTK regime (close to initialization).

A few other early optimization references are (Simon S. Du et al. 2018) (Arora, Du, Hu, Li, and Wang 2019) (Allen-Zhu, Li, and Liang 2018). Also nearly parallel with (Jacot, Gabriel, and Hongler 2018) were (Li and Liang 2018; Simon S. Du et al. 2018).

Estimates of empirical infinite width performance are in (Arora, Du, Hu, Li, Salakhutdinov, et al. 2019) and (Novak et al. 2018).
(Various further works.) The NTK has appeared in a vast number of papers (and various papers use linearization and study the early stage of training, whether they refer to it as the NTK or not). Concurrent works giving general convergence to global minima are (Simon S. Du et al. 2018; Allen-Zhu, Li, and Liang 2018; Oymak and Soltanolkotabi 2019; Zou et al. 2018). Many works subsequently aimed to reduce the width dependence (Zou and Gu 2019; Oymak and Soltanolkotabi 2019); in the classification case, a vastly smaller width is possible (Ji and Telgarsky 2019a; Z. Chen et al. 2019). Another subsequent direction (in the regression case) was obtaining test error and not just training error bounds (Cao and Gu 2020b, 2020a; Arora, Du, Hu, Li, and Wang 2019). Lastly, another interesting point is the use of noisy gradient
desceent in some of these analyses (Allen-Zhu, Li, and Liang 2018; Z. Chen et al. 2020).
Some works use the term $F_{2}$ to refer to the kernel space we get after taking a Taylor expansion, and also constrast this with the space $F_{1}$ we get byu considering all possible neural networks (e.g., those that are a discrete sum of nodes, which can not be represented exactly with a finite-norm element of the RKHS $F_{2}$ ); this term mostly appears in papers with Francis Bach, see for instance Chizat and Bach (2020).

Remark 4.4 (scaling and temperature) Some authors including a multiplicative factor $\epsilon>0$ on the network output, meaning
$$
\frac{\epsilon}{\sqrt{m}} \sum_{j=1}^{m} a_{j} \sigma\left(w_{j}^{\top} x\right) .
$$
Considering the effect of introducing $\epsilon$ in $f_{0}$ as well, one can interpret this as having two effects:
\begin{itemize}
\item[-] Scaling down the initial random predictions $f\left(x ; W_{0}\right)=f_{0}\left(x ; W_{0}\right)$. These initial predictions are random and, without $\epsilon>0$, are of order $\mathcal{O}(1)$; it therefore takes gradient descent quite a bit of work just to zero out this initial random noise. All together, papers, deal with this random noise in effectively four ways:
\begin{itemize}
\item[(a)] using $\epsilon>0$ as described here,
\item[(b)] using "symmetric" initialization which forces $f\left(x ; W_{0}\right)=0$ in various ways,
\item[(c)] simply running more gradient descent to clear the noise, which in turn may require larger width,
\item[(d)] considering the well-separated classification setting, which does not need to fully clear the noise, but rather just "push it to one side."
\end{itemize}
\item[-] Scaling down the gradient. As such, many works which do not have $\epsilon>0$ instead use a small step size, e.g., $1 / \sqrt{m}$.
\end{itemize}
Some authors fix $\epsilon$ as a function of $m$ and consider a resulting "scaling" behavior, namely that by taking $m \rightarrow 0$, the Taylor expansion "zooms in," and this provides one explanation of the behavior of the NTK; this perspective was summarized in (Chizat and Bach 2019).

Remark 4.5 (Practical regimes) "NTK regime" or "near initialization" are not well-defined, though generally the proofs in this setup require some combination of $\left\|W-W_{0}\right\|_{\mathrm{F}}=\mathcal{O}(1)$ (or the stronger form $\left.\max _{j}\left\|\mathbf{e}_{j}^{\top}\left(W-W_{0}\right)\right\|_{2}=\mathcal{O}(1 / \sqrt{m})\right)$, and/or at most $1 / \sqrt{m}$ fraction of the activations change. In practice, these all seem to be violately almost immediately (e.g., just one or two steps of gradient descent), but still the idea captures many interesting phenomena near initialization and do not degrade with overparameterization as do other approaches.
Remark 4.6 (multi-layer case) Let $\vec{W}=\left(W_{L}, \ldots, W_{1}\right)$ denote a tuple of the parameters for each layer, whereby the Taylor expansion at initial values $\vec{W}_{0}$ now becomes
$$
x \mapsto f(x ; \vec{W})+\left\langle\vec{W}-\vec{W}_{0}, \nabla f\left(x ; \vec{W}_{0}\right)\right\rangle .
$$
The inner product with $\nabla f\left(x ; \vec{W}_{0}\right)$ decomposes over layers, giving
$$
\left\langle\vec{W}-\vec{W}_{0}, \nabla f\left(x ; \vec{W}_{0}\right)\right\rangle=\sum_{k=1}^{L}\left\langle W_{k}-W_{0, k}, \nabla_{W_{k}} f\left(x ; \vec{W}_{0}\right)\right\rangle .
$$
We will revisit this multi-layer form later when discussing kernels.

Remark 4.7 (Taylor expansion around 0) There are a few reasons why we do the Taylor expansion around initialization; the main one is that Taylor approximation improves the closer you get to the point you are approximating, another one is that bounds that scale with $\|W\|_{\mathrm{F}}$ can be re-centered to now scale with the potentially much smaller quantity $\left\|W-W_{0}\right\|_{\mathrm{F}}$, and lastly we get to invoke Gaussian concentration tools. Note however how things completely break down if we do what might initially seem a reasonable alternative: Taylor expansion around 0. Then we get
$$
f(x ; 0)+\langle\nabla f(x ; 0), W-0\rangle=\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j}\left(\sigma(0)+\sigma^{\prime}(0) x^{\top} w_{j}\right) .
$$
This is once again affine in the parameters, but it is also affine in the inputs! So we don't have any of the usual power of neural networks.

Remark 4.8 (simplification with the ReLU) If we use the ReLU $\sigma(z)=\max \{0, z\}$, then the property $\sigma(z)=z \sigma^{\prime}(z)$ (which is fine even at 0!) means
$$
\sigma\left(w_{0, j}^{\top} x\right)-\sigma^{\prime}\left(w_{0, j}^{\top} x\right) w_{0, j}^{\top} x=0,
$$
and thus $f_{0}$ as above simplifies to give
$$
\begin{aligned}
f_{0}(x ; W) & =\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j}\left(\left[\sigma\left(w_{0, j}^{\top} x\right)-\sigma^{\prime}\left(w_{0, j}\right) w_{0, j}^{\top} x\right]+\sigma^{\prime}\left(w_{0, j}\right) w_{j}^{\top} x\right) \\
& =\frac{1}{\sqrt{m}} \sum_{j=1}^{m} a_{j} \sigma^{\prime}\left(w_{0, j}\right) w_{j}^{\top} x=\left\langle\nabla f\left(x ; W_{0}\right), W\right\rangle .
\end{aligned}
$$

\subsection*{4.2 Networks near initialization are almost linear}

Our first step is to show that $f-f_{0}$ shrinks as $m$ increases, which has a few immediate consequences.
\begin{itemize}
\item[-] It gives one benefit of "overparameterization."
\item[-] It gives us an effective way to do universal approximation with small $\left\|W-W_{0}\right\|$ : we simply make $m$ as large as needed and get more functions inside our RKHS.
\end{itemize}
First we handle the case that $\sigma$ is smooth, by which we mean $\sigma^{\prime \prime}$ exists and satisfies $\left|\sigma^{\prime \prime}\right| \leq \beta$ everywhere. This is not satisfied for the ReLU, but the proof is so simple that it is a good motivator for other cases.

Proposition 4.1 If $\sigma: \mathbb{R} \rightarrow \mathbb{R}$ is $\beta$-smooth, and $\left|a_{j}\right| \leq 1$, and $\|x\|_{2} \leq 1$, then for any parameters $W, V \in \mathbb{R}^{m \times d}$,
$$
\left|f(x ; W)-f_{0}(x ; V)\right| \leq \frac{\beta}{2 \sqrt{m}}\|W-V\|_{\mathrm{F}}^{2} .
$$

Proof. By Taylor's theorem,
$$
\left|\sigma(r)-\sigma(s)-\sigma^{\prime}(s)(r-s)\right|=\left|\int_{r}^{s} \sigma^{\prime \prime}(z)(s-z) \mathrm{d} z\right| \leq \frac{\beta(r-s)^{2}}{2} .
$$

Therefore
$$
\begin{aligned}
& |f(x ; W)-f(x ; V)-\langle\nabla f(x ; V), W-V\rangle| \\
& \leq \frac{1}{\sqrt{m}} \sum_{j=1}^{m}\left|a_{j}\right| \cdot\left|\sigma\left(w_{j}^{\top} x\right)-\sigma\left(v_{j}^{\top} x\right)-\sigma^{\prime}\left(v_{j}^{\top} x\right) x^{\top}\left(w_{j}-v_{j}\right)\right| \\
& \leq \frac{1}{\sqrt{m}} \sum_{j=1}^{m} \frac{\beta\left(w_{j}^{\top} x-v_{j}^{\top} x\right)^{2}}{2} \\
& \leq \frac{\beta}{2 \sqrt{m}} \sum_{j=1}^{m}\left\|w_{j}-v_{j}\right\|^{2} \\
& =\frac{\beta}{2 \sqrt{m}}\|W-V\|_{\mathrm{F}}^{2} .
\end{aligned}
$$

Remark 4.9 The preceding lemma holds for any $W$, and doesn't even need the Gaussian structure of $W_{0}$. This is unique to this shallow case, however; producing an analogous inequality with multiple layers of smooth activations will need to use random initialization.

Now we switch to the ReLU. The proof is much more complicated, but is instructive of the general calculations one must perform frequently with the ReLU.

Remark 4.10 A multi-layer version of the following originally appared in (Allen-Zhu, Li, and Song 2018); there, the multiple layers only hurt the bound, introducing factors based on depth. Moreover, the proof is much more complicated. Due to this, we only use a straightforward single-layer version, which appeared later in (Ji, Li, and Telgarsky 2021).
Lemma 4.1 For any radius $B \geq 0$, for any fixed $x \in \mathbb{R}^{d}$ with $\|x\| \leq 1$, with probability at least $1-\delta$ over the draw of $W_{0}$, for any $W \in \mathbb{R}^{m \times d}$ with $\left\|W-W_{0}\right\|_{\mathrm{F}} \leq B$,
$$
\left|f(x ; W)-f_{0}(x ; W)\right| \leq \frac{2 B^{4 / 3}+B \ln (1 / \delta)^{1 / 4}}{m^{1 / 6}},
$$
and given any additional $V \in \mathbb{R}^{m \times d}$ with $\left\|V-W_{0}\right\|_{\mathrm{F}} \leq B$,
$$
\left|f(x ; V)-\left(f(x ; W)+\left\langle\nabla_{W} f(x ; W), V-W\right\rangle\right)\right| \leq \frac{6 B^{4 / 3}+2 B \ln (1 / \delta)^{1 / 4}}{m^{1 / 6}} .
$$

Remark 4.11 (incorrect approach) Let's see how badly things go awry if we try to brute-force the proof. By similar reasoning to the earlier ReLU simplification,
$$
\begin{aligned}
\left|f(x ; W)-f_{0}(x ; W)\right| & =\left|\langle\nabla f(x ; W), W\rangle-\left\langle\nabla f\left(x ; W_{0}\right), W\right\rangle\right| \\
& =\left\lvert\, \frac{1}{\sqrt{m}} \sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right) w_{j}^{\top} x \mid .\right.\right.
\end{aligned}
$$
A direct brute-forcing with no sensitivity to random initialization gives
$$
\left|f(x ; W)-f_{0}(x ; W)\right| \leq \frac{1}{\sqrt{m}} \sum_{j}\left\|w_{j}\right\| \leq\|W\|_{\mathrm{F}} .
$$
We can try to save a bit by using the randomness of $\left(a_{j}\right)_{j=1}^{m}$, but since Lemma 4.1 is claimed to hold for every $\left\|W-W_{0}\right\|_{\mathrm{F}} \leq B$, the argument might be complicated. Our eventual proof will only use randomness of $W_{0}$.

The proof will use the following concentration inequality.
Lemma 4.2 For any $\tau>0$ and $x \in \mathbb{R}^{d}$ with $\|x\|>0$, with probability at least $1-\delta$,
$$
\sum_{j=1}^{m} \mathbf{1}\left[\left|w_{j}^{\top} x\right| \leq \tau\|x\|\right] \leq m \tau+\sqrt{\frac{m}{2} \ln \frac{1}{\delta}} .
$$

Proof. For any row $j$, define an indicator random variable
$$
P_{j}:=\mathbf{1}\left[\left|w_{j}^{\top} x\right| \leq \tau\|x\|\right] .
$$
By rotational invariance, $P_{j}=\mathbf{1}\left[\left|w_{j, 1}\right| \leq \tau\right]$, which by the form of the Gaussian density gives
$$
\operatorname{Pr}\left[P_{j}=1\right]=\int_{-\tau}^{+\tau} \frac{1}{\sqrt{2 \pi}} e^{-z^{2} / 2} \mathrm{~d} z \leq \frac{2 \tau}{\sqrt{2 \pi}} \leq \tau .
$$
By Hoeffding's inequality, with probability at least $1-\delta$,
$$
\sum_{j=1}^{m} P_{j} \leq m \operatorname{Pr}\left[P_{1}=1\right]+\sqrt{\frac{m}{2} \ln \frac{1}{\delta}} \leq m \tau+\sqrt{\frac{m}{2} \ln \frac{1}{\delta}} .
$$

Proof of Lemma 4.1. Fix $x \in \mathbb{R}^{d}$. If $\|x\|=0$, then for any $W \in \mathbb{R}^{d}, f(x ; W)=0=f_{0}(x ; W)$, and the proof is complete; henceforth consider the case $\|x\|>0$.
The proof idea is roughly as follows. The Gaussian initialization on $W_{0}$ concentrates around a rather large shell, and this implies $\left|w_{0, j}^{\top} x\right|$ is large with reasonably high probability. If $\left\|W-W_{0}\right\|_{\mathrm{F}}$ is not too large, then $\left\|w_{j}-w_{0, j}\right\|$ must be small for most coordinates; this means that $w_{j}^{\top} x$ and $w_{0, j}^{\top} x$ must have the same sign for most $j$.
Proceeding in detail, fix a parameter $r>0$, which will be optimized shortly. Let $W$ be given with $\left\|W-W_{0}\right\| \leq B$. Define the sets
$$
\begin{aligned}
S_{1} & :=\left\{j \in[m]:\left|w_{j}^{\top} x\right| \leq r\|x\|\right\}, \\
S_{2} & :=\left\{j \in[m]:\left\|w_{j}-w_{0, j}\right\| \geq r\right\}, \\
S & :=S_{1} \cup S_{2} .
\end{aligned}
$$
By Lemma 4.2, with probability at least $1-\delta$,
$$
\left|S_{1}\right| \leq r m+\sqrt{m \ln (1 / \delta)} .
$$
On the other hand,
$$
B^{2} \geq\left\|W-W_{0}\right\|^{2} \geq \sum_{j \in S_{2}}\left\|w_{j}-w_{0, j}\right\|^{2} \geq\left|S_{2}\right| r^{2},
$$
meaning $\left|S_{2}\right| \leq B^{2} / r^{2}$. For any $j \notin S$, if $w_{j}^{\top} x>0$, then
$$
w_{0, j}^{\top} x \geq w_{j}^{\top} x-\left\|w_{j}-w_{0, j}\right\| \cdot\|x\|>\|x\|(r-r)=0,
$$
meaning $\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]=\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right]$; the case that $j \notin S$ and $w_{j}^{\top} x<0$ is analogous. Together,
$$
|S| \leq r m+\sqrt{m \ln (1 / \delta)}+\frac{B^{2}}{r^{2}} \quad \text { and } \quad j \notin S \Longrightarrow \mathbf{1}\left[w_{j}^{\top} x \geq 0\right]=\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right] .
$$

Lastly, we can finally choose $r$ to balance terms in $|S|$ : picking $r:=B^{2 / 3} / m^{1 / 3}$ gives
$$
|S| \leq(B m)^{2 / 3}+\sqrt{m \ln (1 / \delta)}+(B m)^{2 / 3} \leq m^{2 / 3}\left(2 B^{2 / 3}+\sqrt{\ln (1 / \delta)}\right) .
$$
Now that $|S|$ has been bounded, the proof considers the two different statements separately, though their proofs are similar.
\begin{itemize}
\item[1.] As in the above remark,
$$
\begin{aligned}
\left|f(x ; W)-f_{0}(x ; W)\right| & =\left|\left\langle\nabla f(x ; W)-\nabla f\left(x ; W_{0}\right), W\right\rangle\right| \\
& =\frac{1}{\sqrt{m}}\left|\sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right]\right) w_{j}^{\top} x\right| \\
& \leq \frac{1}{\sqrt{m}} \sum_{j}\left|\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right]\right| \cdot\left|w_{j}^{\top} x\right|
\end{aligned}
$$
To simplify this, as above $\left|\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right]\right|$ is only nonzero for $j \in S$. But when it is nonzero, this means $\operatorname{sgn}\left(w_{j}^{\top} x\right) \neq \operatorname{sgn}\left(w_{0, j}^{\top} x\right)$, and thus $\left|w_{j}^{\top} x\right| \leq\left|w_{j}^{\top} x-w_{0, j}^{\top} x\right|$, and together with Cauchy-Schwarz (two applications!), and the above upper bound on $|S|$ gives
$$
\begin{aligned}
\left|f(x ; W)-f_{0}(x ; W)\right| & \leq \frac{1}{\sqrt{m}} \sum_{j}\left|\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[w_{0, j}^{\top} x \geq 0\right]\right| \cdot\left|w_{j}^{\top} x\right| \\
& \leq \frac{1}{\sqrt{m}} \sum_{j \in S}\left|w_{j}^{\top} x-w_{0, j}^{\top} x\right| \\
& \leq \frac{1}{\sqrt{m}} \sum_{j \in S}\left\|w_{j}-w_{0, j}\right\| \\
& \leq \frac{1}{\sqrt{m}} \sqrt{|S|} \cdot\left\|W-W_{0}\right\|_{\mathrm{F}} \\
& \leq B \sqrt{\frac{|S|}{m}} \\
& \leq B \sqrt{\frac{2 B^{2 / 3}+\sqrt{\ln (1 / \delta)}}{m^{1 / 3}}} \\
& \leq \frac{2 B^{4 / 3}+B \ln (1 / \delta)^{1 / 4}}{m^{1 / 6}}
\end{aligned}
$$
\item[2.] Following similar reasoning,
$$
\begin{aligned}
& \left|f(x ; V)-\left(f(x ; W)+\left\langle\nabla_{W} f(x ; W), V-W\right\rangle\right)\right| \\
& =|\langle\nabla f(x ; V)-\nabla f(x ; W), V\rangle| \\
& =\frac{1}{\sqrt{m}}\left|\sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[v_{j}^{\top} x \geq 0\right]\right) v_{j}^{\top} x\right| \\
& \leq \frac{1}{\sqrt{m}}\left|\sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[v_{j}^{\top} x \geq 0\right]\right)\right| \cdot\left|w_{j}^{\top} x-v_{j}^{\top} x\right| \\
& \leq \frac{1}{\sqrt{m}}\left|\sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[v_{j}^{\top} x \geq 0\right]\right)\right| \cdot\left\|w_{j}-v_{j}\right\| .
\end{aligned}
$$
\end{itemize}

Now define $S_{3}$ analogously to $S_{2}$, but for the new matrix $V$ :
$$
S_{3}:=\left\{j \in[m]:\left\|v_{j}-w_{0, j}\right\| \geq r\right\},
$$
and additionally define
$$
S_{4}:=S_{1} \cup S_{2} \cup S_{3} .
$$
By the earlier choice of $r$ and related calculations, with probability at least $1-\delta$,
$$
|S| \leq r m+\sqrt{m \ln (1 / \delta)}+\frac{2 B^{2}}{r^{2}} \leq m^{2 / 3}\left(3 B^{2 / 3}+\sqrt{\ln (1 / \delta)}\right) .
$$
Plugging this back in and continuing as before,
$$
\begin{aligned}
|\langle\nabla f(x ; V)-\nabla f(x ; W), V\rangle| & \leq \frac{1}{\sqrt{m}}\left|\sum_{j} a_{j}\left(\mathbf{1}\left[w_{j}^{\top} x \geq 0\right]-\mathbf{1}\left[v_{j}^{\top} x \geq 0\right]\right)\right| \cdot\left\|w_{j}-v_{j}\right\| . \\
& \leq \frac{1}{\sqrt{m}} \sum_{j \in S_{4}}\left\|w_{j}-v_{j}\right\|_{\mathrm{F}} \\
& \leq \frac{1}{\sqrt{m}} \sqrt{\left|S_{4}\right|\|V-W\|_{\mathrm{F}}} \\
& \leq 2 B \sqrt{\frac{3 B^{2 / 3}+\sqrt{\ln (1 / \delta)}}{m^{1 / 3}}} \\
& \leq \frac{6 B^{4 / 3}+2 B \ln (1 / \delta)^{1 / 4}}{m^{1 / 6}} .
\end{aligned}
$$

\subsection*{4.3 Properties of the kernel at initialization}

So far, we've said that $f-f_{0}$ is small when the width is large. Now we will focus on $f_{0}$, showing that it is a large class of functions; thus, when the width is large, $f$ obtained with small $\left\|W-W_{0}\right\|_{\mathrm{F}}$ can also capture many functions.

Remark 4.12 (kernel view) This analysis will take the kernel/RKHS view of $f_{0}$. The amount that this perspective appears varies by treatments near initialization, including papers which never explicitly use any kernel concepts. In the original paper giving the name "NTK" (Jacot, Gabriel, and Hongler 2018), only $f_{0}$ (and not $f$ ) was considered, indeed in the multi-layer case, and in the infinite-width case, using a Gaussian process with a kernel given as here. We won't use this perspective here.
To start, let us see how to define a kernel. In the standard kernel setup, the kernel can be written
as the inner product between feature mappings for two data points:
$$
\begin{aligned}
k_{m}\left(x, x^{\prime}\right) & :=\left\langle\nabla f\left(x ; W_{0}\right), \nabla f\left(x^{\prime} ; W_{0}\right)\right\rangle \\
& =\left\langle\left[\begin{array}{cc}
\longleftarrow & a_{1} x^{\top} \sigma^{\prime}\left(w_{1,0}^{\top} x\right) / \sqrt{m} \\
\vdots & \longrightarrow \\
\longleftarrow & a_{m} x^{\top} \sigma^{\prime}\left(w_{m, 0}^{\top} x\right) / \sqrt{m}
\end{array}\right],\left[\begin{array}{ccc}
\longleftarrow & a_{1}\left(x^{\prime}\right)^{\top} \sigma^{\prime}\left(w_{1,0}^{\top} x^{\prime}\right) / \sqrt{m} & \longrightarrow \\
\vdots & a_{m}\left(x^{\prime}\right)^{\top} \sigma^{\prime}\left(w_{m, 0}^{\top} x^{\prime}\right) / \sqrt{m} & \longrightarrow
\end{array}\right]\right\rangle \\
& =\frac{1}{m} \sum_{j=1}^{m} a_{j}^{2}\left\langle x \sigma^{\prime}\left(w_{j, 0}^{\top} x\right), x^{\prime} \sigma^{\prime}\left(w_{j, 0}^{\top} x^{\prime}\right)\right\rangle \\
& =x^{\top} x^{\prime}\left[\frac{1}{m} \sum_{j=1}^{m} \sigma^{\prime}\left(w_{j, 0}^{\top} x\right) \sigma^{\prime}\left(w_{j, 0}^{\top} x^{\prime}\right)\right] .
\end{aligned}
$$
This gives one justification of the $1 / \sqrt{m}$ factor: now this kernel is an average and not a sum, and we should expect it to have a limit as $m \rightarrow \infty$. To this end, and noting that the rows $\left(w_{0, j}^{\top}\right)_{j=1}^{m}$ are iid, then each term of the summation is iid, so by the SLLN, almost surely
$$
k_{m}\left(x, x^{\prime}\right) \xrightarrow{m \rightarrow \infty} k\left(x, x^{\prime}\right):=x^{\top} x^{\prime} \underset{w}{\mathbb{E}}\left[\sigma^{\prime}\left(w^{\top} x\right) \sigma^{\prime}\left(w^{\top} x^{\prime}\right)\right] .
$$
In homework we will (a) provide a more explicit form as dot product kernel, and (b) bound the difference exactly. [ mjt ®: add explicit ref.]

For now, let us calculate the closed form for the ReLU; let's do this geometrically. [ mjt ®: need to include picture proof]
\begin{itemize}
\item[-] Consider the plane spanned by $x$ and $x^{\prime}$. Since projections of standard Gaussians are again standard Gaussians, we can consider a Gaussian random vector $v \in \mathbb{R}^{2}$ in this plane.
\item[-] The integrand in the expectation is 1 iff $v^{\top} x \geq 0$ and $v^{\top} x^{\prime} \geq 0$. Since $\|v\|$ does not affect these expressions, we can simplify $v \in \mathbb{R}^{2}$ further to be sampled uniformly from the surface of the sphere.
\item[-] Suppose $\|x\|=1=\left\|x^{\prime}\right\|$, and define $\theta:=\arccos \left(x^{\top} x^{\prime}\right)$; then the integrand is 1 if $v$ has positive inner product with both $x$ and $x^{\prime}$, which has probability
$$
\frac{\pi-\theta}{2 \pi} .
$$
\end{itemize}
Together, still using $\|x\|=1=\left\|x^{\prime}\right\|$,
$$
k\left(x, x^{\prime}\right)=x^{\top} x^{\prime} \underset{w}{\mathbb{E}} \mathbf{1}\left[w^{\top} x \geq 0\right] \cdot \mathbf{1}\left[w^{\top} x^{\prime} \geq 0\right]=x^{\top} x^{\prime}\left(\frac{\pi-\arccos \left(x^{\top} x^{\prime}\right)}{2 \pi}\right) .
$$

Remark 4.13 (multi-layer kernel) Let's revisit the multi-layer case, and develop the multilayer kernel. Suppose the width of every layer except the final one is $m$, specifically $W_{1} \in \mathbb{R}^{m \times d}$, and $W_{L} \in \mathbb{R}^{1 \times m}$, and otherwise $W_{i} \in \mathbb{R}^{m \times m}$. Then the kernel also decomposes over layers, giving
$$
\begin{aligned}
\tilde{k}_{m}\left(x, x^{\prime}\right) & :=\left\langle\nabla f\left(x ; \vec{W}_{0}\right), \nabla f\left(x^{\prime} ; \vec{W}_{0}\right)\right\rangle \\
& :=\sum_{i=1}^{L}\left\langle\nabla_{W_{i}} f\left(x ; \vec{W}_{0}\right), \nabla_{W_{i}} f\left(x^{\prime} ; \vec{W}_{0}\right)\right\rangle .
\end{aligned}
$$

It is not clear how powerful this representation is, and if it is fundamentally more powerful than the single-layer version. On the one hand, it decomposes over layers and is thus a sum (and not composition) of kernels; on the other hand, each layer does work with the forward mapping of previous layers. There is some work on this topic, though it is far from closing the question (Bietti and Bach 2020); meanwhile, the linearization inequalities in section 4.2 seemingly degrade with depth, so the tradeoffs could be intricate, and also could put serious question on how much the early phase near initialization is relevant in practice.
Remark 4.14 (kernel of Taylor expansion at 0) Let's also revisit the Taylor expansion at 0, but now with kernels. Before, we noted that the feature expansion is linear, rather than non-linear, in the data:
$$
\nabla f(x ; 0)=\left[\begin{array}{ccc}
\leftarrow & a_{1} \sigma^{\prime}(0) x^{\top} / \sqrt{m} & \rightarrow \\
\vdots & & \\
\leftarrow & a_{m} \sigma^{\prime}(0) x^{\top} / \sqrt{m} & \rightarrow
\end{array}\right]=\frac{\sigma^{\prime}(0)}{\sqrt{m}}\left[\begin{array}{ccc}
\leftarrow & a_{1} x^{\top} & \rightarrow \\
& \vdots & \\
\leftarrow & a_{m} x^{\top} & \rightarrow
\end{array}\right] ;
$$
as mentioned before, this is in contrast to the Taylor expansion at initialization, which is nonlinear in the data. Moreover, the corresponding kernel is a rescaling of the linear kernel:
$$
\begin{aligned}
\left\langle\nabla f(x ; 0), \nabla f\left(x^{\prime} ; 0\right)\right\rangle & =\frac{\sigma^{\prime}(0)^{2}}{m}\left\langle\left[\begin{array}{ccc}
\leftarrow & a_{1} x^{\top} & \rightarrow \\
& \vdots & \\
\leftarrow & a_{m} x^{\top} & \rightarrow
\end{array}\right],\left[\begin{array}{ccc}
\leftarrow & a_{1}\left(x^{\prime}\right)^{\top} & \rightarrow \\
& \vdots & \\
\leftarrow & a_{m}\left(x^{\prime}\right)^{\top} & \rightarrow
\end{array}\right]\right\rangle \\
& =\frac{\sigma^{\prime}(0)^{2}}{m} \sum_{j=1}^{m} a_{j}^{2} x^{\top} x^{\prime}=\sigma^{\prime}(0)^{2} x^{\top} x^{\prime} .
\end{aligned}
$$
Now let's return to the task of assessing how many functions we can represent near initialization. For this part, we will fix one degree of freedom in the data to effectively include a bias term; this is not necessary, but gives a shorter proof by reducing to standard kernel approximation theorems. We will show that this class is a universal approximator. Moreover $\|W-V\|$ will correspond to the RKHS norm, thus by making the width large, we can approximate elements of this large RKHS arbitrarily finely.

Proceeding in detail, first let's define our domain
$$
\mathcal{X}:=\left\{x \in \mathbb{R}^{d}:\|x\|=1, x_{d}=1 / \sqrt{2}\right\},
$$
and our predictors
$$
\mathcal{H}:=\left\{x \mapsto \sum_{j=1}^{m} \alpha_{j} k\left(x, x_{j}\right): m \geq 0, \alpha_{j} \in \mathbb{R}, x_{j} \in \mathcal{X}\right\} .
$$
This might look fancy, but is the same as the functions we get by starting with $x \mapsto$ $\left\langle\nabla f\left(x ; W_{0}\right), W-W_{0}\right\rangle$ and allowing the width to go to infinity, and $\left\|W-W_{0}\right\|$ be arbitrarily large; by the results in section 4.2, we can always choose an arbitrarily large width so that $f-f_{0} \approx 0$ even when $\left\|W-W_{0}\right\|$ is large, and we will also show that large width approximates infinite width in the homework. As such, it suffices to show that $\mathcal{H}$ is a universal approximator over $\mathcal{X}$.

Theorem $4.1 \mathcal{H}$ is a universal approximator over $\mathcal{X}$; that is to say, for every continuous $g: \mathbb{R}^{d} \rightarrow \mathbb{R}$ and every $\epsilon>0$, there exists $h \in \mathcal{H}$ with $\sup _{x \in \mathcal{X}}|g(x)-h(x)| \leq \epsilon$.

Remark 4.15 The use of a bias is only to conveniently reduce to an existing result about kernels which are universal approximators. This result is stated over full-dimensional sets, and for this case the bias seems necessary. However, if we restrict to $\|x\|=1$, the bias should not be necessary, though none of these automatic kernel theorems seem to apply (Notes to chapter 4, Steinwart and Christmann 2008).

Proof. Consider the set $U:=\left\{u \in \mathbb{R}^{d-1}:\|u\|^{2} \leq 1 / 2\right\}$, and the kernel function
$$
k\left(u, u^{\prime}\right):=f\left(u^{\top} u^{\prime}\right), \quad f(z):=\frac{(z+1 / 2)}{2}-\frac{(z+1 / 2) \arccos (z+1 / 2)}{2 \pi} .
$$
We will show that this kernel is a universal approximator over $U$, which means it is also a universal approximator on its boundary $\left\{u \in \mathbb{R}^{d-1}:\|u\|^{2}=1 / 2\right\}$, and thus the kernel
$$
\left(x, x^{\prime}\right) \mapsto \frac{x^{\top} x^{\prime}}{\pi}-\frac{x^{\top} x^{\prime}}{\arccos \left(x^{\top} x^{\prime}\right)} 2 \pi
$$
is a universal approximator over $\mathcal{X}$.
Going back to the original claim, first note that arccos has the Maclaurin series
$$
\arccos (z)=\frac{\pi}{2}-\sum_{k \geq 0} \frac{(2 k)!}{2^{2 k}(k!)^{2}}\left(\frac{z^{2 k+1}}{2 k+1}\right),
$$
which is convergent for $z \in[-1,+1]$. From here, it can be checked that $f$ has a Maclaurin series where every term is not only nonzero, but positive (adding the bias ensured this). This suffices to ensure that $k$ is a universal approximator (Corollary 4.57, Steinwart and Christmann 2008).

We have not quite closed the loop, as we have not combined the pieces to show that for any continuous function $g$, we can select a large width $m$ and $W$ so that $g \approx f_{0}(\cdot ; W) \approx f(\cdot ; W)$, but we've done most of the work, and a few remaining steps will be in homework. For a direct argument about this using a different approach based on (Barron 1993), see (Ji, Telgarsky, and Xian 2020).

\section*{5 Benefits of depth}

So far we have given no compelling presentation of depth; in particular we have not justified the high depths used in practice.

In this section, we will give constructions of interesting functions by deep networks which can not be approximated by polynomially-sized shallow networks. These are only constructions, and it is unlikely these network structure are found by gradient descent and other practical methods, so the general question of justifying the high depth and particular architectures used in practice is still open.

There are four subsections to these notes.
\begin{itemize}
\item[1.] First we will construct a simple piecewise-affine function, $\Delta: \mathbb{R} \rightarrow \mathbb{R}$, which will be our building block of more complex behavior. When $\Delta$ is composed with itself, it builds complexity exponentially fast in a variety of natural notions (e.g., exponentially many copies of itself).
\item[2.] Then we will show that $\Delta^{L^{2}}$ can be easily written as a deep but constant width network,
\end{itemize}
\begin{itemize}
\item[] whereas a shallow network needs exponential width even for approximation within a constant.
\item[3.] Then we will use $\Delta^{L}$ to approximate $x^{2}$; this is meaningful because it leadsto many other approximations, and may seem more natural than $\Delta^{L}$.
\item[4.] Lastly we will use $x^{2}$ to approximate polynomials and Taylor expansions (Sobolev spaces).
\end{itemize}

\subsection*{5.1 The humble $\Delta$ mapping.}

Consider the $\Delta$ function:
$$
\Delta(x)=2 \sigma_{\mathrm{r}}(x)-4 \sigma_{\mathrm{r}}(x-1 / 2)+2 \sigma_{\mathrm{r}}(x-1)= \begin{cases}2 x & x \in[0,1 / 2), \\ 2-2 x & x \in[1 / 2,1), \\ 0 & \text { otherwise } .\end{cases}
$$
How does $\Delta$ look? And how about $\Delta^{2}:=\Delta \circ \Delta$ ? And $\Delta^{3}$ ? [ mjt : Picture drawn in class; figures forthcoming.]

The pattern is that $\Delta^{L}$ has $2^{L-1}$ copies of it self, uniformly shrunk down. In a sense, complexity has increased exponentially as a function of the the number of nodes and layers (both $\mathcal{O}(L)$ ). Later, it will matter that we not only have many copies, but that they are identical (giving uniform spacing). For now, here's one way to characerize this behavior.

Let $\langle x\rangle=x-\lfloor x\rfloor$ denote fractional part.
Proposition 5.1 Let $\langle x\rangle:=x-\lfloor x\rfloor$ denote the fractional part of $x \in \mathbb{R}$. Then
$$
\Delta^{L}(x)=\Delta\left(\left\langle 2^{L-1} x\right\rangle\right)=\Delta\left(2^{L-1} x-\left\lfloor 2^{L-1} x\right\rfloor\right) .
$$

Remark 5.1 (applications of $\Delta$ )
\begin{itemize}
\item[-] $\Delta^{L}$ creates $2^{L}$ (forward and backward) copies of its input, and thus is generally useful to replicate its input.
\item[-] Parity on the hypercube in dimension $d=2^{L}: \prod_{i=1}^{d} x_{i}=\Delta^{L-1}\left(\frac{d+\sum_{i} x_{i}}{2 d}\right)$.
\item[-] We'll use $\Delta$ when constructing $(x, y) \mapsto x y$.
\item[-] Digit extraction! (Which appears a lot in deep network lower and upper bounds!) (See also the Turing machine constructions in (Siegelmann and Sontag 1994, Figure 3) and elsewhere.)
\end{itemize}

Remark 5.2 (bibliography) I'm not sure what to cite for the study of the iterated composition $\Delta^{L}$ and its interesting properties. The perspective here is the one from (Telgarsky 2015, 2016), but probably it exists somewhere earlier. E.g., $\Delta^{L}$ is similar to iterated applications of the logistic map in dynamical systems, which was studied at latest in the 1940s.

Proof of Proposition 5.1. The proof proceeds by induction on $L=i$.
For the base case $i=1$, if $x \in[0,1)$ then directly
$$
\Delta^{1}(x)=\Delta(x)=\Delta(\langle x\rangle)=\Delta\left(\left\langle 2^{0} x\right\rangle\right),
$$
whereas $x=1$ means $\Delta^{1}(x)=\Delta(0)=\Delta\left(\left\langle 2^{0} x\right\rangle\right)$.
For the inductive step, consider $\Delta^{i+1}$. The proof can proceed by peeling individual $\Delta$ from the left or from the right; the choice here is to peel from the right. Consider two cases.
\begin{itemize}
\item[-] If $x \in[0,1 / 2]$,
$$
\Delta^{i+1}(x)=\Delta^{i}(\Delta(x))=\Delta^{i}(2 x)=\Delta\left(\left\langle 2^{i-1} 2 x\right\rangle\right)=\Delta\left(\left\langle 2^{i} x\right\rangle\right) .
$$
\item[-] If $x \in(1 / 2,1]$, now additionally using a reflection property of $\Delta$ (namely $\Delta(z)=\Delta(1-z)$ for $z \in[0,1]$ ),
$$
\begin{aligned}
\Delta^{i+1}(x) & =\Delta^{i}(\Delta(x))=\Delta^{i}(2-2 x) \\
& =\Delta^{i-1}(\Delta(2-2 x))=\Delta^{i-1}(\Delta(1-(2-2 x)))=\Delta^{i}(2 x-1) \\
& =\Delta\left(\left\langle 2^{i} x-2^{i-1}\right\rangle\right)=\Delta\left(\left\langle 2^{i} x\right\rangle\right) .
\end{aligned}
$$
(If $i=1$, use $\Delta^{1-1}(x)=x$.)
\end{itemize}

Remark 5.3 (how many ReLU?) Generally we won't care about inputs outside [0,1], and can use two ReLUs in place of the three in the definition. But we're taking a linear combination, so the simplest way to write it is with two ReLU in one layer, then a separate ReLU layer with the linear combination. For $\Delta^{L}$ we can be careful and stack and compress further, but that approach is not followed here.

\subsection*{5.2 Separating shallow and deep networks}

This section will establish the following separation between constant-width deep networks and subexponential width shallow networks.
Theorem 5.1 ((Telgarsky 2015, 2016)) For any $L \geq 2 . f=\Delta^{L^{2}+2}$ is a ReLU network with $3 L^{2}+6$ nodes and $2 L^{2}+4$ layers, but any ReLU network $g$ with $\leq 2^{L}$ nodes and $\leq L$ layers can not approximate it:
$$
\int_{[0,1]}|f(x)-g(x)| \mathrm{d} x \geq \frac{1}{32} .
$$

Remark 5.4 (why $L_{1}$ metric?) Previously, we used $L_{2}$ and $L_{\infty}$ to state good upper bounds on approximation; for bad approximation, we want to argue there is a large region where we fail, not just a few points, and that's why we use an $L_{1}$ norm.

To be able to argue that such a large region exists, we don't just need the hard function $f=\Delta^{L^{2}+2}$ to have many regions, we need them to be regularly spaced, and not bunch up. In particular, if we replaced $\Delta$ with the similar function $4 x(1-x)$, then this proof would need to replace $\frac{1}{32}$ with something decreasing with $L$.

Proof plan for Theorem 5.1 ((Telgarsky 2015, 2016)):
\begin{itemize}
\item[1.] (Shallow networks have low complexity.) First we will upper bound the number of oscillations in ReLU networks. The key part of the story is that oscillations will grow polynomially in width, but exponentially in depth. [ mjt ®: give explicit lemma ref]
\end{itemize}
\begin{itemize}
\item[2.] (There exists a regular, high complexity deep network.) Then we will show there exists a function, realized by a slightly deeper network, which has many oscillations, which are moreover regularly spaced. The need for regular spacing will be clear at the end of the proof. We have already handled this part of the proof: the hard function is $\Delta^{L^{2}+2}$.
\item[3.] Lastly, we will use a region-counting argument to combine the preceding two facts to prove the theorem. This step would be easy for the $L_{\infty}$ norm, and takes a bit more effort for the $L_{1}$ norm.
\end{itemize}

Remark 5.5 (bibliographic notes) Theorem 5.1 ((Telgarsky 2015, 2016)) was the earliest proof showing that a deep network can not be approximated by a reasonably-sized shallow network, however prior work showed a separation for exact representation of deep sum-product networks as compared with shallow ones (Bengio and Delalleau 2011). A sum-product network has nodes which compute affine transformations or multiplications, and thus a multi-layer sum-product network is a polynomial, and this result, while interesting, does not imply a ReLU separation.
As above, step 1 of the proof upper bounds the total possible number of affine pieces in a univariate network of some depth and width, and step 2 constructs a deep function which roughly meets this bound. Step 1 can be generalized to the multivariate case, with reasoning similar to the VC-dimension bounds in section 17. A version of step 2 appeared in prior work but for the multivariate case, specifically giving a multivariate-input network with exponentially many affine pieces, using a similar construction (Montúfar et al. 2014). A version of step 2 also appeared previous as a step in a proof that recurrent networks are Turing complete, specifically a step used to perform digit extraction (Siegelmann and Sontag 1994, Figure 3).

Proceeding with the proof, first we want to argue that shallow networks have low complexity. Our notion of complexity is simply the number of affine pieces.

Definition 5.1 For any univariate function $f: \mathbb{R} \rightarrow \mathbb{R}$, let $N_{A}(f)$ denote the number of affine pieces of $f$ : the minimum cardinality (or $\infty$ ) of a partition of $\mathbb{R}$ so that $f$ is affine when restricted to each piece.

Lemma 5.1 Let $f: \mathbb{R} \rightarrow \mathbb{R}$ be a ReLU network with $L$ layers of widths $\left(m_{1}, \ldots, m_{L}\right)$ with $m=\sum_{i} m_{i}$.
\begin{itemize}
\item[-] Let $g: \mathbb{R} \rightarrow \mathbb{R}$ denote the output of some node in layer $i$ as a function of the input. Then the number of affine pieces $N_{A}(g)$ satisfies
$$
N_{A}(g) \leq 2^{i} \prod_{j<i} m_{j} .
$$
\begin{itemize}
\item[-] $N_{A}(f) \leq\left(\frac{2 m}{L}\right)^{L}$.
\end{itemize}
\end{itemize}

Remark 5.6 Working with the ReLU really simplifies this reasoning!
Our proof will proceed by induction, using the following combination rules for piecewise affine functions.

Lemma 5.2 Let functions $f, g,\left(g_{1}, \ldots, g_{k}\right)$, and scalars $\left(a_{1}, \ldots, a_{k}, b\right)$ be given.
\begin{itemize}
\item[1.] $N_{A}(f+g) \leq N_{A}(f)+N_{A}(g)$.
\end{itemize}
\begin{itemize}
\item[2.] $N_{A}\left(\sum_{i} a_{i} g_{i}+b\right) \leq \sum_{i} N_{A}\left(g_{i}\right)$.
\item[3.] $N_{A}(f \circ g) \leq N_{A}(f) \cdot N_{A}(g)$.
\item[4.] $N_{A}\left(x \mapsto f\left(\sum_{i} a_{i} g_{i}(x)+b\right)\right) \leq N_{A}(f) \sum_{i} N_{A}\left(g_{i}\right)$.
\end{itemize}

Remark 5.7 This immediately hints a "power of composition": we increase the "complexity" multiplicatively rather than additively!
Remark 5.8 It is natural and important to wonder if this exponential increase is realized in practice. Preliminary work reveals that, at least near initialization, the effective number of pieces is much smaller (Hanin and Rolnick 2019).

Proof of Lemma 5.2.
\begin{itemize}
\item[1.] Draw $f$ and $g$, with vertical bars at the right boundaries of affine pieces. There are $\leq N_{A}(f)+N_{A}(g)-1$ distinct bars, and $f+g$ is affine between each adjacent pair of bars.
\item[2.] $N_{A}\left(a_{i} g_{i}\right) \leq N_{A}\left(g_{i}\right)$ (equality if $a_{i} \neq 0$ ), thus induction with the preceding gives $N_{A}\left(\sum_{i} a_{i} g_{i}\right)=\sum_{i} N_{A}\left(g_{i}\right)$, and $N_{A}$ doesn't change with addition of constants.
\item[3.] Let $P_{A}(g)$ denote the pieces of $g$, and fix some $U \in P_{A}(g) ; g$ is a fixed affine function along $U . U$ is an interval, and consider the pieces of $f_{\mid g(U)}$; for each $T \in P_{A}\left(f_{\mid g(U)}\right), f$ is affine, thus $f \circ g$ is affine (along $U \cap g_{\mid U}^{-1}(T)$ ), and the total number of pieces is
$$
\sum_{U \in P_{A}(g)} N_{A}\left(f_{\mid g(U)}\right) \leq \sum_{U \in P_{A}(g)} N_{A}(f) \leq N_{A}(g) \cdot N_{A}(f) .
$$
\item[4.] Combine the preceding two.
\end{itemize}

Remark 5.9 The composition rule is hard to make tight: the image of each piece of $g$ must hit all intervals of $f!$ This is part of the motivation for the function $\Delta$, which essentially meets this bound with every composition.

Proof of Lemma 5.1.
To prove the second from the first, $N_{A}(f) \leq 2^{L} \prod_{j \leq L} m_{j}$,
$$
\prod_{j \leq L} m_{j}=\exp \sum_{j \leq L} \ln m_{j}=\exp \frac{1}{L} \sum_{j \leq L} L \ln m_{j} \leq \exp L \ln \frac{1}{L} \sum_{j \leq L} m_{j}=\left(\frac{m}{L}\right)^{L} .
$$
For the first, proceed by induction on layers. Base case: layer 0 mapping the data with identity, thus $N_{A}(g)=1$. For the inductive step, given $g$ in layer $i+1$ which takes $\left(g_{1}, \ldots, g_{m_{i}}\right)$ from the previous layer as input,
$$
\begin{aligned}
N_{A}(g) & =N_{A}\left(\sigma\left(b+\sum_{j} a_{j} g_{j}\right)\right) \leq 2 \sum_{j=1}^{m_{i}} N_{A}\left(g_{j}\right) \\
& \leq 2 \sum_{j=1}^{m_{i}} 2^{i} \prod_{k<i} m_{k}=2^{i+1} m_{i} \cdot \prod_{k<i} m_{k} .
\end{aligned}
$$
This completes part 1 of our proof plan, upper bounding the number of affine pieces polynomially in width and exponentially in depth.

The second part of the proof was to argue that $\Delta^{L}$ gives a high complexity, regular function: we already provided this in Proposition 5.1, which showed that $\Delta^{L}$ gives exactly $2^{L-1}$ copies of $\Delta$, each
shrunken uniformly by a factor of $2^{L-1}$.
The third part is a counting argument which ensures the preceding two imply the claimed separation in $L_{1}$ distance; details are as folllows.

\begin{figure}
\captionsetup{labelformat=empty}
\caption{Proof of Theorem 5.1 ((Telgarsky 2015, 2016)).}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-038.jpg?height=860&width=1597&top_left_y=493&top_left_x=269}
\end{figure}
The proof proceeds by "counting triangles."
\begin{itemize}
\item[-] Draw the line $x \mapsto 1 / 2$ (as in the figure). The "triangles" are formed by seeing how this line intersects $f=\Delta^{L^{2}+2}$. There are $2^{L^{2}+1}$ copies of $\Delta$, which means $2^{L^{2}+2}-1$ (half-)triangles since we get two (half-)triangles for each $\Delta$ but one is lost on the boundary of [0, 1]. Each (half-)triangle has area $\frac{1}{4} \cdot \frac{1}{2^{L^{2}+2}}=2^{-L^{2}-4}$.
\item[-] We will keep track of when $g$ passes above and below this line; when it is above, we will count the triangles below; when it is above, we'll count the triangles below. Summing the area of these triangles forms a lower bound on $\int_{[0,1]}|f-g|$.
\item[-] Using the earlier lemma, $g$ has $N_{A}(g) \leq\left(2 \cdot 2^{L} / L\right)^{L} \leq 2^{L^{2}}$.
\item[-] For each piece, we shouldn't count the triangles at its right endpoint, or if it crosses the line, and we also need to divide by two since we're only counting triangles on one side; together
\end{itemize}
$$
\begin{aligned}
\int_{[0,1]}|f-g| & \geq[\text { number surviving triangles }] \cdot[\text { area of triangle }] \\
& \geq \frac{1}{2}\left[2^{L^{2}+2}-1-2 \cdot 2^{L^{2}}\right] \cdot\left[2^{-L^{2}-4}\right] \\
& =\frac{1}{2}\left[2^{L^{2}+1}-1\right] \cdot\left[2^{-L^{2}-4}\right] \\
& \geq \frac{1}{32} .
\end{aligned}
$$

\section*{Remark 5.10 (other depth separations)}
\begin{itemize}
\begin{itemize}
\item[-] Our construction was univariate. Over $\mathbb{R}^{d}$, there exist ReLU networks with poly $(d)$ notes
\end{itemize}
\end{itemize}
\begin{itemize}
\item[] in 2 hidden layers which can not be approximated by 1-hidden-layer networks unless they have $\geq 2^{d}$ nodes (Eldan and Shamir 2015).
\begin{itemize}
\item[-] The 2-hidden-layer function is approximately radial; we also mentioned that these functions are difficult in the Fourier material; the quantity $\int\|w\| \cdot|\hat{f}(w)| \mathrm{d} w$ is generally exponential in dimension for radial functions.
\item[-] The proof by (Eldan and Shamir 2015) is very intricate; if one adds the condition that weights have subexponential size, then a clean proof is known (Daniely 2017).
\item[-] Other variants of this problem are open; indeed, there is recent evidence that separating constant depth separations is hard, in the sense of reducing to certain complexity theoretic questions (Vardi and Shamir 2020).
\end{itemize}
\item[-] A variety of works consider connections to tensor approximation and sum product networks (Cohen and Shashua 2016; Cohen, Sharir, and Shashua 2016).
\item[-] Next we will discuss the approximation of $x^{2}$.
\end{itemize}

\subsection*{5.3 Approximating $x^{2}$}

Why $x^{2}$ ?
\begin{itemize}
\item[-] Why it should be easy: because $x^{2}=\int_{0}^{\infty} 2 \sigma(x-b) \mathrm{d} b$, so we need only to uniformly place ReLUs.
\begin{itemize}
\item[-] We'll use an approximate construction due to (Yarotsky 2016). It will need only poly $\log (1 / \epsilon)$ nodes and depth to $\epsilon$-close!
\item[-] By contrast, our shallow univariate approximation theorems needed $1 / \epsilon$ nodes.
\end{itemize}
\item[-] Why we care: with $x^{2}$, polarization gives us multiplication:
$$
x y=\frac{1}{2}\left((x+y)^{2}-x^{2}-y^{2}\right) .
$$
From that, we get monomials, polynomials, Taylor expansions.
\end{itemize}

Remark 5.11 (bibliographic notes) The ability to efficiently approximate $x \mapsto x^{2}$, and consequences of this, was observed nearly in parallel by a few authors; in addition to (Yarotsky 2016) as mentioned above (whose approach is roughly followed here), in parallel was the work of (Safran and Shamir 2016), and slightly later the result was also discovered by (Rolnick and Tegmark 2017), all of these with differing perspectives and proofs.
Define $S_{i}:=\left(\frac{0}{2^{i}}, \frac{1}{2^{i}}, \ldots, \frac{2^{i}}{2^{i}}\right)$; let $h_{i}$ be the linear interpolation of $x^{2}$ on $S_{i}$.
![](https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-040.jpg?height=410&width=412&top_left_y=274&top_left_x=293)
![](https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-040.jpg?height=409&width=410&top_left_y=275&top_left_x=834)
![](https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-040.jpg?height=409&width=411&top_left_y=275&top_left_x=1377)

Thus:
\begin{itemize}
\item[-] $h_{i}=h_{i+1}$ on $S_{i}$.
\item[-] For $x \in S_{i+1} \backslash S_{i}$, defining $\epsilon=2^{-i-1}$,
$$
\begin{aligned}
h_{i}(x)-h_{i+1}(x) & =\frac{1}{2}\left(h_{i}(x-\epsilon)+h_{i}(x+\epsilon)\right)-h_{i+1}(x) \\
& =\frac{1}{2}\left((x-\epsilon)^{2}+(x+\epsilon)^{2}\right)-x^{2}=\epsilon^{2} .
\end{aligned}
$$
Key point: no dependence on $x$ !
\item[-] Thus, for any $x \in S_{i+1}$,
$$
h_{i+1}(x)=h_{i}(x)-\frac{1}{4^{i+1}} \mathbf{1}\left[x \in S_{i+1} \backslash S_{i}\right]
$$
\end{itemize}
![](https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-040.jpg?height=105&width=383&top_left_y=1456&top_left_x=388)
![](https://cdn.mathpix.com/cropped/dac6fbb3-2736-4325-8727-251b9c48a8bc-040.jpg?height=103&width=381&top_left_y=1456&top_left_x=899)
\begin{itemize}
\item[-] Since $h_{i+1}$ linearly interpolates, then $h_{i+1}-h_{i}$ must also linearly interpolate. The linear interpolation of $\mathbf{1}\left[x \in S_{i+1} \backslash S_{i}\right]$ is $\Delta^{i+1}!$ Thus
$$
h_{i+1}=h_{i}-\frac{\Delta^{i+1}}{4^{i+1}} .
$$
\item[-] Since $h_{0}(x)=x$, then $h_{i}(x)=x-\sum_{j=1}^{i} \frac{\Delta^{j}(x)}{4^{j}}$.
\end{itemize}

Theorem 5.2 (roughly following (Yarotsky 2016))
\begin{itemize}
\begin{itemize}
\item[1.] $h_{i}$ is the piecewise-affine interpolation of $x^{2}$ along [0, 1] with interpolation points $S_{i}$.
\item[2.] $h_{i}$ can be written as a ReLU network consisting of $2 i$ layers and $3 i$ nodes using "skip connections," or a pure ReLU network with $2 i$ layers and $4 i$ nodes.
\item[3.] $\sup _{x \in[0,1]}\left|h_{i}(x)-x^{2}\right| \leq 4^{-i-1}$.
\item[4.] Any ReLU network $f$ with $\leq L$ layers and $\leq N$ nodes satisfies
$$
\int_{[0,1]}\left(f(x)-x^{2}\right)^{2} \mathrm{~d} x \geq \frac{1}{5760(2 N / L)^{4 L}} .
$$
\end{itemize}
\end{itemize}

Remark 5.12
\begin{itemize}
\begin{itemize}
\item[-] Can interpret as: $\mathcal{O}(\ln (1 / \epsilon))$ layers are necessary and sufficient if we want size $\mathcal{O}(\ln (1 / \epsilon))$. [ mjt ®: i need to do this explicitly]
\item[-] Last one can be beefed up to a lower bound against strongly convex functions.
\end{itemize}
\end{itemize}

Proof.
\begin{itemize}
\item[1.] The interpolation property comes from construction/definition.
\item[2.] Since $h_{i}=x-\sum_{j=1}^{i} \frac{\Delta^{j}}{4^{j}}$ and since $\Delta^{j}$ requires 3 nodes and 2 layers for each new power, a worst case construction would need $2 i$ layers and $3 \sum_{j \leq i} j=\mathcal{O}\left(i^{2}\right)$ nodes, but we can reuse individual $\Delta$ elements across the powers, and thus need only $3 i$, though the network has "skip connections" (in the ResNet sense); alternatively we can replace the skip connections with a single extra node per layer which accumulates the output, or rather after layer $j$ outputs $h_{j}$, which suffices since $h_{j+1}-h_{j}=\Delta^{j+1} / 4^{j+1}$.
\item[3.] Fix $i$, and set $\tau:=2^{-i}$, meaning $\tau$ is the distance between interpolation points. The error between $x^{2}$ and $h_{i}$ is thus bounded above by
$$
\begin{aligned}
& \sup _{x \in[0,1-\tau] z \in[0, \tau]} \sup _{z \in x^{2}} \frac{\tau-z}{\tau}\left(x^{2}\right)+\frac{z}{\tau}(x+\tau)^{2}-(x+z)^{2} \\
& =\frac{1}{\tau} \sup _{x \in[0,1-\tau]} \sup _{z \in[0, \tau]} 2 x z \tau+z \tau^{2}-2 x z \tau-\tau z^{2} \\
& =\frac{1}{4 \tau} \sup _{x \in[0,1-\tau]} \frac{\tau^{3}}{4}=\frac{\tau^{2}}{4}=4^{-i-1} .
\end{aligned}
$$
\item[4.] By a bound from last lecture, $N_{A}(f) \leq(2 N / L)^{L}$. Using a symbolic package to differentiate, for any interval $[a, b]$,
$$
\min _{(c, d)} \int_{[a, b]}\left(x^{2}-(c x+d)\right)^{2} \mathrm{~d} x=\frac{(b-a)^{5}}{180} .
$$
Let $S$ index the subintervals of length at least $1 /(2 N)$ with $N:=N_{A}(f)$, and restrict attention to [0, 1]. Then
$$
\sum_{[a, b] \in S}(b-a)=1-\sum_{[a, b] \notin S}(b-a) \geq 1-N /(2 N)=1 / 2 .
$$
Consequently,
$$
\begin{aligned}
\int_{[0,1]}\left(x^{2}-f(x)\right)^{2} \mathrm{~d} x & =\sum_{[a, b] \in P_{A}(f)} \int_{[a, b] \cap[0,1]}\left(x^{2}-f(x)\right)^{2} \mathrm{~d} x \\
& \geq \sum_{[a, b] \in S} \frac{(b-a)^{5}}{180} \\
& \geq \sum_{[a, b] \in S} \frac{(b-a)}{2880 N^{4}} \geq \frac{1}{5760 N^{4}} .
\end{aligned}
$$
\end{itemize}

From squaring we can get many other things (still with $\mathcal{O}(\ln (1 / \epsilon))$ depth and size.
\begin{itemize}
\item[-] Multiplication (via "polarization"):
$$
(x, y) \mapsto x y=\frac{1}{2}\left((x+y)^{2}-x^{2}-y^{2}\right) .
$$
\end{itemize}
\begin{itemize}
\item[-] Multiplications gives polynomials.
\item[-] $\frac{1}{x}$ and rational functions (Telgarsky 2017).
\item[-] Functions with "nice Taylor expansions" (Sobolev spaces) (Yarotsky 2016); though now we'll need size bigger than $\ln \frac{1}{\epsilon}$ :
\begin{itemize}
\item[-] First we approximate each function locally with a polynomial.
\item[-] We multiply each local polynomial by a bump ((Yarotsky 2016) calls the family of bumps a "partition of unity").
\item[-] This was also reproved and connected to statistics questions by (Schmidt-Hieber 2017).
\end{itemize}
\end{itemize}

Theorem 5.3 (sketch, from (Yarotsky 2016; Schmidt-Hieber 2017)) Suppose $f: \mathbb{R}^{d} \rightarrow$ $\mathbb{R}$ has all coordinates of all partial derivatives of order up to $r$ within [-1, +1] and let $\epsilon>0$ be given. Then there exists a $\widetilde{\mathcal{O}}\left(\ln (1 / \epsilon)\right.$ layer and $\widetilde{\mathcal{O}}\left(\epsilon^{-d / r}\right)$ width network so that
$$
\sup _{x \in[0,1]^{d}}|f(x)-g(x)| \leq \epsilon .
$$
[ mjt : gross and vague, i should clean]
Remark 5.13 There are many papers following up on these; e.g., crawl the citation graph outwards from (Yarotsky 2016).

\subsection*{5.4 Sobolev balls}

Here we will continue and give a version of Yarotsky's main consequence to the approximation of $x^{2}$ : approximating functions with many bounded derivatives (by approximating their Taylor expansions), formally an approximation result against a Sobolev ball in function space.

Remark 5.14 (bibliographic notes) This is an active area of work; in addition to the original work by (Yarotsky 2016), it's also worth highlighting the re-proof by (Schmidt-Hieber 2017), which then gives an interesting regression consequence. There are many other works in many directions, for instance adjusting the function class to lessen the (still bad) dependence on dimension (Montanelli, Yang, and Du 2020). These approaches all work with polynomials, but it's not clear this accurately reflects approximation power of ReLU networks (Telgarsky 2017).
Theorem 5.4 Suppose $g: \mathbb{R}^{d} \rightarrow \mathbb{R}$ satisfies $g(x) \in[0,1]$ and all partial derivatives of all orders up to $r$ are at most $M$. Then there exists a ReLU network with $\mathcal{O}(k(r+d))$ layers and $\mathcal{O}\left(\left(k d+d^{2}+r^{2} d^{r}+k r d^{r}\right) s^{d}\right)$ nodes such that
$$
|f(x)-g(x)| \leq \operatorname{Mrd}^{r}\left(s^{-r}+4 d 2^{d} \cdot 4^{-k}\right)+3 d 2^{d} \cdot 4^{-k} . \quad \forall x \in[0,1]^{d} .
$$
[ mjt : This isn't quite right; yarotsky claims a width $c(d, r) / \epsilon^{d / r} \ln (1 / \epsilon)$ suffices for error $\epsilon$; need to check what I missed.]
Remark 5.15 (not quite right) Matus note from Matus to Matus: Yarotsky gets width $c(d, r) \ln (1 / \epsilon) / \epsilon^{d / r}$ and mine is worse, need to track down the discrepancy.

The proof consists of the following pieces:
\begin{itemize}
\item[1.] Functions in Sobolev space are locally well-approximated by their Taylor expansions; therefore we will expand the approximation of $x^{2}$ to give approximation of general monomials in Lemma 5.4.
\end{itemize}
\begin{itemize}
\item[2.] These Taylor approximations really only work locally. Therefore we need a nice way to switch between different Taylor expansions in different parts of $[0,1]^{d}$. This leads to the construction of a partition of unity, and is one of the other very interesting ideas in (Yarotsky 2016) (in addition to the construction of $x^{2}$; this is done below in Lemma 5.5.
\end{itemize}
First we use squaring to obtain multiplication.
Lemma 5.3 For any integers $k, l$, there exists a ReLU network $\operatorname{prod}_{k, l}: \mathbb{R}^{l} \rightarrow \mathbb{R}$ which requires $\mathcal{O}(k l)$ layers and $\mathcal{O}\left(k l+l^{2}\right)$ nodes such that for any $x \in[0,1]^{l}$,
$$
\left|\operatorname{prod}_{k, l}(x)-\prod_{j=1}^{l} x_{j}\right| \leq l \cdot 4^{-k},
$$
and $\operatorname{prod}_{k, l}(x) \in[0,1]$, and $\operatorname{prod}_{k, l}(x)=0$ if any $x_{j}$ is 0.
Proof. The proof first handles the case $l=2$ directly, and uses $l-1$ copies of $\operatorname{prod}_{k, 2}$ for the general case.
As such, for $(a, b) \in \mathbb{R}^{2}$, define
$$
\operatorname{prod}_{k, 2}(a, b):=\frac{1}{2}\left(4 h_{k}((a+b) / 2)-h_{k}(a)-h_{k}(b)\right) .
$$
The size of this network follows from the size of $h_{k}$ given in Theorem 5.2 (roughly following (Yarotsky 2016)), and $\operatorname{prod}_{k, 2}(a, b)=0$ when either argument is 0 since $h_{k}(0)=0$. For the approximation guarantee, since every argument to each $h_{k}$ is within [0, 1], then Theorem 5.2 (roughly following (Yarotsky 2016)) holds, and using the polarization identity to rewrite $a \cdot b$ gives
$$
\begin{aligned}
2\left|\operatorname{prod}_{k, l}(a, b)-a b\right| & =2\left|\operatorname{prod}_{k, l}(a, b)-\frac{1}{2}\left((a+b)^{2}-a^{2}-b^{2}\right)\right| \\
& \leq 4\left|h_{k}((a+b) / 2)-((a+b) / 2)^{2}\right|+\left|h_{k}(a)-a^{2}\right|+\left|h_{k}(b)-b^{2}\right| \\
& \leq 4 \cdot 4^{-k-1}+4^{-k-1}+4^{-k-1} \leq 2 \cdot 4^{-k} .
\end{aligned}
$$
Now consider the case $\operatorname{prod}_{k, i}$ for $i>2$ : this network is defined via
$$
\operatorname{prod}_{k, i}\left(x_{1}, \ldots, x_{i}\right):=\operatorname{prod}_{k, 2}\left(\operatorname{prod}_{k, i-1}\left(x_{1}, \ldots, x_{i-1}\right), x_{i}\right) .
$$
It is now shown by induction that this network has $\mathcal{O}\left(k i+i^{2}\right)$ nodes and $\mathcal{O}(k i)$ layers, that it evaluates to 0 when any argument is zero, and lastly satisfies the error guarantee
$$
\left|\operatorname{prod}_{k, i}\left(x_{1: i}\right)-\prod_{j=1}^{i} x_{j}\right| \leq i 4^{-k} .
$$
The base case $i=2$ uses the explicit $\operatorname{prod}_{k, 2}$ network and gaurantees above, thus consider $i>2$. The network embeds $\operatorname{prod}_{k, i-1}$ and another copy of $\operatorname{prod}_{k, 2}$ as subnetworks, but additionally must pass the input $x_{i}$ forward, thus requires $\mathcal{O}(k i)$ layers and $\mathcal{O}\left(k i+i^{2}\right)$ nodes, and evaluates to 0 if any argument is 0 by the guarantees on $\operatorname{prod}_{k, 2}$ and the inductive hypothesis. For the error
estimate,
$$
\begin{aligned}
\left|\operatorname{prod}_{k, i}\left(x_{1}, \ldots, x_{i}\right)-\prod_{j=1}^{i} x_{j}\right| & \leq\left|\operatorname{prod}_{k, 2}\left(\operatorname{prod}_{k, i-1}\left(x_{1}, \ldots, x_{i-1}\right), x_{i}\right)-x_{i} \operatorname{prod}_{k, i-1}\left(x_{1}, \ldots, x_{i-1}\right)\right| \\
& +\left|x_{i} \operatorname{prod}_{k, i-1}\left(x_{1}, \ldots, x_{i-1}\right)-x_{i} \prod_{j=1}^{i-1} x_{j}\right| \\
& \leq 4^{-k}+\left|x_{i}\right| \cdot\left|\operatorname{prod}_{k, i-1}\left(x_{1}, \ldots, x_{i-1}\right)-\prod_{j=1}^{i-1} x_{j}\right| \\
& \leq 4^{-k}+\left|x_{i}\right| \cdot\left((i-1) 4^{-k}\right) \leq i 4^{-k} .
\end{aligned}
$$
From multiplication we get monomials.
Lemma 5.4 Let degree $r$ and input dimension $d$ be given, and let $N$ denote the number of monomials of degree at most $r$. Then there exists a ReLU network mono ${ }_{k, r}: \mathbb{R}^{d} \rightarrow \mathbb{R}^{N}$ with $\mathcal{O}(k r)$ layers and $\mathcal{O}\left(d^{r}\left(k r+r^{2}\right)\right)$ nodes so that for any vector of exponents $\vec{\alpha}$ corresponding to a monomial of degree at most $r$, meaning $\vec{\alpha} \geq 0, \sum_{i} \alpha_{i} \leq r$, and $x^{\vec{\alpha}}:=\prod_{i=1}^{d} x_{i}^{\alpha_{i}}$, then the output coordinate of $\operatorname{mono}_{k, r}$ corresponding to $\vec{\alpha}$, written $\operatorname{mono}_{k, r}(x)_{\vec{\alpha}}$ for convenience, satisfies
$$
\left|\operatorname{mono}_{k, r}(x)_{\vec{\alpha}}-x^{\vec{\alpha}}\right| \leq r 4^{-k} \quad \forall x \in[0,1]^{d} .
$$
Proof. $\mathrm{mono}_{k, r}$ consists of $N$ parallel networks, one for each monomial. As such, given any $\vec{\alpha}$ of degree $q \leq r$, to define coordinate $\vec{\alpha}$ of $\operatorname{mono}_{k, r}$, first rewrite $\alpha$ as a vector $v \in\{1, \ldots, d\}^{q}$, whereby
$$
x^{\vec{\alpha}}:=\prod_{i=1}^{q} x_{v_{i}} .
$$
Define
$$
\operatorname{mono}_{k, r}(x)_{\vec{\alpha}}:=\operatorname{prod}_{k, q}\left(x_{v_{1}}, \ldots, x_{v_{q}}\right),
$$
whereby the error estimate follows from Lemma 5.3, and the size estimate follows by multiplying the size estimate from Lemma 5.3 by $N$, and noting $N \leq d^{r}$.

Next we construct the approximate partition of unity.
Lemma 5.5 For any $s \geq 1$, let $\operatorname{part}_{k, s}: \mathbb{R}^{d} \rightarrow \mathbb{R}^{(s+1)^{d}}$ denote an approximate partition of unity implemented by a ReLU network, detailed as follows.
\begin{itemize}
\item[1.] For any vector $v \in S:=\{0,1 / s, \ldots, s / s\}^{d}$, there is a corresponding coordinate $\operatorname{part}_{k, s}(\cdot)_{v}$, and this coordinate is only supported locally around $v$, meaning concretely that part ${ }_{k, s}(x)_{v}$ is zero for $x \notin \prod_{j=1}^{d}\left[v_{j}-1 / s, v_{j}+1 / s\right]$.
\item[2.] For any $x \in[0,1]^{d},\left|\sum_{v \in S} \operatorname{part}_{k, s}(x)_{v}-1\right| \leq d 2^{d} 4^{-k}$.
\item[3.] part $_{k, s}$ can be implemented by a ReLU network with $\mathcal{O}(k d)$ layers and $\mathcal{O}\left(\left(k d+d^{2}\right) s^{d}\right)$ nodes.
\end{itemize}

Proof. Set $N:=(s+1)^{d}$, and let $S$ be any enumeration of the vectors in the grid $\{0,1 / s, \ldots, s / s\}^{d}$.

Define first a univariate bump function
$$
h(a):=\sigma(s a+1)-2 \sigma(s a)+\sigma(s a-1)= \begin{cases}1+s a & a \in[-1 / s, 0), \\ 1-s a & a \in[0,1 / s] \\ 0 & \text { o.w.. }\end{cases}
$$
For any $v \in S$, define
$$
f_{v}(x):=\operatorname{prod}_{k, d}\left(h\left(x_{1}-v_{1}\right), \ldots, h\left(x_{d}-v_{d}\right)\right) .
$$
By Lemma 5.3,
$$
\sup _{x \in[0,1]^{d}}\left|f_{v}(x)-\prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)\right| \leq d 4^{-k}
$$
Each coordinate of the output of part ${ }_{k, s}$ corresponds to some $v \in S$; in particular, define
$$
\operatorname{part}_{k, s}(x)_{v}:=f_{v}(x) .
$$
As such, by the definition of $f_{v}$, and Lemma 5.3, and since $|S| \leq(s+1)^{d}$, then part ${ }_{k, s}$ can be written with $k d$ layers and $\mathcal{O}\left(\left(k d+d^{2}\right) s^{d}\right)$ nodes. The local support claim for $\operatorname{part}_{k, s}(\cdot)_{v}$ follows by construction. For the claim of approximate partition of unity, using $U \subseteq S$ to denote the local set of coordinates corresponding to nonzero coordinates of part ${ }_{k, s}$ (which has $|U| \leq 2^{d}$ by the local support claim),
$$
\begin{aligned}
\left|\sum_{v \in S} \operatorname{part}_{k, s}(x)_{v}-1\right| & =\mid \sum_{v \in U}\left(\operatorname{part}_{k, s}(x)_{v}-\prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)+\prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)-1 \mid\right. \\
& \leq \sum_{v \in U}\left|\operatorname{part}_{k, s}(x)_{v}-\prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)+\left|\sum_{v \in U} \prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)-1\right|\right. \\
& \leq 2^{d} d 4^{-k}+\left|\sum_{v \in U} \prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)-1\right| .
\end{aligned}
$$
It turns out the last term of the sum is 0, which completes the proof: letting $u$ denote the lexicographically smallest element in $U$ (i.e., the "bottom left corner"),
$$
\begin{aligned}
\left|\sum_{v \in U} \prod_{j=1}^{d} h\left(x_{j}-v_{j}\right)-1\right| & =\left|\sum_{w \in\{0,1 / s\}^{d}} \prod_{j=1}^{d} h\left((x-u+w)_{j}\right)-1\right| \\
& =\left|\prod_{j=1}^{d} \sum_{w_{j} \in\{0,1 / s\}} h\left((x-u+w)_{j}\right)-1\right| \\
& =\left|\prod_{j=1}^{d}\left(h\left(x_{j}-u_{j}\right)+h\left(x_{j}-u_{j}+1 / s\right)\right)-1\right|,
\end{aligned}
$$
which is 0 because $z:=x-u \in[0,1 / s]^{d}$ by construction, and using the case analysis of $h$ gives
$$
h\left(z_{j}\right)+h\left(z_{j}+1 / s\right)=\left(1+s z_{j}\right)+\left(1-s\left(z_{j}+1 / s\right)\right)=1
$$
as desired.

Finally we are in shape to prove Theorem 5.4.
Proof of Theorem 5.4. The ReLU network for $f$ will combine part ${ }_{k, s}$ from Lemma 5.5 with mono $_{k, r}$ from Lemma 5.4 via approximate multiplication, meaning $\operatorname{prod}_{k, 2}$ from Lemma 5.3. In detail, let the grid $S:=\{0,1 / s, \ldots, s / s\}^{d}$ be given as in the statement of Lemma 5.5. For each $v \in S$, let $p_{v}: \mathbb{R}^{d} \rightarrow \mathbb{R}$ denote the Taylor expansion of degree $r$ at $v$; by a standard form of the Taylor error, for any $x \in[0,1]^{d}$ with $\|x-v\|_{\infty} \leq 1 / s$,
$$
\left|p_{v}(x)-g(x)\right| \leq \frac{M d^{r}}{r!}\|v-x\|_{\infty}^{r} \leq \frac{M d^{r}}{r!s^{r}} .
$$
Next, let $w_{v}$ denote the Taylor coefficients forming $p_{v}$, and define $f_{v}: \mathbb{R}^{d} \rightarrow \mathbb{R}$ as $x \mapsto$ $w_{v}^{\top} \mathrm{mono}_{k, r}(x-v)$, meaning approximate $p_{v}$ by taking the linear combination with weights $w_{v}$ of the approximate monomials in $x \mapsto \operatorname{mono}_{k, r}(x-v)$. By Lemma 5.4, since there are at most $d^{r}$ terms, the error is at most
$$
\left|f_{v}(x)-p_{v}(x)\right|=\left|\sum_{\vec{\alpha}}\left(w_{v}\right)_{\vec{\alpha}}\left(\operatorname{mono}_{k, r}(x-v)_{\vec{\alpha}}-(x-v)^{\vec{\alpha}}\right)\right| \leq \sum_{\vec{\alpha}}\left|\left(w_{v}\right)_{\vec{\alpha}}\right| r 4^{-k} \leq \operatorname{Mrd}^{r} 4^{-k} .
$$
[ mjt : just realized a small issue that negative inputs might occur; can do some shifts or reflections or whatever to fix.]
The final network is now obtained by using $\operatorname{prod}_{k, 2}$ to approximately multiply each approximate Taylor expansion $f_{v}$ by the corresponding locally-supported approximate partition of unity element part $_{k, s}(x)_{v}$; in particular, define
$$
f(x):=\sum_{v \in S} \operatorname{prod}_{k, 2}\left(f_{v}(x), \operatorname{part}_{k, s}(x)_{v}\right) .
$$
Then, using the above properties and the fact that the partition of unity is locally supported, letting $U \subseteq S$ denote the set of at most $2^{d}$ active elements,
$$
\begin{aligned}
|f(x)-g(x)| & \leq\left|\sum_{v \in S} \operatorname{prod}_{k, 2}\left(f_{v}(x), \operatorname{part}_{k, s}(x)_{v}\right)-\sum_{v \in S} f_{v}(x) \operatorname{part}_{k, s}(x)_{v}\right| \\
& +\left|\sum_{v \in S} f_{v}(x) \operatorname{part}_{k, s}(x)_{v}-\sum_{v \in S} p_{v}(x) \operatorname{part}_{k, s}(x)_{v}\right| \\
& +\left|\sum_{v \in S} p_{v}(x) \operatorname{part}_{k, s}(x)_{v}-\sum_{v \in S} g(x) \operatorname{part}_{k, s}(x)_{v}\right| \\
& +\left|\sum_{v \in S} g(x) \operatorname{part}_{k, s}(x)_{v}-g(x)\right| \\
& \leq 2|U| 4^{-k}+M r d^{r} 4^{-k}\left(1+d 2^{d} 4^{-k}\right)+\frac{M d^{r}}{r!s^{r}}\left(1+d 2^{d} 4^{-k}\right)+|f(x)| d 2^{d} 4^{-k} \\
& \leq M r d^{r}\left(s^{-r}+4 d 2^{d} \cdot 4^{-k}\right)+3 d 2^{d} \cdot 4^{-k}
\end{aligned}
$$
[ mjt : The input to prod $_{k, 2}$ can exceed 1. for a maximally lazy fix, I should just clip its input.]

\section*{6 Optimization: preface}

Classically, the purpose of optimization is to approximately minimize (or maximize) an objective function $f$ over a domain $S$ :
$$
\min _{w \in S} f(w) .
$$

A core tension in the use of optimization in machine learning is that we would like to minimize the population risk $\mathcal{R}(w):=\mathbb{E} \ell(Y f(X ; w))$; however, we only have access to the empirical risk $\widehat{\mathcal{R}}(w):=n^{-1} \sum_{i} \ell\left(y_{i} f\left(x_{i} ; w\right)\right)$.
As a result, when choosing a $w_{t}$, we not only care that $\widehat{\mathcal{R}}\left(w_{t}\right)$ is small, but also other good properties which may indicate $\mathcal{R}\left(w_{t}\right)$ is small as well. Foremost amongst these are that $w_{t}$ has low norm, but there are other possibilities.

Outline.
\begin{itemize}
\item[-] We will cover primarily first-order methods, namely gradient descent
$$
w_{t+1}:=w_{t}-\eta_{t} \nabla \widehat{\mathcal{R}}\left(w_{t}\right),
$$
as well as the gradient flow
$$
\frac{\mathrm{d} w}{\mathrm{~d} t}=\dot{w}(t)=-\nabla \widehat{\mathcal{R}}(w(t)) .
$$
These dominate machine learning since:
\begin{itemize}
\item[-] They have low per-iteration complexity (which can be reduced further with stochastic gradients); classical optimization developed many methods with higher per-iteration cost but a lower number of iterations, but the high accuracy these give is not important here since our true objective is unknown anyway.
\item[-] It seems they might have additional favorable properties; e.g., we will highlight the preference for low-norm solutions of first-order methods.
\end{itemize}
\item[-] First we'll cover classical smooth and convex opt, including strong convexity and stochastic gradients.
Here our analysis differs from the literature by generally not requiring boundedness or existence of minima. Concretely, many proofs will use an arbitrary reference point $z$ in place of an optimum $\bar{w}$ (which may not exist); this arbitrary $z$ will be used effectively in the margin maximization lectures.
\item[-] Then we will cover topics closer to deep learning, including gradient flow in a smooth shallow NTK case, and a few margin maximization cases, with a discussion of nonsmoothness.
\end{itemize}

Remark 6.1
\begin{itemize}
\begin{itemize}
\item[-] Even though our models are not convex (and $\widehat{\mathcal{R}}$ is not convex in the parameters), our losses will always be convex.
\item[-] Analyzing gradient flow simplifies analyses, but in some cases it is difficult or completely unclear how to reproduce the same rates with gradient descent, and secondly it isn't clear that they should have the same rates or convergence properties; in deep learning, for instance, the role of step size is not well-understood, whereas approximating gradient flow suggests small step sizes.
\end{itemize}
\end{itemize}
\begin{itemize}
\begin{itemize}
\item[-] A regularized $E R M$ objective has the form $w \mapsto \widehat{\mathcal{R}}(w)+P(w)$, where (for example) $P(w):=\lambda\|w\|^{2} / 2$. We will not discuss these extensively, and we will similarly hardly discuss constrained optimization.
\item[-] A good introductory text on various optimization methods in machine learning is (Bubeck 2014); for more on convex optimization, see for instance (Nesterov 2003), and for more on convex analysis, see for instance (Bubeck 2014; Borwein and Lewis 2000).
\end{itemize}
\end{itemize}
[ mjt : . . . maybe I should always use $\widehat{\mathcal{R}}$ or $F$ for objectives]

\subsection*{6.1 Omitted topics}
\begin{itemize}
\item[-] Mean-field perspective (Chizat and Bach 2018; Mei, Montanari, and Nguyen 2018): as $m \rightarrow \infty$, gradient descent mimics a Wasserstein flow on a distribution over nodes (random features). Many mean-field papers are in the 2-homogeneous case, whereas many NTK papers are in the 1-homogeneous case, which further complicates comparisons.
\item[-] Landscape analysis. (E.g., all local optima are global.)
\begin{itemize}
\item[-] Matrix completion: solve (under RIP)
$$
\min _{X \in d \times r} \sum_{(i, j) \in S}\left(M_{i, j}-X X^{\top}\right)^{2} .
$$
Recently it was shown that all local optima are global, and so gradient descent from random initialization suffices (Ge, Lee, and Ma 2016).
\item[-] For linear networks optimized with the squared loss, local optima are global, but there are bad saddle points (Kawaguchi 2016).
\item[-] Width $n$ suffices with general losses and networks (Nguyen and Hein 2017).
\item[-] [ There is also work on residual networks but I haven't looked closely. ]
\end{itemize}
\item[-] Acceleration. Consider gradient descent with momentum: $w_{0}$ arbitrary, and thereafter
$$
v_{i+1}:=w_{i}-\eta_{i} \nabla \widehat{\mathcal{R}}\left(w_{i}\right), \quad w_{i+1}:=v_{i+1}+\gamma_{i}\left(v_{i+1}-v_{i}\right)
$$
This sometimes seems to help in deep learning (even in stochastic case), but no one knows why (and opinions differ).
If set $\eta_{i}=1 / \beta$ and $\gamma_{i}=i /(i+3)$ (constants matter) and $\mathcal{R}$ convex, $\widehat{\mathcal{R}}\left(w_{i}\right)-\inf _{w} \widehat{\mathcal{R}}(w) \leq$ $\mathcal{O}\left(1 / t^{2}\right)$ ("Nesterov's accelerated method"). This rate is tight amongst algorithms outputting iterates in the span of gradients, under some assumptions people treat as standard.
\item[-] Escaping saddle points. By adding noise to the gradient step, it is possible to exit saddle points (Jin et al. 2017). Some papers use this technique, though it is most useful in settings where all local minima (stationary points that are not saddles) are global minima.
\item[-] Beyond NTK. A very limited amount of work studies nonlinear cases beyond what is possible with the NTK and/or highlighting ways in which the NTK does not capture the behavior of deep networks in practice, in particular showing sample complexity separations (Allen-Zhu and Li 2019; Daniely and Malach 2020; Ghorbani et al. 2020; Kamath, Montasser, and Srebro 2020; Yehudai and Shamir 2019, 2020).
\end{itemize}
\begin{itemize}
\item[-] Benefits of depth for optimization. Most of these works are either for shallow networks, or the analysis allows depth but degrades with increasing depth, in contrast with practical observations. A few works now are trying to show how depth can help optimization; one perspective is that sometimes it can accelerate convergence (Arora, Cohen, and Hazan 2018; Arora, Cohen, et al. 2018a).
\item[-] Other first-order optimizers, e.g., Adam. There is recent work on these but afaik it doesn't capture why these work well on many deep learning tasks.
\item[-] Further analysis of overparameterization. Overparameterization makes many aspects of the optimization problem nicer, in particular in ways not investigated in these notes (Shamir 2018; S. Du and Hu 2019).
\item[-] Hardness of learning and explicit global solvers. Even in simple cases, network training is NP-hard, but admits various types of approximation schemes (Goel et al. 2020; Diakonikolas et al. 2020).
\end{itemize}

\section*{7 Semi-classical convex optimization}

First we will revisit classical convex optimization ideas. Our presentation differs from the normal one in one key way: we state nearly results without any assumption of a minimizer, but instead use an arbitrary reference point $z \in \mathbb{R}^{p}$. We will invoke these bounds later in settings where the minimum may not exist, but the problem structure suggests good choices for $z$ (see e.g., Lemma 10.1).
[ mjt \%: if i include ReLU ntk I can also use it there.]

\subsection*{7.1 Smooth objectives in ML}

We say " $\widehat{\mathcal{R}}$ is $\beta$-smooth" to mean $\beta$-Lipschitz gradients:
$$
\|\nabla \widehat{\mathcal{R}}(w)-\nabla \widehat{\mathcal{R}}(v)\| \leq \beta\|w-v\| .
$$
(The math community says "smooth" for $C^{\infty}$.) We primarily invoke smoothness via the key inequality
$$
\widehat{\mathcal{R}}(v) \leq \widehat{\mathcal{R}}(w)+\langle\nabla \widehat{\mathcal{R}}(w), v-w\rangle+\frac{\beta}{2}\|v-w\|^{2} .
$$
In words: $f$ can be upper bounded with the convex quadratic
$$
v \mapsto \frac{\beta}{2}\|v-w\|^{2}+\langle\nabla \widehat{\mathcal{R}}(w), v-w\rangle+\widehat{\mathcal{R}}(w),
$$
which shares tangent and function value with $\widehat{\mathcal{R}}$ at $w$. (The first definition also implies that we are lower bounded by concave quadratics.)

Remark 7.1 Smoothness is trivially false for standard deep networks: the ReLU is not even differentiable. However, many interesting properties carry over, and many lines of research proceed by trying to make these properties carry over, so at the very least, it's good to understand.

A key consequence: we can guarantee gradient descent does not increase the objective. Consider gradient iteration $w^{\prime}=w-\frac{1}{\beta} \nabla \widehat{\mathcal{R}}(w)$, then smoothness implies
$$
\widehat{\mathcal{R}}\left(w^{\prime}\right) \leq \widehat{\mathcal{R}}(w)-\langle\widehat{\mathcal{R}}(w), \widehat{\mathcal{R}}(w) / \beta\rangle+\frac{1}{2 \beta}\|\widehat{\mathcal{R}}(w)\|^{2}=\widehat{\mathcal{R}}(w)-\frac{1}{2 \beta}\|\nabla \widehat{\mathcal{R}}(w)\|^{2},
$$
and $\|\nabla \widehat{\mathcal{R}}(w)\|^{2} \leq 2 \beta\left(\widehat{\mathcal{R}}(w)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right)$. With deep networks, we'll produce similar bounds but in other ways.
As an exercise, let's prove the earlier smoothness consequence. Considering the curve $t \mapsto \widehat{\mathcal{R}}(w+$ $t(v-w))$ along [0, 1],
$$
\begin{aligned}
& |\widehat{\mathcal{R}}(v)-\widehat{\mathcal{R}}(w)-\langle\nabla \widehat{\mathcal{R}}(w), v-w\rangle| \\
& =\left|\int_{0}^{1}\langle\nabla \widehat{\mathcal{R}}(w+t(v-w)), v-w\rangle \mathrm{d} t-\langle\nabla \widehat{\mathcal{R}}(w), v-w\rangle\right| \\
& \leq \int_{0}^{1}|\langle\nabla \widehat{\mathcal{R}}(w+t(v-w))-\nabla \widehat{\mathcal{R}}(w), v-w\rangle| \mathrm{d} t \\
& \leq \int_{0}^{1}\|\nabla \widehat{\mathcal{R}}(w+t(v-w))-\nabla \widehat{\mathcal{R}}(w)\| \cdot\|v-w\| \mathrm{d} t \\
& \leq \int_{0}^{1} t \beta\|v-w\|^{2} \mathrm{~d} t \\
& =\frac{\beta}{2}\|v-w\|^{2} .
\end{aligned}
$$

Example 7.1 Define $\widehat{\mathcal{R}}(w):=\frac{1}{2}\|X w-y\|^{2}$, and note $\nabla \widehat{\mathcal{R}}(w)=X^{\top}(X w-y)$. For any $w, w^{\prime}$,
$$
\begin{aligned}
\widehat{\mathcal{R}}\left(w^{\prime}\right) & =\frac{1}{2}\left\|X w^{\prime}-X w+X w-y\right\|^{2} \\
& =\frac{1}{2}\left\|X w^{\prime}-X w\right\|^{2}+\left\langle X w^{\prime}-X w, X w-y\right\rangle+\frac{1}{2}\|X w-y\|^{2} \\
& =\frac{1}{2}\left\|X w^{\prime}-X w\right\|^{2}+\left\langle w^{\prime}-w, \widehat{\mathcal{R}}(w)\right\rangle+\widehat{\mathcal{R}}(w)
\end{aligned}
$$

Since $\frac{\sigma_{\text {min }}(X)}{2}\left\|w^{\prime}-w\right\|^{2} \leq \frac{1}{2}\left\|X w^{\prime}-X w\right\|^{2} \leq \frac{\sigma_{\text {max }}(X)}{2}\left\|w^{\prime}-w\right\|^{2}$, thus $\widehat{\mathcal{R}}$ is $\sigma_{\text {max }}(X)$-smooth (and $\sigma_{\text {min }}$-strongly-convex, as we'll discuss).

The smoothness bound holds with equality if we use the seminorm $\|v\|_{X}=\|X v\|$. We'll (maybe?) discuss smoothness wrt other norms in homework.
[mjt®: I should use $\mathcal{L}$ not $\widehat{\mathcal{R}}$ since unnormalized.]

\subsection*{7.1.1 Convergence to stationary points}

Consider first the gradient iteration
$$
w^{\prime}:=w-\eta \nabla \widehat{\mathcal{R}}(w),
$$
where $\eta \geq 0$ is the step size. When $f$ is $\beta$ smooth but not necessarily convex, the smoothness inequality directly gives
$$
\begin{align*}
\widehat{\mathcal{R}}\left(w^{\prime}\right) & \leq \widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle+\frac{\beta}{2}\left\|w^{\prime}-w\right\|^{2} \\
& =\widehat{\mathcal{R}}(w)-\eta\|\nabla \widehat{\mathcal{R}}(w)\|^{2}+\frac{\beta \eta^{2}}{2}\|\nabla \widehat{\mathcal{R}}(w)\|^{2}  \tag{3}\\
& =\widehat{\mathcal{R}}(w)-\eta\left(1-\frac{\beta \eta}{2}\right)\|\nabla \widehat{\mathcal{R}}(w)\|^{2}
\end{align*}
$$
If we choose $\eta$ appropriately $(\eta \leq 2 / \beta)$ then: either we are near a critical point $(\nabla \widehat{\mathcal{R}}(w) \approx 0)$, or we can decrease $\widehat{\mathcal{R}}$.

Let's refine our notation to tell iterates apart:
\begin{itemize}
\item[1.] Let $w_{0}$ be given.
\item[2.] Recurse: $w_{i+1}:=w_{i}-\eta_{i} \nabla \widehat{\mathcal{R}}\left(w_{i}\right)$.
\end{itemize}

\section*{[ mjt : I changed indexing (2021-09-23), need to update everywhere...]}

Rearranging our iteration inequality eq. 3 and summing over $i<t$,
$$
\begin{aligned}
\sum_{i<t} \eta_{i}\left(1-\frac{\beta \eta_{i}}{2}\right)\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} & \leq \sum_{i<t}\left(\widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}\left(w_{i+1}\right)\right) \\
& =\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}\left(w_{t}\right)
\end{aligned}
$$
We can summarize these observations in the following theorem.
Theorem 7.1 Let $\left(w_{i}\right)_{i \geq 0}$ be given by gradient descent on $\beta$-smooth $\widehat{\mathcal{R}}$.
\begin{itemize}
\item[-] If $\eta_{i+1} \in[0,2 / \beta]$, then $\widehat{\mathcal{R}}\left(w_{i+1}\right) \leq \widehat{\mathcal{R}}\left(w_{i}\right)$.
\item[-] If $\eta_{i}:=\eta \in[0,2 / \beta]$ is constant across $i$,
$$
\begin{aligned}
\min _{i<t}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} & \leq \frac{1}{t} \sum_{i<t}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} \\
& \leq \frac{2}{t \eta(2-\eta \beta)}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}\left(w_{t}\right)\right) \\
& \leq \frac{2}{t \eta(2-\eta \beta)}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\inf _{w} \widehat{\mathcal{R}}(w)\right) .
\end{aligned}
$$
This final expression is minimized by $\eta:=\frac{1}{\beta}$, which gives
$$
\min _{i<t}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} \leq \frac{1}{t} \sum_{i<t}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} \leq \frac{2 \beta}{t}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}\left(w_{t}\right)\right) \leq \frac{2 \beta}{t}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\inf _{w} \widehat{\mathcal{R}}(w)\right) .
$$
\end{itemize}

Remark 7.2
\begin{itemize}
\item[-] We have no guarantee about the last iterate $\left\|\nabla \widehat{\mathcal{R}}\left(w_{t}\right)\right\|$ : we may get near a flat region at some $i<t$, but thereafter bounce out. With a more involved proof, we can guarantee we bounce out (J. D. Lee et al. 2016), but there are cases where the time is exponential in dimension.
\end{itemize}
\begin{itemize}
\item[-] This derivation is at the core of many papers with a "local optimization" (stationary point or local optimum) guarantee for gradient descent.
\item[-] In a bit more detail, the step size $1 / \beta$ is the result of minimizing the quadratic provided by smoothness:
$$
\begin{aligned}
w-\frac{1}{\beta} \nabla \widehat{\mathcal{R}}(w) & =\underset{w^{\prime}}{\arg \min }\left(\widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle+\frac{\beta}{2}\left\|w^{\prime}-w\right\|^{2}\right) \\
& =\underset{w^{\prime}}{\arg \min }\left(\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}\right\rangle+\frac{\beta}{2}\left\|w^{\prime}-w\right\|^{2}\right) .
\end{aligned}
$$
This relates to proximal descent and mirror descent generalizations of gradient descent.
\item[-] In $t$ iterations, we found a point $w$ with $\|\nabla \widehat{\mathcal{R}}(w)\| \leq \sqrt{2 \beta / t}$. We can do better with Nesterov-Polyak cubic regularization: by choosing the next iterate according to
$$
\begin{aligned}
\underset{w^{\prime}}{\arg \min } & \left(\widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle\right. \\
& \left.+\frac{1}{2}\left\langle\nabla^{2} \widehat{\mathcal{R}}(w)\left(w^{\prime}-w\right), w^{\prime}-w\right\rangle+\frac{L}{6}\left\|w^{\prime}-w\right\|^{3}\right)
\end{aligned}
$$
where $\left\|\nabla^{2} \widehat{\mathcal{R}}(x)-\nabla^{2} \widehat{\mathcal{R}}(y)\right\| \leq L\|x-y\|$, then after $t$ iterations, some iterate $w_{j}$ with $j \leq t$ satisfies
$$
\left\|\nabla \widehat{\mathcal{R}}\left(w_{j}\right)\right\| \leq \frac{\mathcal{O}(1)}{t^{2 / 3}}, \quad \lambda_{\min }\left(\nabla^{2} \widehat{\mathcal{R}}\left(w_{j}\right)\right) \geq-\frac{\mathcal{O}(1)}{t^{1 / 3}} .
$$
Note: it is not obvious that the above cubic can be solved efficiently, but indeed there are various ways. If we go up a few higher derivatives, it becomes NP-hard. Original used an eigenvalue solver for this cubic polynomial (Nesterov and Polyak 2006). Other approaches are given by (Carmon and Duchi 2018; Jin et al. 2017), amongst many others.
\end{itemize}

Gradient flow version. Using FTC, chain rule, and definition,
$$
\begin{aligned}
\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(w(0)) & =\int_{0}^{t}\langle\nabla \widehat{\mathcal{R}}(w(s)), \dot{w}(s)\rangle \mathrm{d} s \\
& =-\int_{0}^{t}\|\nabla \widehat{\mathcal{R}}(w(s))\|^{2} \mathrm{~d} s \\
& \leq-t \inf _{s \in[0, t]}\|\nabla \widehat{\mathcal{R}}(w(s))\|^{2},
\end{aligned}
$$
which can be summarized as follows.
Theorem 7.2 For the gradient flow,
$$
\inf _{s \in[0, t]}\|\nabla \widehat{\mathcal{R}}(w(s))\|^{2} \leq \frac{1}{t}(\widehat{\mathcal{R}}(w(0))-\widehat{\mathcal{R}}(w(t))) .
$$

Remark 7.3 GD: $\min _{i<t}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} \leq \frac{2 \beta}{t}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}\left(w_{t}\right)\right)$.
\begin{itemize}
\item[-] $\beta$ is from step size.
\item[-] "2" is from the order smoothness term (avoided in GF).
\end{itemize}

\subsection*{7.1.2 Convergence rate for smooth \& convex}

If $\widehat{\mathcal{R}}$ is differentiable and convex, then it is bounded below by its first-order approximations:
$$
\widehat{\mathcal{R}}\left(w^{\prime}\right) \geq \widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle \quad \forall w, w^{\prime} .
$$

Theorem 7.3 Suppose $\widehat{\mathcal{R}}$ is $\beta$-smooth and convex, and $\left(w_{i}\right)_{\geq 0}$ given by GD with $\eta_{i}:=1 / \beta$. Then for any $z$,
$$
\widehat{\mathcal{R}}\left(w_{t}\right)-\widehat{\mathcal{R}}(z) \leq \frac{\beta}{2 t}\left(\left\|w_{0}-z\right\|^{2}-\left\|w_{t}-z\right\|^{2}\right) .
$$

Remark 7.4 The reference point $z$ allows us to use this bound effectively when $\widehat{\mathcal{R}}$ lacks an optimum, or simply when the optimum is very large. For an example of such an application of $z$, see the margin maximization material (e.g., Lemma 10.1).

Proof. By convexity and the earlier smoothness inequality $\|\nabla \widehat{\mathcal{R}}(w)\|^{2} \leq 2 \beta\left(\widehat{\mathcal{R}}(w)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right)$,
$$
\begin{aligned}
\left\|w^{\prime}-z\right\|^{2} & =\|w-z\|^{2}-\frac{2}{\beta}\langle\nabla \widehat{\mathcal{R}}(w), w-z\rangle+\frac{1}{\beta^{2}}\|\nabla \widehat{\mathcal{R}}(w)\|^{2} \\
& \leq\|w-z\|^{2}+\frac{2}{\beta}(\widehat{\mathcal{R}}(z)-\widehat{\mathcal{R}}(w))+\frac{2}{\beta}\left(\widehat{\mathcal{R}}(w)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right) \\
& =\|w-z\|^{2}+\frac{2}{\beta}\left(\widehat{\mathcal{R}}(z)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right) .
\end{aligned}
$$
Rearranging and applying $\sum_{i<t}$,
$$
\frac{2}{\beta} \sum_{i<t}\left(\widehat{\mathcal{R}}\left(w_{i+1}\right)-\widehat{\mathcal{R}}(z)\right) \leq \sum_{i<t}\left(\left\|w_{i}-z\right\|^{2}-\left\|w_{i+1}-z\right\|^{2}\right)
$$
The final bound follows by noting $\widehat{\mathcal{R}}\left(w_{i}\right) \geq \widehat{\mathcal{R}}\left(w_{t}\right)$, and since the right hand side telescopes.
Remark 7.5 (characterizing convexity) There are many ways to characterize convexity. As follows are a few different versions; standard texts with more characterizations and more generality (e.g., using infinite output values to model constraint sets, and using subdifferentials as a meaningful surrogate for gradients for nondifferentiable convex functions) are Hiriart-Urruty and Lemaréchal (2001).
\begin{itemize}
\item[-] (Epigraph view.) Let epi $(f)$, the epigraph of $f: \mathbb{R}^{d} \rightarrow \mathbb{R}$, denote the subset of $\mathbb{R}^{n+1}$ that is equal to or above $f$ :
$$
\operatorname{epi}(f):=\left\{(x, y) \in \mathbb{R}^{d+1}: y \geq f(x)\right\} .
$$
$f$ is convex when $\operatorname{epi}(f)$ is a convex set (meaning $\left[x, x^{\prime}\right]:=\left\{\alpha x+(1-\alpha) x^{\prime}: \alpha \in[0,1]\right\} \subseteq$ $\operatorname{epi}(f)$ whenever $\left.\left\{x, x^{\prime}\right\} \subseteq \operatorname{epi}(f)\right), f$ is strictly convex when $\operatorname{epi}(f)$ is convex and tangents to $\operatorname{epi}(f)$ intersect only one point, and $f$ is strongly convex when at any point $(x, y)$ on the boundary of $\operatorname{epi}(f)$ meaning $f(x)=y)$ ), we can find a quadratic $Q: \mathbb{R}^{d} \rightarrow \mathbb{R}$ with $Q(x)=y$ and $\operatorname{epi}(f) \subseteq \operatorname{epi}(Q)$.
\end{itemize}
\begin{itemize}
\item[-] (Function value ("zeroth-order") view.) Given $\alpha \in[0,1]$ and any $x, x^{\prime}, f$ is convex when
$$
f\left(\alpha x+(1-\alpha) x^{\prime}\right) \leq \alpha f(x)+(1-\alpha) f\left(x^{\prime}\right),
$$
strictly convex when for any $\alpha \in(0,1)$ and $x \neq x^{\prime}$
$$
f\left(\alpha x+(1-\alpha) x^{\prime}\right)<\alpha f(x)+(1-\alpha) f\left(x^{\prime}\right),
$$
and $\lambda$-strongly-convex when
$$
f\left(\alpha x+(1-\alpha) x^{\prime}\right) \leq \alpha f(x)+(1-\alpha) f\left(x^{\prime}\right)-\frac{\lambda \alpha(1-\alpha)}{2}\left\|x-x^{\prime}\right\|^{2} .
$$
We alsop have $f$ is $\lambda$-strongly convex iff $f-\frac{\lambda}{2}\|\cdot\|^{2}$ is convex.
\item[-] (Gradient ("first-order") view.) When $f$ is differentiable, it is convex when
$$
f\left(x^{\prime}\right) \geq f(x)+\left\langle\nabla f(x), x^{\prime}-x\right\rangle \quad \forall x, x^{\prime},
$$
strictly convex when
$$
f\left(x^{\prime}\right)>f(x)+\left\langle\nabla f(x), x^{\prime}-x\right\rangle \quad \forall x \neq x^{\prime},
$$
and $\lambda$-strongly-convex when
$$
f\left(x^{\prime}\right) \geq f(x)+\left\langle\nabla f(x), x^{\prime}-x\right\rangle+\frac{\lambda}{2}\left\|x-x^{\prime}\right\|^{2} \quad \forall x \neq x^{\prime} .
$$
We can add instantiate these inequalities for any pair $\left(x, x^{\prime}\right)$ and the reverse $\left(x^{\prime}, x\right)$ and combine them and get that convexity implies
$$
0 \leq\left\langle\nabla f\left(x^{\prime}\right)-\nabla f(x), x^{\prime}-x\right\rangle \quad \forall x, x^{\prime},
$$
strict convexity implies
$$
0<\left\langle\nabla f\left(x^{\prime}\right)-\nabla f(x), x^{\prime}-x\right\rangle \quad \forall x \neq x^{\prime},
$$
and strong convexity implies
$$
\lambda\left\|x-x^{\prime}\right\|^{2} \leq\left\langle\nabla f\left(x^{\prime}\right)-\nabla f(x), x^{\prime}-x\right\rangle \quad \forall x, x^{\prime} .
$$
There are also versions of all of these for nondifferentiable convex functions using subdifferentials, see (Hiriart-Urruty and Lemaréchal 2001).
\item[-] (Hessian ("first-order") view.) When $f$ is twice-differentiable, convexity implies
$$
\nabla^{2} f(x) \succeq 0 \quad \forall x,
$$
strict convexity implies
$$
\nabla^{2} f(x) \succ 0 \quad \forall x,
$$
and $\lambda$-strong-convexity implies
$$
\nabla^{2} f(x) \succeq \lambda I \quad \forall x .
$$
\end{itemize}

For GF, we use the same potential, but indeed start from the telescoping sum, which can be viewed as a Riemann sum corresponding to the following application of FTC:
$$
\begin{aligned}
\frac{1}{2}\|w(t)-z\|_{2}^{2}-\frac{1}{2}\|w(0)-z\|_{2}^{2} & =\frac{1}{2} \int_{0}^{t} \frac{\mathrm{~d}}{\mathrm{~d} s}\|w(s)-z\|_{2}^{2} \mathrm{~d} s \\
& =\int_{0}^{t}\left\langle\frac{\mathrm{~d} w}{\mathrm{~d} s}, w(s)-z\right\rangle \mathrm{d} s \\
& =\int_{0}^{t}\langle\nabla \widehat{\mathcal{R}}(w(s)), z-w(s)\rangle \mathrm{d} s \\
& \leq \int_{0}^{t}(\widehat{\mathcal{R}}(z)-\widehat{\mathcal{R}}(w(s))) \mathrm{d} s
\end{aligned}
$$

Theorem 7.4 For any $z \in \mathbb{R}^{d}$, GF satisfies
$$
\begin{aligned}
t \widehat{\mathcal{R}}(w(t))+\frac{1}{2}\|w(t)-z\|_{2}^{2} & \leq \int_{0}^{t} \widehat{\mathcal{R}}(z) \mathrm{d} s+\frac{1}{2}\|w(0)-z\|_{2}^{2} \\
& =t \widehat{\mathcal{R}}(z)+\frac{1}{2}\|w(0)-z\|_{2}^{2}
\end{aligned}
$$

Remark 7.6 ("units" of GD and GF: t vs $\frac{t}{\beta}$ ) Here's a back-of-the-envelope calculation to see why $t$ becomes $t / \beta$ and why they are really the same, and not a sloppiness of the analysis.
\begin{itemize}
\item[-] Suppose $\|\nabla \widehat{\mathcal{R}}(w)\| \approx 1$ for sake of illustration.
\item[-] The "distance traveled" by GD is
$$
\left\|w_{t}-w_{0}\right\|=\left\|\frac{1}{\beta} \sum_{i} \nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\| \leq \sum_{i} \frac{1}{\beta}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\| \approx \frac{t}{\beta} .
$$
\item[-] The "distance traveled" by GF is (via Jensen)
$$
\begin{aligned}
\|w(t)-w(0)\| & =\left\|\int_{0}^{t} \nabla \widehat{\mathcal{R}}(w(s)) \mathrm{d} s\right\|=\left\|\frac{1}{t} \int_{0}^{t} t \nabla \widehat{\mathcal{R}}(w(s)) \mathrm{d} s\right\| \\
& \leq \frac{1}{t} \int_{0}^{t}\|t \nabla \widehat{\mathcal{R}}(w(s))\| \mathrm{d} s \approx t
\end{aligned}
$$
\end{itemize}

Remark 7.7 (potential functions)
\begin{itemize}
\item[-] For critical points, the potential was $\widehat{\mathcal{R}}(w(s))$ (or arguably $\|\nabla \widehat{\mathcal{R}}(w(s))\|_{2}^{2}$ ).
\item[-] Here, the potential was $\|w(s)-z\|_{2}^{2}$. This particular choice is widespread in optimization. It is interesting since it is not part of the objective function; it's some gradient descent magic?
\end{itemize}
We can use similar objective functions with deep learning, without smoothness (!).
Remark 7.8 (rates) Some rules of thumb (not comprehensive, and there are other ways).
\begin{itemize}
\item[-] $\frac{1}{t}$ is often a smoothness argument as above.
\item[-] $\frac{1}{\sqrt{t}}$ uses Lipschitz (thus $\|\nabla \widehat{\mathcal{R}}\|=\mathcal{O}(1)$ ) in place of smoothness upper bound on $\|\nabla \widehat{\mathcal{R}}\|$.
\item[-] $\frac{1}{t^{2}}$ uses "acceleration," which is a fancy momentum inside the gradient.
\end{itemize}
\begin{itemize}
\item[-] $\exp (-\mathcal{O}(t))$ uses strong convexity (or other fine structure on $\widehat{\mathcal{R}}$ ).
\item[-] Stochasticity changes some rates and what is possible, but there are multiple settings and inconsistent terminology.
\end{itemize}

\subsection*{7.2 Strong convexity}

Recall one of our definitions of strong convexity: say that $\widehat{\mathcal{R}}$ is $\lambda$-strongly-convex ( $\lambda$-sc) when
$$
\widehat{\mathcal{R}}\left(w^{\prime}\right) \geq \widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle+\frac{\lambda}{2}\left\|w^{\prime}-w\right\|^{2} ;
$$
see Remark 7.5 (characterizing convexity) for more forms.
Example 7.2 (least squares) Earlier we pointed out
$$
\frac{1}{2}\left\|X w^{\prime}-w^{\prime}\right\|^{2}=: \widehat{\mathcal{R}}\left(w^{\prime}\right)=\widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle+\frac{1}{2}\left\|X w^{\prime}-X w\right\|^{2}
$$
and
$$
\sigma_{\min }(X)\left\|w^{\prime}-w\right\|^{2} \leq\left\|X w^{\prime}-X w\right\|^{2} \leq \sigma_{\max }(X)\left\|w^{\prime}-w\right\|^{2} .
$$
The latter implies a smoothness upper bound we used, now we know the former implies strong convexity. (We can also say that both hold with equality using the special seminorm $\|v\|_{X}=\|X v\|$.) We can also verify these properties by noting $\nabla^{2} \widehat{\mathcal{R}}=X^{\top} X$.

Example 7.3 (regularization) Define regularized risk $\widehat{\mathcal{R}}_{\lambda}(w):=\widehat{\mathcal{R}}(w)+\lambda\|w\|^{2} / 2$.
If $\widehat{\mathcal{R}}$ is convex, then $\widehat{\mathcal{R}}_{\lambda}$ is $\lambda$-sc:
\begin{itemize}
\item[-] A quick check is that if $f$ is twice-differentiable, then $\nabla^{2} \widehat{\mathcal{R}}_{\lambda}=\nabla^{2} \widehat{\mathcal{R}}+\lambda I \succeq 0+\lambda I$.
\item[-] Alternatively, it also follows by summing the inequalities
$$
\begin{aligned}
\widehat{\mathcal{R}}\left(w^{\prime}\right) & \geq \widehat{\mathcal{R}}(w)+\left\langle\nabla \widehat{\mathcal{R}}(w), w^{\prime}-w\right\rangle, \\
\lambda\left\|w^{\prime}\right\|^{2} / 2 & =\lambda\|w\|^{2} / 2+\left\langle\lambda w, w^{\prime}-w\right\rangle+\lambda\left\|w^{\prime}-w\right\|^{2} / 2 .
\end{aligned}
$$
\end{itemize}
Another very useful property is that $\lambda$-sc gives a way to convert gradient norms to suboptimality.
Lemma 7.1 Suppose $\widehat{\mathcal{R}}$ is $\lambda$-sc. Then
$$
\forall w . \quad \widehat{\mathcal{R}}(w)-\inf _{v} \widehat{\mathcal{R}}(v) \leq \frac{1}{2 \lambda}\|\nabla \widehat{\mathcal{R}}(w)\|^{2} .
$$

Remark 7.9 Smoothness gave $\frac{1}{2 \beta}\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2} \leq \widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}\left(w_{i+1}\right)$.
Proof. Let $w$ be given, and define the convex quadratic
$$
Q_{w}(v):=\widehat{\mathcal{R}}(w)+\langle\nabla \widehat{\mathcal{R}}(w), v-w\rangle+\frac{\lambda}{2}\|v-w\|^{2},
$$
which attains its minimum at $\bar{v}:=w-\nabla \widehat{\mathcal{R}}(w) / \lambda$. By definition $\lambda$-sc,
$$
\inf _{v} \widehat{\mathcal{R}}(v) \geq \inf _{v} Q_{w}(v)=Q_{w}(\bar{v})=\widehat{\mathcal{R}}(w)-\frac{1}{2 \lambda}\|\nabla \widehat{\mathcal{R}}(w)\|^{2} .
$$
\begin{itemize}
\item[] Remark 7.10 (stopping conditions) Say our goal is to find $w$ so that $\widehat{\mathcal{R}}(w)-\inf _{v} \widehat{\mathcal{R}}(v) \leq \epsilon$. When do we stop gradient descent?
\begin{itemize}
\item[-] The $\lambda$-sc case is easy: by the preceding lemma, we know that we can stop when $\|\nabla \widehat{\mathcal{R}}(w)\| \leq \sqrt{2 \lambda \epsilon}$.
\item[-] Another easy case is when $\inf _{v} \widehat{\mathcal{R}}(v)$ is known, and we just watch $\widehat{\mathcal{R}}\left(w_{i}\right)$. E.g., in classification tasks, deep networks are expect to get 0. For things like deep RL, once again it becomes a problem.
\item[-] Many software packages use heuristics. Some people just run their methods as long as possible. In convex cases, sometimes we can compute duality gaps.
\end{itemize}
\end{itemize}

Remark 7.11 (Regularization and boundedness)
\begin{itemize}
\begin{itemize}
\item[-] Given $\widehat{\mathcal{R}}_{\lambda}(w)=\widehat{\mathcal{R}}(w)+\lambda\|w\|^{2} / 2$ with $\widehat{\mathcal{R}} \geq 0$, optimal point $\bar{w}$ satisfies
$$
\frac{\lambda}{2}\|\bar{w}\|_{2}^{2} \leq \widehat{\mathcal{R}}_{\lambda}(\bar{w}) \leq \widehat{\mathcal{R}}_{\lambda}(0)=\widehat{\mathcal{R}}(0),
$$
thus it suffices to search over bounded set $\left\{w \in \mathbb{R}^{p}:\|w\|^{2} \leq 2 \widehat{\mathcal{R}}(0) / \lambda\right\}$. This can often be plugged directly into generalization bounds.
\item[-] In deep learning, this style of regularization ("weight decay") is indeed used, but it isn't necessary for generalization, and is much smaller than what many generalization analyses suggest, and thus its overall role is unclear.
\end{itemize}
\end{itemize}
[ mjt o: I shuold lemmas lemmas giving level set containment, and existence of minimizers.]

\subsection*{7.2.1 Rates when strongly convex and smooth}

Theorem 7.5 Suppose $\widehat{\mathcal{R}}$ is $\lambda$-sc and $\beta$-smooth, and GD is run with step size 1/β. Then a minimum $\bar{w}$ exists, and
$$
\begin{aligned}
\widehat{\mathcal{R}}\left(w_{t}\right)-\widehat{\mathcal{R}}(\bar{w}) & \leq\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}(\bar{w})\right) \exp (-t \lambda / \beta), \\
\left\|w_{t}-\bar{w}\right\|^{2} & \leq\left\|w_{0}-\bar{w}\right\|^{2} \exp (-t \lambda / \beta) .
\end{aligned}
$$
Proof. Using previously-proved Lemmas from smooothness and strong convexity,
$$
\begin{aligned}
\widehat{\mathcal{R}}\left(w_{i+1}\right)-\widehat{\mathcal{R}}(\bar{w}) & \leq \widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}(\bar{w})-\frac{\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|^{2}}{2 \beta} \\
& \leq \widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}(\bar{w})-\frac{2 \lambda\left(\widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}(\bar{w})\right)}{2 \beta} \\
& \leq\left(\widehat{\mathcal{R}}\left(w_{i}\right)-\widehat{\mathcal{R}}(\bar{w})\right)(1-\lambda / \beta),
\end{aligned}
$$
which gives the first bound by induction since
$$
\prod_{i<t}(1-\lambda / \beta) \leq \prod_{i<t} \exp (-\lambda / \beta)=\exp (-t \lambda / \beta) .
$$

For the second guarantee, expanding the square as usual,
$$
\begin{aligned}
\left\|w^{\prime}-\bar{w}\right\|^{2}= & \|w-\bar{w}\|^{2}+\frac{2}{\beta}\langle\nabla \widehat{\mathcal{R}}(w), \bar{w}-w\rangle+\frac{1}{\beta^{2}}\|\nabla \widehat{\mathcal{R}}(w)\|^{2} \\
\leq & \|w-\bar{w}\|^{2}+\frac{2}{\beta}\left(\widehat{\mathcal{R}}(\bar{w})-\widehat{\mathcal{R}}(w)-\frac{\lambda}{2}\|\bar{w}-w\|_{2}^{2}\right) \\
& \quad+\frac{1}{\beta^{2}}\left(2 \beta\left(\widehat{\mathcal{R}}(w)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right)\right) \\
= & (1-\lambda / \beta)\|w-\bar{w}\|^{2}+\frac{2}{\beta}\left(\widehat{\mathcal{R}}(\bar{w})-\widehat{\mathcal{R}}(w)+\widehat{\mathcal{R}}(w)-\widehat{\mathcal{R}}\left(w^{\prime}\right)\right) \\
\leq & (1-\lambda / \beta)\|w-\bar{w}\|^{2},
\end{aligned}
$$
which gives the argument after a similar induction argument as before.
Remark 7.12
\begin{itemize}
\item[-] $\beta / \lambda$ is sometimes called the condition number, based on linear system solvers, where it is $\sigma_{\text {max }}(X) / \sigma_{\text {min }}(X)$ as in least squares. Note that $\beta \geq \lambda$ and a good condition numbers improves these bounds.
\item[-] Setting the bounds to $\epsilon$, it takes a linear number of iterations to learn a linear number of bits of $\bar{w}$.
\item[-] Much of the analysis we've done goes through if the norm pair ( $\|\cdot\|_{2},\|\cdot\|_{2}$ ) is replaced with $\left(\|\cdot\|,\|\cdot\|_{*}\right)$ where the latter dual norm is defined as
$$
\|s\|_{*}=\sup \{\langle s, w\rangle:\|w\| \leq 1\} ;
$$
for instance, we can define $\beta$-smooth wrt $\|\cdot\|$ as
$$
\left\|\nabla \widehat{\mathcal{R}}(w)-\nabla \widehat{\mathcal{R}}\left(w^{\prime}\right)\right\|_{*} \leq \beta\left\|w-w^{\prime}\right\| .
$$
\end{itemize}
Next let's handle the gradient flow.
Theorem 7.6 If $\widehat{\mathcal{R}}$ is $\lambda$-sc, a minimum $\bar{w}$ exists, and the GF $w(t)$ satisfies
$$
\begin{aligned}
\|w(t)-\bar{w}\|^{2} & \leq\|w(0)-\bar{w}\|^{2} \exp (-2 \lambda t), \\
\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(\bar{w}) & \leq(\widehat{\mathcal{R}}(w(0))-\widehat{\mathcal{R}}(\bar{w})) \exp (-2 t \lambda) .
\end{aligned}
$$

Proof. By first-order optimality in the form $\nabla \widehat{\mathcal{R}}(\bar{w})=0$, then
$$
\begin{aligned}
\frac{\mathrm{d}}{\mathrm{~d} t} \frac{1}{2}\|w(t)-\bar{w}\|^{2} & =\langle w(t)-\bar{w}, \dot{w}(t)\rangle \\
& =-\langle w(t)-\bar{w}, \nabla \widehat{\mathcal{R}}(w(t))-\nabla \widehat{\mathcal{R}}(\bar{w})\rangle \\
& \leq-\lambda\|w(t)-\bar{w}\|^{2} .
\end{aligned}
$$
By Grönwall's inequality, this implies
$$
\begin{aligned}
\|w(t)-\bar{w}\|^{2} & \leq\|w(0)-\bar{w}\|^{2} \exp \left(-\int_{0}^{t} 2 \lambda \mathrm{~d} s\right) \\
& \leq\|w(0)-\bar{w}\|^{2} \exp (-2 \lambda t),
\end{aligned}
$$
which establishes the guarantee on distances to initialization. For the objective function guarantee,
$$
\begin{aligned}
\frac{\mathrm{d}}{\mathrm{~d} t}(\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(\bar{w})) & =\langle\nabla \widehat{\mathcal{R}}(w(t)), \dot{w}(t)\rangle \\
& =-\|\nabla \widehat{\mathcal{R}}(w(t))\|^{2} \leq-2 \lambda(\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(\bar{w})) .
\end{aligned}
$$
Grönwall's inequality implies
$$
\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(\bar{w}) \leq(\widehat{\mathcal{R}}(w(0))-\widehat{\mathcal{R}}(\bar{w})) \exp (-2 t \lambda) .
$$

Remark 7.13 As in all other rates proved for GF and GD, time $t$ is replaced by "arc length units" $t / \beta$.

We have strayed a little from our goals by producing laborious proofs that not only separate the objective function and the distances, but also require minimizers. Interestingly, we can resolve this by changing the step size to a large (seemingly worse?) one.

Theorem 7.7 Suppose $\widehat{\mathcal{R}}$ is $\beta$-smooth and $\lambda$-sc, and a constant step size $\frac{2}{\beta+\lambda}$. Then, for any $z$,
$$
\widehat{\mathcal{R}}\left(w_{t}\right)-\widehat{\mathcal{R}}(z)+\frac{\lambda}{2}\left\|w_{t}-z\right\|^{2} \leq\left[\frac{\beta-\lambda}{\beta+\lambda}\right]^{t}\left(\widehat{\mathcal{R}}\left(w_{0}\right)-\widehat{\mathcal{R}}(z)+\frac{\lambda}{2}\left\|w_{0}-z\right\|^{2}\right) .
$$

Proof. Homework problem .
Remark 7.14 (standard rates with strong convexity) Compared with standard proofs in the literature (Nesterov 2003, chap. 2), the preceding bound with step size $2 /(\beta+\lambda)$ is possibly loose: it seems possible to have a $2 t$ and not just $t$ in the exponent, albeit after adjusting the other terms (and depending explicitly on minimizers). [ mjt®: I need to resolve what's going on here...]

Moreover, another standard rate given in the literature is $1 / t$ under just strong convexity (no smoothness); however, this requires a step size $\eta_{i}:=(\lambda(i+1))^{-1}$.

\subsection*{7.3 Stochastic gradients}

Let's generalize gradient descent, and consider the iteration
$$
w_{i+1}:=w_{i}-\eta_{i} g_{i},
$$
where each $g_{i}$ is merely some vector. If $g_{i}:=\nabla \widehat{\mathcal{R}}\left(w_{i}\right)$, then we have gradient descent, but in general we only approximate it. Later in this section, we'll explain how to make $g_{i}$ a "stochastic gradient."

Our first step is to analyze this in our usual way with our favorite potential function, but accumulating a big error term: using convexity of $\mathcal{R}$ and choosing a constant step size $\eta_{i}:=\eta \geq 0$ for simplicity,
$$
\begin{aligned}
\left\|w_{i+1}-z\right\|^{2} & =\left\|w_{i}-\eta g_{i}-z\right\|^{2} \\
& =\left\|w_{i}-z\right\|^{2}-2 \eta_{i}\left\langle g_{i}, w_{i}-z\right\rangle+\eta^{2}\left\|g_{i}\right\|^{2} \\
& =\left\|w_{i}-z\right\|^{2}+2 \eta\left\langle g_{i}-\nabla \mathcal{R}\left(w_{i}\right)+\nabla \mathcal{R}\left(w_{i}\right), z-w_{i}\right\rangle+\eta^{2}\left\|g_{i}\right\|^{2} \\
& \leq\left\|w_{i}-z\right\|^{2}+2 \eta(\mathcal{R}(z)-\mathcal{R}\left(w_{i}\right)+\underbrace{\left\langle g_{i}-\nabla \mathcal{R}\left(w_{i}\right), z-w_{i}\right\rangle}_{\epsilon_{i}})+\eta^{2}\left\|g_{i}\right\|^{2},
\end{aligned}
$$
which after rearrangement gives
$$
2 \eta \mathcal{R}\left(w_{i}\right) \leq 2 \eta \mathcal{R}(z)+\left\|w_{i}-z\right\|^{2}-\left\|w_{i+1}-z\right\|^{2}+2 \eta \epsilon_{i}+\eta^{2}\left\|g_{i}\right\|^{2},
$$
and applying $\frac{1}{2 \eta t} \sum_{i<t}$ to both sides gives
$$
\frac{1}{t} \sum_{i<t} \mathcal{R}\left(w_{i}\right) \leq \mathcal{R}(z)+\frac{\left\|w_{0}-z\right\|^{2}-\left\|w_{t}-z\right\|^{2}}{2 \eta t}+\frac{1}{t} \sum_{i<t}\left(\epsilon_{i}+\frac{\eta}{2}\left\|g_{i}\right\|^{2}\right) .
$$
The following lemma summarizes this derivation.
Lemma 7.2 Suppose $\mathcal{R}$ convex; set $G:=\max _{i}\left\|g_{i}\right\|_{2}$, and $\eta:=\frac{c}{\sqrt{t}}$. For any $z$,
$$
\mathcal{R}\left(\frac{1}{t} \sum_{i<t} w_{i}\right) \leq \frac{1}{t} \sum_{i<t} \mathcal{R}\left(w_{i}\right) \leq \mathcal{R}(z)+\frac{\left\|w_{0}-z\right\|^{2}}{2 c \sqrt{t}}+\frac{c G^{2}}{2 \sqrt{t}}+\frac{1}{t} \sum_{i<t} \epsilon_{i} .
$$

Proof. This follows from the earlier derivation after plugging in $G, \eta=c / \sqrt{t}$, and applying Jensen's inequality to the left hand side.

Remark 7.15
\begin{itemize}
\item[-] We get a bound on the averaged iterate or a minimum iterate, but not the last iterate! (We'll revisit this later.) Averaged iterates are often suggested in theory, but rare in applied classification (afaik), but I've heard of them used in deep RL; OTOH, averaging seems weird with nonconvexity?
\item[-] $\eta=c / \sqrt{t}$ trades off between terms. If $t$ not fixed in advance, can use $\eta_{i}=c / \sqrt{1+i}$, but I'd rather shorten lecture a little by avoiding the needed algebra with non-constant step sizes, and for deep learning at least this style seems to not work well.
\item[-] This analysis works fine with $\nabla \mathcal{R}\left(w_{i}\right)$ replaced with subgradient $s_{i} \in \partial \mathcal{R}\left(w_{i}\right)$.
\item[-] Suppose $\left\|\nabla \mathcal{R}\left(w_{i}\right)\right\| \leq G$ and set $D:=\max _{i}\left\|w_{i}-z\right\|$, then by Cauchy-Schwarz
$$
\frac{1}{t} \sum_{i<t} \epsilon_{i} \leq \frac{1}{t} \sum_{i<t}\left\langle g_{i}-\nabla \mathcal{R}\left(w_{i}\right), z-w_{i}\right\rangle \leq 2 G D,
$$
which does not go to 0 with $t$ ! Thus more structure needed on $\epsilon_{i}$, this worst-case argument is bad.
\item[-] This proof easily handles projection to convex closed sets: replace $w_{i}-\eta g_{i}$ with $\Pi_{S}\left(w_{i}-\right.$ $\eta g_{i}$ ), and within the proof use the non-expansive property of $\Pi_{S}$. This can be used to ensure that $D$ up above is not too large. (We'll return to this point.)
\end{itemize}

Now let us define the standard stochastic gradient oracle:
$$
\mathbb{E}\left[g_{i} \mid w_{\leq i}\right]=\nabla \mathcal{R}\left(w_{i}\right),
$$
where $w_{\leq i}$ signifies all randomness in $\left(w_{1}, \ldots, w_{i}\right)$.
Remark 7.16
\begin{itemize}
\item[-] We can't use an unconditional expectation because gradient at $w_{i}$ should rely upon random variable $w_{i}$ !
\end{itemize}
\begin{itemize}
\item[-] One way to satisfy this: sample $(x, y)$, and set $g_{i}:=\ell^{\prime}\left(y f\left(x ; w_{i}\right)\right) y \nabla_{w} f\left(x ; w_{i}\right)$; conditioned on $w_{\leq i}$, the only randomness is in $(x, y)$, and the conditional expectation is a gradient over the distribution!
\end{itemize}

Indeed, this setup allows the expectation to be nicely interpreted as an iterated integral over $\left(x_{1}, y_{1}\right)$, then $\left(x_{2}, y_{2}\right)$, and so on. The stochastic gradient $g_{i}$ depends on $\left(x_{i}, y_{i}\right)$ and $w_{i}$, but $w_{i}$ does not depend on $\left(x_{i}, y_{i}\right)$, rather on $\left(\left(x_{j}, y_{j}\right)\right)_{j=1}^{i-1}$.
\begin{itemize}
\item[-] It's standard to sample a minibatch and average the $g_{i}$ obtained from each, which ostensibly has the same conditional mean as $g_{i}$, but improved variance. It can be hard to analyze this.
\item[-] Stochastic minibatch gradient descent is standard for deep networks. However, there is a delicate interplay between step size, minibatch size, and number of training epochs (Shallue et al. 2018).
\item[-] Annoyingly, there are many different settings for stochastic gradient descent, but they refer to themselves in the same way and it requires a closer look to determine the precise setting.
\item[-] Previous slide suggested $(x, y)$ is a fresh sample from the distribution; in this case, we are doing stochastic gradient descent on he population directly!
\item[-] We can also resample the training set, in which case $\mathcal{R}$ is our usual empirical risk, and now the randomness is under our control (randomized algorithm, not random data from nature). The "SVRG/SDCA/SAG/etc" papers are in this setting, as are some newer SGD papers. Since people typically do multiple passes over the time, perhaps this setting makes sense.
\item[-] There are many deep learning papers that claim SGD does miraculous things to the optimization process. Unfortunately, none of these seem to come with a compelling and general theoretical analysis. Personally I don't know if SGD works further miracles (beyond computational benefits), but it's certainly interesting!
\end{itemize}

Now let's work towards our goal of showing that, with high probability, our stochastic gradient method does nearly as well as a regular gradient method. (We will not show any benefit to stochastic noise, other than computation!)

Our main tool is as follows.
Theorem 7.8 (Azuma-Hoeffding) Suppose $\left(Z_{i}\right)_{i=1}^{n}$ is a martingale difference sequence $\left(\mathbb{E}\left(Z_{i} \mid Z_{<i}\right)=0\right)$ and $\mathbb{E}\left|Z_{i}\right| \leq R$. Then with probability at least $1-\delta$,
$$
\sum_{i} Z_{i} \leq R \sqrt{2 t \ln (1 / \delta)} .
$$

Proof omitted, though we'll sketch some approaches in a few weeks.
We will use this inequality to handle $\sum_{i<t} \epsilon_{i}$. Firstly, we must show the desired expectations are
zero. To start,
$$
\begin{aligned}
\mathbb{E}\left[\epsilon_{i} \mid w_{\leq i}\right] & =\mathbb{E}\left[\left\langle g_{i}-\nabla \mathcal{R}\left(w_{i}\right), z-w_{i}\right\rangle \mid w_{\leq i}\right] \\
& =\left\langle\mathbb{E}\left[g_{i}-\nabla \mathcal{R}\left(w_{i}\right) \mid w_{\leq i}\right], z-w_{i}\right\rangle \\
& =\left\langle 0, z-w_{i}\right\rangle \\
& =0 .
\end{aligned}
$$
Next, by Cauchy-Schwarz and the triangle inequality,
$$
\mathbb{E}\left|\epsilon_{i}\right|=\mathbb{E}\left|\left\langle g_{i}-\nabla \widehat{\mathcal{R}}\left(w_{i}\right), w_{i}-z\right\rangle\right| \leq \mathbb{E}\left(\left\|g_{i}\right\|+\left\|\nabla \widehat{\mathcal{R}}\left(w_{i}\right)\right\|\right)\left\|w_{i}-z\right\| \leq 2 G D .
$$
Consequently, by Azuma-Hoeffding, with probability at least $1-\delta$,
$$
\sum_{i} \epsilon_{i} \leq 2 G D \sqrt{2 t \ln (1 / \delta)} .
$$
Plugging this into the earlier approximate gradient lemma gives the following. [ mjt : should give explicit cref]

Lemma 7.3 Suppose $\mathcal{R}$ convex; set $G:=\max _{i}\left\|g_{i}\right\|_{2}$, and $\eta:=\frac{1}{\sqrt{t}}, D \geq \max _{i}\left\|w_{i}-z\right\|$, and suppose $g_{i}$ is a stochastic gradient at time $i$. With probability at least $1-\delta$,
$$
\begin{aligned}
\mathcal{R}\left(\frac{1}{t} \sum_{i<t} w_{i}\right) & \leq \frac{1}{t} \sum_{i<t} \mathcal{R}\left(w_{i}\right) \\
& \leq \mathcal{R}(z)+\frac{D^{2}}{2 \sqrt{t}}+\frac{G^{2}}{2 \sqrt{t}}+\frac{2 D G \sqrt{2 \ln (1 / \delta)}}{\sqrt{t}} .
\end{aligned}
$$

Remark 7.17
\begin{itemize}
\item[-] If we tune $\eta=c / \sqrt{t}$ here, we only get a $D G$ term. [ mjt : I should do it]
\item[-] We can ensure $D$ is small by projecting to a small set each iteration. By the contractive property of projections, the analysis still goes through.
\item[-] By the tower property of conditional expectation, meaning $\mathbb{E}=\mathbb{E} \mathbb{E}\left[\cdot \mid w_{\leq i}\right]$, without Azuma-Hoeffding we easily get a bound on the expected average error:
$$
\mathbb{E}\left[\frac{1}{t} \sum_{i<t} \mathcal{R}\left(w_{i}\right)\right] \leq \mathcal{R}(z)+\frac{\left\|w_{0}-z\right\|^{2}}{2 \sqrt{t}}+\frac{G^{2}}{2 \sqrt{t}} .
$$
\item[-] If the preceding bound in expectation is sufficient, expected is enough, a more careful analysis lets us use the last iterate (Shamir and Zhang 2013); AFAIK a high probability version still doesn't exist.
\item[-] The Martingale structure is delicate: if we re-use even a single data-point, then we can't treat $\mathcal{R}$ as the population risk, but instead as the empirical risk. [ mjt : and here my notation is truly frustrating.]
\item[-] In practice, randomly sampling a permutation over the training data at the beginning of each epoch is common; it can be hard to analyze.
\end{itemize}
\begin{itemize}
\begin{itemize}
\item[-] Why SGD in ML? In statistical problems, we shouldn't expect test error better than $\frac{1}{\sqrt{n}}$ or $\frac{1}{n}$ anyway, so we shouldn't optimize to crazy accuracy. With SGD, the per-iteration cost is low. Meanwhile, heavyweight solvers like Newton methods require a massive per-iteration complexity, with the promise of crazy accuracy; but, again we don't need that crazy accuracy here. [ mjt®: summarize as "computation."]
\end{itemize}
\end{itemize}

\section*{8 Two NTK-based optimization proofs near initializatikon}

Here we will show our first optimization guarantees for (shallow) networks: one based on strong convexity, and one based on smoothness.
under construction.

\subsection*{8.1 Strong convexity style NTK optimization proof}
(include preamble saying this looks like + theorem:sc_smooth?)\{.mjt\} Theorem 7.5
Finally we will prove (rather than assert) that we can stay close to initialization long enough to get a small risk with an analysis that is essentially convex, essentially following the NTK (Taylor approximation).
\begin{itemize}
\item[-] This proof is a simplification of one by Chizat and Bach (2019). There are enough differences that it's worth checking the original.
\begin{itemize}
\item[-] That paper highlights a "scaling phenomenon" as an explanation of the NTK. Essentially, increasing with always decreases initialization variance, and the paper argues this corresponds to "zooming in" on the Taylor expansion in function space, and flattening the dynamics.
\item[-] This "scaling perspective" pervades much of the NTK literature and I recommend looking at (Chizat and Bach 2019) for further discussion; I do not discuss it much in this course or even in this proof, though I keep Chizat's $\alpha>0$ scale parameter.
\end{itemize}
\item[-] This proof comes after many earlier NTK analyses, e.g., (Jacot, Gabriel, and Hongler 2018; Simon S. Du et al. 2018; Allen-Zhu, Li, and Liang 2018; Arora, Du, Hu, Li, and Wang 2019). I like the proof by (Chizat and Bach 2019) very much and learned a lot from it; it was the most natural for me to teach. OTOH, it is quite abstract, and we'll need homework problems to boil it down further.
\end{itemize}

Basic notation. For convenience, bake the training set into the predictor:
$$
f(w):=\left[\begin{array}{c}
f\left(x_{1} ; w\right) \\
\vdots \\
f\left(x_{n} ; w\right)
\end{array}\right] \in \mathbb{R}^{n} .
$$
We'll be considering squared loss regression:
$$
\widehat{\mathcal{R}}(\alpha f(w)):=\frac{1}{2}\|\alpha f(w)-y\|^{2}, \quad \widehat{\mathcal{R}}_{0}:=\widehat{\mathcal{R}}(\alpha f(w(0))),
$$
where $\alpha>0$ is a scale factor we'll optimize later. [ mjt : maybe I should use $\mathcal{L}$ not $\widehat{\mathcal{R}}$ since unnormalized.]

We'll consider gradient flow:
$$
\begin{aligned}
\dot{w}(t) & :=-\nabla_{w} \widehat{\mathcal{R}}(\alpha f(w(t)))=-\alpha J_{t}^{\top} \nabla \widehat{\mathcal{R}}(\alpha f(w(t))), \\
\text { where } J_{t}:=J_{w(t)} & :=\left[\begin{array}{c}
\nabla f\left(x_{1} ; w(t)\right)^{\top} \\
\vdots \\
\nabla f\left(x_{n} ; w(t)\right)^{\top}
\end{array}\right] \in \mathbb{R}^{n \times p} .
\end{aligned}
$$
We will also explicitly define and track a flow $u(t)$ over the tangent model; what we care about is $w(t)$, but we will show that indeed $u(t)$ and $w(t)$ stay close in this setting. (Note that $u(t)$ is not needed for the analysis of $w(t)$.)
$$
\begin{aligned}
f_{0}(u) & :=f(w(0))+J_{0}(u-w(0)) . \\
\dot{u}(t) & :=-\nabla_{u} \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right)=-\alpha J_{0}^{\top} \nabla \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right) .
\end{aligned}
$$
Both gradient flows have the same initial condition:
$$
u(0)=w(0), \quad f_{0}(u(0))=f_{0}(w(0))=f(w(0)) .
$$

Remark 8.1 (initialization, width, etc)
\begin{itemize}
\item[-] Notice that the setup so far doesn't make any mention of width, neural networks, random initialization, etc.! It's all abstracted away! This is good and bad: the good is that it highlights the "scale" phenomenon, as $\alpha$ is the only concretely interpretable parameter here. On the downside, we need to do some work to get statements about width etc.
\end{itemize}

\section*{Assumptions.}
$$
\begin{align*}
\operatorname{rank}\left(J_{0}\right) & =n, \\
\sigma_{\min } & :=\sigma_{\min }\left(J_{0}\right)=\sqrt{\lambda_{\min }\left(J_{0} J_{0}^{\top}\right)}=\sqrt{\lambda_{n}\left(J_{0} J_{0}^{\top}\right)}>0,  \tag{4}\\
\sigma_{\max } & :=\sigma_{\max }\left(J_{0}\right)>0, \\
\left\|J_{w}-J_{v}\right\| & \leq \beta\|w-v\| .
\end{align*}
$$

Remark 8.2 ( $J_{0} J_{0}^{\top}$ has full rank, a "representation assumption") This is a "representation assumption" in an explicit sense: it implies the tangent model has exact solutions to the least squares problem, regardless of the choice of $y$, meaning the training error can always be made 0. In detail, consider the least squares problem solved by the tangent space:
$$
\min _{u \in \mathbb{R}^{p}} \frac{1}{2}\left\|f_{0}(u)-y\right\|^{2}=\min _{u \in \mathbb{R}^{p}} \frac{1}{2}\left\|J_{0} u-y_{0}\right\|^{2},
$$
where we have chosen $y_{0}:=y+J_{0} w(0)-f(w(0))$ for convenience. The normal equations for this least squares problem are
$$
J_{0}^{\top} J_{0} u=J_{0}^{\top} y_{0} .
$$
Let $J_{0}=\sum_{i=1}^{n} s_{i} u_{i} v_{i}^{\top}$ denote the SVD of $J_{0}$, which has $n$ terms by the rank assumption; the corresponding pseudoinverse is $J_{0}^{\dagger}=\sum_{i=1}^{n} s_{i}^{-1} v_{i} u_{i}^{\top}$. Multiplying both sides by $\left(J_{0}^{\dagger}\right)^{\top}$,
$$
J_{0} u=\left(J_{0}^{\dagger}\right)^{\top} J_{0}^{\top} J_{0} u=\left(J_{0}^{\dagger}\right)^{\top} J_{0}^{\top} y_{0}=\left[\sum_{i=1}^{n} u_{i} u_{i}^{\top}\right] y_{0}=y_{0},
$$
where the last step follows since $\left[\sum_{i} u_{i} u_{i}^{\top}\right]$ is idempotent and full rank, and therefore the identity matrix. In particular, we can choose $\hat{u}=J_{0}^{\dagger} y_{0}$, then $J_{0} \hat{u}=\left[\sum_{i} u_{i} u_{i}^{\top}\right] y_{0}=y_{0}$, and in particular
$$
\frac{1}{2}\left\|f_{0}(\hat{u})-y\right\|^{2}=\frac{1}{2}\left\|J_{0} \hat{u}-y_{0}\right\|^{2}=0 .
$$
As such, the full rank assumption is explicitly a representation assumption: we are forcing the tangent space least squares problem to always have solutions.

Theorem 8.1 (see also (Theorem 3.2, Chizat and Bach 2019)) Assume eq. 4 and $\alpha \geq$ $\frac{\beta \sqrt{1152 \sigma_{\text {max }}^{2} \widehat{\mathcal{R}}_{0}}}{\sigma_{\text {min }}^{3}}$. Then
$$
\begin{aligned}
\max \left\{\widehat{\mathcal{R}}(\alpha f(w(t))), \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right)\right\} & \leq \widehat{\mathcal{R}}_{0} \exp \left(-t \alpha^{2} \sigma_{\min }^{2} / 2\right), \\
\max \{\|w(t)-w(0)\|,\|u(t)-w(0)\|\} & \leq \frac{3 \sqrt{8 \sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\alpha \sigma_{\min }^{2}} .
\end{aligned}
$$

Remark 8.3 (shallow case) To get a handle on the various abstract constants and what they mean, consider the shallow case, namely $f(x ; w)=\sum_{j} s_{j} \sigma\left(w_{j}^{\top} x\right)$, where $s_{j} \in\{ \pm 1\}$ is not trained, and each $w_{j}$ is trained.
Smoothness constant. Let $X \in \mathbb{R}^{n \times d}$ be a matrix with the $n$ training inputs as rows, and suppose $\sigma$ is $\beta_{0}$-smooth. Then
$$
\begin{aligned}
\left\|J_{w}-J_{v}\right\|_{2}^{2} & =\sum_{i, j}\left\|x_{i}\right\|^{2}\left(\sigma^{\prime}\left(w_{j}^{\top} x_{i}\right)-\sigma^{\prime}\left(v_{j}^{\top} x_{i}\right)\right)^{2} \\
& \leq \sum_{i, j}\left\|x_{i}\right\|^{4} \beta_{0}^{2}\left\|w_{j}-v_{j}\right\|^{2} \\
& =\beta_{0}^{2}\|X\|_{\mathrm{F}}^{4}\|w-v\|^{2} .
\end{aligned}
$$
Thus $\beta=\beta_{0}\|X\|_{\mathrm{F}}^{2}$ suffices, which we can ballpark as $\beta=\Theta(n)$.
Singular values. Now that we have an interpretation of the full rank assumption, ballpark the eigenvalues of $J_{0} J_{0}^{\top}$. By definition,
$$
\left(J_{0} J_{0}^{\top}\right)_{i, j}=\nabla f\left(x_{i} ; w(0)\right)^{\top} \nabla f\left(x_{j} ; w(0)\right) .
$$
Holding $i$ fixed and letting $j$ vary, we can view the corresponding column of $\left(J_{0} J_{0}^{\top}\right)$ as another feature representation, and $\operatorname{rank}\left(J_{0}\right)=n$ means none of these examples, in this feature representation, are linear combinations of others. This gives a concrete sense under which these eigenvalue assumptions are representation assumptions.

Now suppose each $w_{j}(0)$ is an iid copy of some random variable $v$. Then, by definition of $J_{0}$,
$$
\begin{aligned}
\underset{w(0)}{\mathbb{E}}\left(J_{0} J_{0}^{\top}\right)_{i, j} & =\underset{w(0)}{\mathbb{E}} \nabla f\left(x_{i} ; w(0)\right)^{\top} \nabla f\left(x_{j} ; w(0)\right) . \\
& =\underset{w(0)}{\mathbb{E}} \sum_{k} s_{k}^{2} \sigma^{\prime}\left(w_{k}(0)^{\top} x_{i}\right) \sigma^{\prime}\left(w_{k}(0)^{\top} x_{j}\right) x_{i}^{\top} x_{j} \\
& =m \underset{v}{\mathbb{E}} \sigma^{\prime}\left(v^{\top} x_{i}\right) \sigma^{\prime}\left(v^{\top} x_{j}\right) x_{i}^{\top} x_{j} .
\end{aligned}
$$
In other words, it seems reasonable to expect $\sigma_{\text {min }}$ and $\sigma_{\text {max }}$ to scale with $\sqrt{m}$.

\section*{Initial risk $\widehat{\mathcal{R}}_{0}$. Let's consider two different random initializations.}

In the first case, we use one of the fancy schemes we mentioned to force $f(w(0))=0$; e.g., we can make sure that $s_{j}$ is positive and negative an equal number of times, then sample $w_{j}$ for $s_{j}=+1$, and then make $w_{j}$ for $s_{j}=-1$ be the negation. With this choice, $\widehat{\mathcal{R}}_{0}=\|y\|^{2} / 2=\Theta(n)$.

On the other hand, if we do a general random initialization of both $s_{j}$ and $w_{j}$, then we can expect enough cancellation that, roughly, $f\left(x_{i} ; w(0)\right)=\Theta(\sqrt{m})$ (assuming $w_{j}$ 's variance is a constant and not depending on $m$ : that would defeat the purpose of separating out the scale parameter $\alpha$ ). then $\|\alpha f(w(0))\|^{2}=\Theta\left(\alpha^{2} m n\right)$, and $\widehat{\mathcal{R}}_{0}=\Theta\left(\alpha^{2} m n\right)$, and thus the lower bound condition on $\alpha$ will need to be checked carefully.

Combining all parameters. Again let's split into two cases, based on the initialization as discussed immediately above.
\begin{itemize}
\item[-] The case $\widehat{\mathcal{R}}_{0}=\Theta\left(\alpha^{2} n m\right)$. Using $\beta=\Theta(n)$, the condition on $\alpha$ indeed has $\alpha$ on both sides, and becomes
$$
\sigma_{\min }^{3} \geq \Omega\left(\beta \sigma_{\max } \sqrt{n m}\right)=\sigma_{\max } \Omega\left(\sqrt{m n^{3}}\right) .
$$
Since we said the singular values are of order $\sqrt{m}$, we get roughly $m^{3 / 2} \geq \sqrt{m^{2} n^{3}}$, thus $m \geq n^{3}$.
Since the lower bound on $\alpha$ turned into a lower bound on $m$, let's plug this $\widehat{\mathcal{R}}_{0}$ into the rates to see how they simplify:
$$
\begin{aligned}
\max \left\{\widehat{\mathcal{R}}(\alpha f(w(t))), \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right)\right\} & \leq \widehat{\mathcal{R}}_{0} \exp \left(-\frac{t \alpha^{2} \sigma_{\min }^{2}}{2}\right) \\
& =\mathcal{O}\left(\alpha^{2} n m \exp \left(-\frac{t \alpha^{2} \sigma_{\min }^{2}}{2}\right)\right), \\
\max \{\|w(t)-w(0)\|,\|u(t)-w(0)\|\} & \leq \frac{3 \sqrt{8 \sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\alpha \sigma_{\min }^{2}} \\
& =\mathcal{O}\left(\frac{\sqrt{\sigma_{\max }^{2} n m}}{\sigma_{\min }^{2}}\right) .
\end{aligned}
$$
In these inequalities, the distance to initialization is not affected by $\alpha$ : this makes sense, as the key work needed by the gradient flow is to clear the initial noise so that $y$ can be fit exactly. Meanwhile, the empirical risk rate does depend on $\alpha$, and is dominated by the exponential term, suggesting that $\alpha$ should be made arbitrarily large. There is indeed a catch limiting the reasonable choices of $\alpha$, as will be pointed out shortly.
For now, to pick a value which makes the bounds more familiar, choose $\alpha=\hat{\alpha}:=1 / \sigma_{\text {max }}$, whereby additionally simplifying via $\sigma_{\text {min }}$ and $\sigma_{\text {max }}$ being $\Theta(\sqrt{m})$ gives
$$
\begin{aligned}
\max \left\{\widehat{\mathcal{R}}(\alpha f(w(t))), \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right)\right\} & =\mathcal{O}\left(\sigma_{\max }^{-2} n m \exp \left(-\frac{t \sigma_{\min }^{2}}{2 \sigma_{\max }^{2}}\right)\right) \\
& =\mathcal{O}\left(n \exp \left(-\frac{t \sigma_{\min }^{2}}{2 \sigma_{\max }^{2}}\right)\right), \\
\max \{\|w(t)-w(0)\|,\|u(t)-w(0)\|\} & =\mathcal{O}\left(\frac{\sqrt{\sigma_{\max }^{2} n m}}{\sigma_{\min }^{2}}\right)=\mathcal{O}(\sqrt{n}) .
\end{aligned}
$$
\end{itemize}
\begin{itemize}
\item[] Written this way, the empirical risk rate depends on the condition number $\sigma_{\text {max }} / \sigma_{\text {min }}$ of the NTK Gram matrix, which is reminiscent of the purely strongly convex and smooth analyses as in Theorem 7.5.
\begin{itemize}
\item[-] The case $\widehat{\mathcal{R}}_{0}=\Theta(n)$. Using $\beta=\Theta(n)$, the condition on $\alpha$ becomes
$$
\alpha=\Omega\left(\frac{\beta \sqrt{\sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\sigma_{\min }^{3}}\right)=\Omega\left(\frac{\sigma_{\max } n^{3 / 2}}{\sigma_{\min }^{3}}\right) .
$$
We have removed the cancelation from the previous case, and are now constrained in our choice of $\alpha$; we can still set $\alpha:=1 / \sigma_{\text {max }}$, which after using our estimate of $\sqrt{m}$ for $\sigma_{\text {min }}$ and $\sigma_{\text {max }}$ get a similar requirement $m=\Omega\left(n^{3}\right)$. More generally, we get $\alpha=\Omega\left(n^{3 / 2} / m\right)$, which means for large enough $m$ we can treat as close to $1 / m$. [ mjt : Frederic Koehler points out that the first case can still look like $\widehat{\mathcal{R}}_{0}=\Theta\left(\alpha^{2} m n+n\right)$ and even $\Theta(n)$ when $\alpha$ is small; I need to update this story.]
\end{itemize}
\end{itemize}

Possible values of $\alpha$. The two preceding cases considered lower bounds on $\alpha$. In the case $\widehat{\mathcal{R}}_{0}=\Theta\left(\alpha^{2} n m\right)$, it even seemed that we can make $\alpha$ whatever we want; in either case, the time required to make $\widehat{\mathcal{R}}(\alpha f(w(t)))$ small will decrease as $\alpha$ increases, so why not simply make $\alpha$ arbitrarily large?

An issue occurs once we perform time discretization. Below, we will see that the smoothness of the model looks like $\alpha^{2} \sigma_{\text {max }}^{2}$ near initialization; as such, a time discretization, using tools such as in Theorem 7.3, will require a step size roughly $1 /\left(\alpha^{2} \sigma_{\max }^{2}\right)$, and in particular while we may increase $\alpha$ to force the gradient flow to seemingly converge faster, a smoothness-based time discretization will need the same number of steps.

As such, $\alpha=1 / \sigma_{\text {max }}$ seems a reasonable way to simplify many terms in this shallow setup, which translates into a familiar $1 / \sqrt{m}$ NTK scaling.

\section*{::: Proof of Theorem 8.1.}

Proof plan.
\begin{itemize}
\item[-] First we choose a fortuitous radius $B:=\frac{\sigma_{\text {min }}}{2 \beta}$, and seek to study the properties of weight vectors $w$ which are $B$-close to initialization:
$$
\|w-w(0)\| \leq B ;
$$
This $B$ will be chosen to ensure $J_{t}$ and $J_{0}$ are close, amongst other things. Moreover, we choose a $T$ so that all $t \in[0, T]$ are in this good regime:
$$
T:=\inf \{t \geq 0:\|w(t)-w(0)\|>B\} .
$$
\item[-] Now consider any $t \in[0, T]$. [ mjt®: i should include explicit lemma pointers for each.]
\begin{itemize}
\item[-] First we show that if $J_{t} J_{t}^{\top}$ is positive definite, then we rapidly decrease risk, essentially following our old strong convexity proof.
\item[-] Next, since the gradient of the least squares risk is the residual, then decreasing risk implies decreasing gradient norms, and in particular we can not travel far.
\item[-] The above steps go through directly for $u(t)$ due to the positive definiteness of $J_{0} J_{0}^{\mathrm{T}}$; by the choice of $B$, we can also prove they hold for $J_{t} J_{t}^{\mathrm{T}}$.
\end{itemize}
\end{itemize}
\begin{itemize}
\item[-] As a consequence we also immediately get that we never escape this ball: the gradient norms decay sufficiently rapidly. Consequently, $T=\infty$, and we don't need conditions on $t$ in the theorem!
\end{itemize}

Remark 8.4 That is to say, in this setting, $\alpha$ large enough ( $m$ large enough in the shallow case) ensure we stay in the NTK regime forever! This is not the general case.

The evolution in prediction space is
$$
\begin{aligned}
\frac{\mathrm{d}}{\mathrm{~d} t} \alpha f(w(t)) & =\alpha J_{t} \dot{w}(t)=-\alpha^{2} J_{t} J_{t}^{\top} \nabla \widehat{\mathcal{R}}(\alpha f(w(t))), \\
& =-\alpha^{2} J_{t} J_{t}^{\top}(\alpha f(w(t))-y), \\
\frac{\mathrm{d}}{\mathrm{~d} t} \alpha f_{0}(u(t)) & =\frac{\mathrm{d}}{\mathrm{~d} t} \alpha\left(f\left(w(0)+J_{0}(u(t)-w(0))\right)=\alpha J_{0} \dot{u}(t)\right. \\
& =-\alpha^{2} J_{0} J_{0}^{\top} \nabla \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right) \\
& =-\alpha^{2} J_{0} J_{0}^{\top}\left(\alpha f_{0}(u(t))-y\right) .
\end{aligned}
$$
The first one is complicated because we don't know how $J_{t}$ evolves.
But the second one can be written
$$
\frac{\mathrm{d}}{\mathrm{~d} t}\left[\alpha f_{0}(u(t))\right]=-\alpha^{2}\left(J_{0} J_{0}^{\mathrm{T}}\right)\left[\alpha f_{0}(u(t))\right]+\alpha^{2}\left(J_{0} J_{0}^{\mathrm{T}}\right) y,
$$
which is a concave quadratic in the predictions $\alpha f_{0}(u(t))$.
Remark 8.5 The original NTK paper, (Jacot, Gabriel, and Hongler 2018), had as its story that GF follows a gradient in kernel space. Seeing the evolution of $\alpha f_{0}(u(t))$ makes this clear, as it is governed by $J_{0} J_{0}^{\top}$, the Gram or kernel matrix!

Let's fantasize a little and suppose $\left(J_{w} J_{w}\right)^{\top}$ is also positive semi-definite. Do we still have a nice convergence theory?

Lemma 8.1 Suppose $\dot{z}(t)=-Q(t) \nabla \widehat{\mathcal{R}}(z(t))$ and $\lambda:=\inf _{t \in[0, \tau]} \lambda_{\text {min }} Q(t)>0$. Then for any $t \in[0, \tau]$,
$$
\widehat{\mathcal{R}}(z(t)) \leq \widehat{\mathcal{R}}(z(0)) \exp (-2 t \lambda) .
$$

Remark 8.6 A useful consequence is
$$
\|z(t)-y\|=\sqrt{2 \widehat{\mathcal{R}}(z(t))} \leq \sqrt{2 \widehat{\mathcal{R}}(z(0)) \exp (-2 t \lambda)}=\|z(0)-y\| \exp (-t \lambda) .
$$

Proof. Mostly just repeating our old strong convexity steps,
$$
\begin{aligned}
\frac{\mathrm{d}}{\mathrm{~d} t} \frac{1}{2}\|z(t)-y\|^{2} & =\langle-Q(t)(z(t)-y), z(t)-y\rangle \\
& \leq-\lambda_{\min }(Q(t))\langle z(t)-y, z(t)-y\rangle \\
& \leq-2 \lambda\|z(t)-y\|^{2} / 2,
\end{aligned}
$$
and Grönwall's inequality completes the proof.
We can also prove this setting implies we stay close to initialization.

Lemma 8.2 Suppose $\dot{v}(t)=-S(t)^{\top} \nabla \widehat{\mathcal{R}}(g(v(t)))$, where $S_{t} S_{t}^{\top}=Q_{t}$, and $\lambda_{i}\left(Q_{t}\right) \in\left[\lambda, \lambda_{1}\right]$ for $[0, \tau]$. Then for $t \in[0, \tau]$,
$$
\|v(t)-v(0)\| \leq \frac{\sqrt{\lambda_{1}}}{\lambda}\|g(v(0))-y\| \leq \frac{\sqrt{2 \lambda_{1} \widehat{\mathcal{R}}(g(v(0)))}}{\lambda} .
$$

Proof.
$$
\begin{aligned}
\|v(t)-v(0)\| & =\left\|\int_{0}^{t} \dot{v}(s) \mathrm{d} s\right\| \leq \int_{0}^{t}\|\dot{v}(s)\| \mathrm{d} s \\
& =\int_{0}^{t}\left\|S_{t}^{\mathrm{T}} \nabla \mathcal{R}(g(v(s)))\right\| \mathrm{d} s \\
& \leq \sqrt{\lambda_{1}} \int_{0}^{t}\|g(v(s))-y\| \mathrm{d} s \\
& \stackrel{(*)}{\leq} \sqrt{\lambda_{1}}\|g(v(0))-y\| \int_{0}^{t} \exp (-s \lambda) \mathrm{d} s \\
& \leq \frac{\sqrt{\lambda_{1}}}{\lambda}\|g(v(0))-y\| \\
& \leq \frac{\sqrt{2 \lambda_{1} \widehat{\mathcal{R}}(g(v(0)))}}{\lambda},
\end{aligned}
$$
where $(*)$ used +Lemma 8.1.

\section*{Where does this leave us?}

We can apply the previous two lemmas to the tangent model $u(t)$, since for any $t \geq 0$,
$$
\dot{u}(t)=-\alpha J_{0}^{\top} \nabla \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right), \quad \frac{\mathrm{d}}{\mathrm{~d} t} \alpha f_{0}(u(t))=-\alpha^{2}\left(J_{0} J_{0}^{\top}\right) \nabla \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right) .
$$
Thus since $Q_{0}:=\alpha^{2} J_{0} J_{0}^{\top}$ satisfies $\lambda_{i}\left(Q_{0}\right) \in \alpha^{2}\left[\sigma_{\text {min }}^{2}, \sigma_{\text {max }}^{2}\right]$,
$$
\begin{aligned}
& \widehat{\mathcal{R}}\left(\alpha f_{0}(u(t))\right) \leq \widehat{\mathcal{R}}_{0} \exp \left(-2 t \alpha^{2} \sigma_{\min }^{2}\right), \\
& \|u(t)-u(0)\| \leq \frac{\sqrt{2 \sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\alpha \sigma_{\min }^{2}} .
\end{aligned}
$$
How about $w(t)$ ?
Let's relate $\left(J_{w} J_{w}^{\top}\right)$ to $\left(J_{0} J_{0}^{\top}\right)$.
Lemma 8.3 Suppose $\|w-w(0)\| \leq B=\frac{\sigma_{\text {min }}}{2 \beta}$. Then
$$
\begin{aligned}
\sigma_{\min }\left(J_{w}\right) & \geq \sigma_{\min }-\beta\|w-w(0)\|_{2} \geq \frac{\sigma_{\min }}{2}, \\
\sigma_{\max }\left(J_{w}\right) & \leq \frac{3 \sigma_{\max }}{2} .
\end{aligned}
$$

Proof. For the upper bound,
$$
\left\|J_{w}\right\| \leq\left\|J_{0}\right\|+\left\|J_{w}-J_{0}\right\| \leq\left\|J_{0}\right\|+\beta\|w-w(0)\| \leq \sigma_{\max }+\beta B=\sigma_{\max }+\frac{\sigma_{\min }}{2} .
$$

For the lower bound, given vector $v$ define $A_{v}:=J_{0}^{\top} v$ and $B_{v}:=\left(J_{w}-J_{0}\right)^{\top} v$, whereby
$$
\left\|A_{v}\right\| \geq \sigma_{\min }\|v\|, \quad\left\|B_{v}\right\| \leq\left\|J_{w}-J_{0}\right\| \cdot\|v\| \leq \beta B\|v\|,
$$
and thus
$$
\begin{aligned}
\sigma_{\min }\left(J_{w}\right)^{2} & =\min _{\|v\|=1} v^{\top} J_{w} J_{w}^{\top} v \\
& =\min _{\|v\|=1}\left(\left(J_{0}+J_{w}-J_{0}\right)^{\top} v\right)^{\top}\left(J_{0}+J_{w}-J_{0}\right)^{\top} v \\
& =\min _{\|v\|=1}\left\|A_{v}\right\|^{2}+2 A_{v}^{\top} B_{v}+\left\|B_{v}\right\|^{2} \\
& \geq \min _{\|v\|=1}\left\|A_{v}\right\|^{2}-2\left\|A_{v}\right\| \cdot\left\|B_{v}\right\|+\left\|B_{v}\right\|^{2} \\
& =\min _{\|v\|=1}\left(\left\|A_{v}\right\|-\left\|B_{v}\right\|\right)^{2} \geq \min _{\|v\|=1}\left(\sigma_{\min }-\beta B\right)^{2}\|v\|^{2}=\left(\frac{\sigma_{\min }}{2}\right)^{2} .
\end{aligned}
$$
Using this, for $t \in[0, T]$,
$$
\dot{w}(t)=-\alpha J_{w}^{\top} \nabla \widehat{\mathcal{R}}(\alpha f(w(t))), \quad \frac{\mathrm{d}}{\mathrm{~d} t} \alpha f(w(t))=-\alpha^{2}\left(J_{w} J_{w}^{\top}\right) \nabla \widehat{\mathcal{R}}(\alpha f(w(t))) .
$$
Thus since $Q_{t}:=\alpha^{2} J_{t} J_{t}^{\top}$ satisfies $\lambda_{i}\left(Q_{t}\right) \in \alpha^{2}\left[\sigma_{\text {min }}^{2} / 4,9 \sigma_{\text {max }}^{2} / 4\right]$,
$$
\begin{aligned}
\widehat{\mathcal{R}}(\alpha f(w(t))) & \leq \widehat{\mathcal{R}}_{0} \exp \left(-t \alpha^{2} \sigma_{\min }^{2} / 2\right), \\
\|w(t)-w(0)\| & \leq \frac{3 \sqrt{8 \sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\alpha \sigma_{\min }^{2}}=: B^{\prime} .
\end{aligned}
$$
It remains to show that $T=\infty$. Invoke, for the first time, the assumed lower bound on $\alpha$, namely
$$
\alpha \geq \frac{\beta \sqrt{1152 \sigma_{\max }^{2} \widehat{\mathcal{R}}_{0}}}{\sigma_{\min }^{3}},
$$
which by the above implies then $B^{\prime} \leq \frac{B}{2}$. Suppose contradictorily that $T<\infty$; since $t \mapsto w(t)$ is continuous, then $t \mapsto\|w(t)-w(0)\|$ is also continuous and starts from 0 , and therefore $\| w(T)-$ $w(0) \|=B>0$ exactly. But due to the lower bound on $\alpha$, we also have $\|w(T)-w(0)\| \leq \frac{B}{2}<B$, a contradiction.

This completes the proof. :::

\section*{Remark 8.7 (retrospective)}
\begin{itemize}
\item[-] On the downside, the proof is not only insensitive to benefits of $w(t)$ over $u(t)$, moreover the guarantees on $w(t)$ are a degradation of those on $u(t)$ ! That is to say, this proof does not demonstrate any benefit to the nonlinear model over the linear one.
\item[-] Note that $w(t)$ and $u(t)$ are close by triangle inequality:
$$
\begin{aligned}
\|w(t)-u(t)\| & \leq\|w(t)-w(0)\|+\|u(t)-w(0)\|, \\
\left\|\alpha f(w(t))-\alpha f_{0}(u(t))\right\| & \leq\|\alpha f(w(t))-y\|+\left\|\alpha f_{0}(u(t))-y\right\| .
\end{aligned}
$$
[ mjt : I should move this earlier. Somewhere I should also mention that ideally we'd have a $\left\|w^{\mathrm{T}}\right\|_{2, \infty}$ bound, but this proof is architecture agnostic so it wouldn't be natural.]
\end{itemize}

\subsection*{8.2 Smoothness-based proof}

Under construction.
(include pre-amble saying this looks like + theorem:magic_inequality?)\{.mjt\} Theorem 7.3

\section*{9 Nonsmoothness, Clarke differentials, and positive homogeneity}

Smoothness and differentiability do not in general hold for us (ReLU, max-pooling, hinge loss, etc.).
One relaxation of the gradient is the subdifferential set $\partial_{\mathrm{s}}$ (whose elements are called subgradients), namely the set of tangents which lie below the predictor:
$$
\partial_{\mathrm{s}} \widehat{\mathcal{R}}(w):=\left\{s \in \mathbb{R}^{p}: \forall w^{\prime} \cdot \widehat{\mathcal{R}}\left(w^{\prime}\right) \geq \widehat{\mathcal{R}}(w)+s^{\top}\left(w^{\prime}-w\right)\right\} .
$$
\begin{itemize}
\item[-] If $\widehat{\mathcal{R}}: \mathbb{R}^{d} \rightarrow \mathbb{R}$ is convex, then $\partial_{\mathrm{s}} \widehat{\mathcal{R}}$ is nonempty everywhere.
\item[-] If $\nabla \widehat{\mathcal{R}}$ exists and $\widehat{\mathcal{R}}$ is convex, then $\partial_{\mathrm{s}} \widehat{\mathcal{R}}(w)=\{\nabla \widehat{\mathcal{R}}(w)\}$. [ mjt®: does this need some continuity on $\widehat{\mathcal{R}}$ ? need to check and provide a reference.]
\item[-] Much of convex analysis and convex opt can use subgradients in place of gradients; cf. (Hiriart-Urruty and Lemaréchal 2001; Nesterov 2003). As an example from these notes, Lemma 7.2 can replace gradients with subgradients.
\end{itemize}

One fun application is a short proof of Jensen's inequality.
Lemma 9.1 (Jensen's inequality) Suppose random variable $X$ is supported on a set $S$, and $f$ is convex on $S$. Then $\mathbb{E} f(X) \geq f(\mathbb{E} X)$.

Proof. Choose any $s \in \partial_{\mathrm{s}} f(\mathbb{E} X)$, and note
$$
\mathbb{E} f(X) \geq \mathbb{E}\left[f(\mathbb{E}(X))+s^{\top}(X-\mathbb{E} X)\right]=f(\mathbb{E} X) .
$$
Typically, we lack convexity, and the subdifferential set is empty.
Our main formalism is the Clarke differential (Clarke et al. 1998):
$$
\partial \widehat{\mathcal{R}}(w):=\operatorname{conv}\left(\left\{s \in \mathbb{R}^{p}: \exists w_{i} \rightarrow w, \nabla \widehat{\mathcal{R}}\left(w_{i}\right) \rightarrow s\right\}\right) .
$$

Definition $9.1 f$ is locally Lipschitz when for every point $x$, there exists a neighborhood $S \supseteq\{x\}$ such that $f$ is Lipschitz when restricted to $S$.
Key properties:
\begin{itemize}
\item[-] If $\widehat{\mathcal{R}}$ is locally Lipschitz, $\partial \widehat{\mathcal{R}}$ exists everywhere.
\item[-] If $\widehat{\mathcal{R}}$ is convex, then $\partial \widehat{\mathcal{R}}=\partial_{\mathrm{s}} \widehat{\mathcal{R}}$ everywhere. [ $\operatorname{mjt}$ : need to check some continuity conditions and add a reference.]
\item[-] $\widehat{\mathcal{R}}$ is continuously differentiable at $w$ iff $\partial \widehat{\mathcal{R}}(w)=\{\nabla \widehat{\mathcal{R}}(w)\}$.
\end{itemize}
We can replace the gradient flow differential equation $\dot{w}(t)=-\nabla \mathcal{R}(w(t))$ with a differential inclusion:
$$
\dot{w}(t) \in-\partial \widehat{\mathcal{R}}(w(t)) \quad \text { for a.e. } t \geq 0 .
$$

If $R$ satisfies some technical structural conditions, then the following nice properties hold; these properties are mostly taken from (Lemma 5.2, Theorem 5.8, Davis et al. 2018) (where the structural condition is $C^{1}$ Whitney stratifiability), which was slightly generalized in (Ji and Telgarsky 2020) under o-minimal definability; another alternative, followed in (Lyu and Li 2019), is to simply assume that a chain rule holds.
\begin{itemize}
\item[-] (Chain rule.) For a.e. $t \geq 0$ and every $v \in \partial \widehat{\mathcal{R}}(w(t))$, then $\frac{\mathrm{d}}{\mathrm{d} t} \widehat{\mathcal{R}}(w(t))=-\langle v, \dot{w}(t)\rangle$. This is the key strong property; since it holds for every element $v$ of the Clarke differential simultaneously, it implies the next property.
\item[-] (Minimum norm path.) For almost every $t \geq 0$, then $\dot{w}(t)=-\arg \min \{\|v\|: v \in \partial \widehat{\mathcal{R}}(w(t))\}$. Consequently,
$$
\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(w(0))=\int_{0}^{t} \frac{\mathrm{~d}}{\mathrm{~d} s} \widehat{\mathcal{R}}(w(s)) \mathrm{d} s=-\int_{0}^{t} \min \left\{\|v\|^{2}: v \in \partial \widehat{\mathcal{R}}(w(s))\right\} \mathrm{d} s ;
$$
since the right hand size is nonpositive for all $t$, the flow never increases the objective.
\end{itemize}

This allows us to reprove our stationary point guarantee from an earlier lecture: since
$$
\widehat{\mathcal{R}}(w(t))-\widehat{\mathcal{R}}(w(0))=-\int_{0}^{t} \min \left\{\|v\|^{2}: v \in \partial \widehat{\mathcal{R}}(w(s))\right\} \mathrm{d} s \leq-t \min _{\substack{s \in[0, t] \\ v \in \partial \widehat{\mathcal{R}}(w(s))}}\|v\|^{2},
$$
then just as before
$$
\min _{\substack{s \in[0, t] \\ v \in \partial \widehat{\mathcal{R}}(w(s))}}\|v\|^{2} \leq \frac{\widehat{\mathcal{R}}(w(0))-\widehat{\mathcal{R}}(w(t))}{t},
$$
thus for some time $s \in[0, t]$, we have an iterate $w(s)$ which is an approximate stationary point.
Remark 9.1 Let's go back to $\dot{w}(t):=\arg \min \{\|v\|: v \in-\partial \widehat{\mathcal{R}}(w(t))\}$, which we said will hold almost everywhere.

This is not satisfied by pytorch/tensorflow/jax/...
(Kakade and Lee 2018) gives some bad examples, e.g.,
$$
x \mapsto \sigma(\sigma(x))-\sigma(-x)
$$
with $\sigma$ the ReLU, evaluated at 0 . (Kakade and Lee 2018) also give a randomized algorithm for finding good subdifferentials.

Does it matter? In the NTK regime, few activations change. In practice, many change, but it's unclear what their effect is.

\subsection*{9.1 Positive homogeneity}

Another tool we will use heavily outside convexity is positive homogeneity.
Definition $9.2 g$ is positive homogeneous of degree $L$ when $g(\alpha x)=\alpha^{L} g(x)$ for $\alpha \geq 0$. (We will only consider continuous $g$, so $\alpha>0$ suffices.)

Example 9.1
\begin{itemize}
\item[-] Single ReLU: $\sigma(\alpha r)=\alpha \sigma(r)$.
\end{itemize}
\begin{itemize}
\item[-] Monomials of degree $L$ are positive homogeneous of degree $L$ :
$$
\prod_{i=1}^{d}\left(\alpha x_{i}\right)^{p_{i}}=\alpha^{\sum_{i} p_{i}} \prod_{i} x_{i}^{p_{i}}=\alpha^{L} \prod_{i} x_{i}^{p_{i}} .
$$
\end{itemize}

Remark 9.2 The math community also has a notion of homogeneity without positivity; the monomial example above works with $\alpha<0$. Homogeneity in math is often tied to polynomials and generalizations thereof.

Example 9.2
\begin{itemize}
\item[-] A polynomial $p(x)$ is $L$-homogeneous when all monomials have the same degree; by the earlier calculation,
$$
p(\alpha x)=\sum_{j=1}^{r} m_{j}(\alpha x)=\alpha^{L} \sum_{j=1}^{r} m_{j}(x) .
$$
The algebraic literature often discusses "homogeneous polynomials."
\item[-] Norms are 1 -homogeneous, meaning $\|\alpha x\|=\alpha\|x\|$ for $\alpha>0$. But they moreover satisfy a stronger property $\|\alpha x\|=|\alpha| \cdot\|x\|$ when $\alpha<0$. Also, $\ell_{p}$ norms are obtained by taking the root of a homogeneous polynomial, which in general changes the degree of a homogeneous function.
\item[-] Layers of a ReLU network are 1-homogeneous in the parameters for that layer:
$$
\begin{aligned}
& f\left(x ;\left(W_{1}, \ldots, \alpha W_{i}, \ldots, W_{L}\right)\right) \\
& =W_{L} \sigma\left(W_{L-1} \sigma\left(\ldots \alpha W_{i} \sigma\left(\ldots W_{1} x \ldots\right) \ldots\right)\right) \\
& =\alpha W_{L} \sigma\left(W_{L-1} \sigma\left(\ldots W_{i} \sigma\left(\ldots W_{1} x \ldots\right) \ldots\right)\right) \\
& =\alpha f(x ; w) .
\end{aligned}
$$
The entire network is $L$-homogeneous in the full set of parameters:
$$
\begin{aligned}
f(x ; \alpha w) & =f\left(x ;\left(\alpha W_{1}, \ldots, \alpha W_{L}\right)\right) \\
& =\alpha W_{L} \sigma\left(\alpha W_{L-1} \sigma\left(\ldots \sigma\left(\alpha W_{1} x\right) \ldots\right)\right) \\
& =\alpha^{L} W_{L} \sigma\left(W_{L-1} \sigma\left(\ldots \sigma\left(W_{1} x\right) \ldots\right)\right) \\
& =\alpha^{L} f(x ; w) .
\end{aligned}
$$
What is the homogeneity as a function of the input?
\item[-] Homework will cover some nonsmooth architectures that are not positive homogeneous!
\end{itemize}

\subsection*{9.2 Positive homogeneity and the Clarke differential}

Let's work out an element of the Clarke differential for a ReLU network
$$
x \mapsto W_{L} \sigma_{L-1}\left(\cdots W_{2} \sigma_{1}\left(W_{1} x\right)\right) .
$$
As a function of $x$, this mapping is 1-homogeneous and piecewise affine. As a function of $w=$ $\left(W_{L}, \cdot, W_{1}\right)$, it is $L$-homogeneous and piecewise polynomial. The boundary regions form a set of (Lebesgue) measure zero (wrt to either weights or parameters).

Fixing $x$ and considering $w$, interior to each piece, the mapping is differentiable. Due to the definition of Clarke differential, it therefore suffices to compute the gradients in all adjacent pieces, and then take their convex hull.

Remark 9.3 Note that we are not forming the differential by choosing an arbitrary differential element for each ReLU: we are doing a more complicated region-based calculation. However, the former is what pytorch does.

So let's return to considering some $w$ where are differentiable. Let $A_{i}$ be a diagonal matrix with activations of the output after layer $i$ on the diagonal:
$$
A_{i}=\operatorname{diag}\left(\sigma^{\prime}\left(W_{i} \sigma\left(\ldots \sigma\left(W_{1} x\right) \ldots\right)\right)\right),
$$
(note we've baked in $x$,) and so $\sigma(r)=r \sigma^{\prime}(r)$ implies layer $i$ outputs
$$
\left.x \mapsto A_{i} W_{i} \sigma\left(\ldots \sigma\left(W_{1} x\right) \ldots\right)\right)=A_{i} W_{i} A_{i-1} W_{i-1} \cdots A_{1} W_{1} x,
$$
and the network outputs
$$
f(x ; w)=W_{L} A_{L-1} W_{L-1} A_{L-2} \cdots A_{1} W_{1} x .
$$
and the gradient with respect to layer $i$ is
$$
\frac{\mathrm{d}}{\mathrm{~d} W_{i}} f(x ; w)=\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i}\right)^{\top}\left(A_{i-1} W_{i-1} \cdots W_{1} x\right)^{\top} .
$$
Additionally
$$
\begin{aligned}
\left\langle W_{i}, \frac{\mathrm{~d}}{\mathrm{~d} W_{i}} f(x ; w)\right\rangle & =\left\langle W_{i},\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i}\right)^{\top}\left(A_{i-1} W_{i-1} \cdots W_{1} x\right)^{\top}\right\rangle \\
& =\operatorname{tr}\left(W_{i}^{\top}\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i}\right)^{\top}\left(A_{i-1} W_{i-1} \cdots W_{1} x\right)^{\top}\right) \\
& =\operatorname{tr}\left(\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i}\right)^{\top}\left(W_{i} A_{i-1} W_{i-1} \cdots W_{1} x\right)^{\top}\right) \\
& =\operatorname{tr}\left(\left(W_{i} A_{i-1} W_{i-1} \cdots W_{1} x\right)^{\top}\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i}\right)^{\top}\right) \\
& =\operatorname{tr}\left(W_{L} A_{L-1} \cdots W_{i+1} A_{i} W_{i} A_{i-1} W_{i-1} \cdots W_{1} x\right) \\
& =f(x ; w),
\end{aligned}
$$
and
$$
\left\langle W_{i}, \frac{\mathrm{~d}}{\mathrm{~d} W_{i}} f(x ; w)\right\rangle=f(x ; w)=\left\langle W_{i+1}, \frac{\mathrm{~d}}{\mathrm{~d} W_{i+1}} f(x ; w)\right\rangle .
$$
This calculation can in fact be made much more general (indeed with a simpler proof!).
Lemma 9.2 Suppose $f: \mathbb{R}^{d} \rightarrow \mathbb{R}$ is locally Lipschitz and $L$-positively homogeneous. For any $w \in \mathbb{R}^{d}$ and $s \in \partial f(w)$,
$$
\langle s, w\rangle=L f(w) .
$$

Remark 9.4 This statement appears in various places (Lyu and Li 2019); the version here is somewhat more general, and appears in (Ji and Telgarsky 2020).

Proof. If $w=0$, then $\langle s, w\rangle=0=L f(w)$ for every $s \in \partial f(w)$, so consider the case $w \neq 0$. Let $D$ denote those $w$ where $f$ is differentiable, and consider the case that $w \in D \backslash\{0\}$. By the definition of gradient,
$$
\lim _{\delta \downarrow 0} \frac{f(w+\delta w)-f(w)-\langle\nabla f(w), \delta w\rangle}{\delta\|w\|}=0,
$$
and by using homogeneity in the form $f(w+\delta w)=(1+\delta)^{L} f(w)$ (for any $\delta>0$ ), then
$$
0=\lim _{\delta \downarrow 0} \frac{\left((1+\delta)^{L}-1\right) f(w)-\langle\nabla f(w), \delta w\rangle}{\delta}=-\langle\nabla f(w), w\rangle+\lim _{\delta \downarrow 0} f(w)(L+\mathcal{O}(\delta)),
$$
which implies $\langle w, \nabla f(w)\rangle=L f(w)$.
Now consider $w \in \mathbb{R}^{d} \backslash D \backslash\{0\}$. For any sequence $\left(w_{i}\right)_{i \geq 1}$ in $D$ with $\lim _{i} w_{i}=w$ for which there exists a limit $s:=\lim _{i} \nabla f\left(w_{i}\right)$, then
$$
\langle w, s\rangle=\lim _{i \rightarrow \infty}\left\langle w_{i}, \nabla f\left(w_{i}\right)\right\rangle=\lim _{i \rightarrow \infty} \operatorname{Lf}\left(w_{i}\right)=\operatorname{Lf}(w) .
$$
Lastly, for any element $s \in \partial f(w)$ written in the form $s=\sum_{i} \alpha_{i} s_{i}$ where $\alpha_{i} \geq 0$ satisfy $\sum_{i} \alpha_{i}=1$ and each $s_{i}$ is a limit of a sequence of gradients as above, then
$$
\langle w, s\rangle=\left\langle w, \sum_{i} \alpha_{i} s_{i}\right\rangle=\sum_{i} \alpha_{i}\left\langle w, s_{i}\right\rangle=\sum_{i} \alpha_{i} L f(w)=L f(w) .
$$

\subsection*{9.3 Norm preservation}

If predictions are positive homogeneous with respect to each layer, then gradient flow preserves norms of layers.

Lemma 9.3 (Simon S. Du, Hu, and Lee (2018)) Suppose for $\alpha>0, f\left(x ;\left(W_{L}, \ldots, \alpha W_{i}, \ldots, W_{1}\right)\right)=$ $\alpha f(x ; w)$ (predictions are 1-homogeneous in each layer). Then for every pair of layers $(i, j)$, the gradient flow maintains
$$
\frac{1}{2}\left\|W_{i}(t)\right\|^{2}-\frac{1}{2}\left\|W_{i}(0)\right\|^{2}=\frac{1}{2}\left\|W_{j}(t)\right\|^{2}-\frac{1}{2}\left\|W_{j}(0)\right\|^{2} .
$$

Remark 9.5 We'll assume a risk of the form $\mathbb{E}_{k} \ell\left(y_{k} f\left(x_{k} ; w\right)\right)$, but it holds more generally. We are also tacitly assuming we can invoke the chain rule, as discussed above.

Proof. Defining $\ell_{k}^{\prime}(s):=y_{k} \ell^{\prime}\left(y_{k} f\left(x_{k} ; w(s)\right)\right)$, and fixing a layer $i$,
$$
\begin{aligned}
\frac{1}{2}\left\|W_{i}(t)\right\|^{2}-\frac{1}{2}\left\|W_{i}(0)\right\|^{2} & =\int_{0}^{t} \frac{\mathrm{~d}}{\mathrm{~d} t} \frac{1}{2}\left\|W_{i}(s)\right\|^{2} \mathrm{~d} s \\
& =\int_{0}^{t}\left\langle W_{i}(s), \dot{W}_{i}(s)\right\rangle \mathrm{d} s \\
& =\int_{0}^{t}\left\langle W_{i}(s),-\underset{k}{\mathbb{E}} \ell_{k}^{\prime}(s) \frac{\mathrm{d} f\left(x_{k} ; w\right)}{\mathrm{d} W_{i}(s)}\right\rangle \mathrm{d} s \\
& =-\int_{0}^{t} \underset{k}{\mathbb{E}} \ell_{k}^{\prime}(s)\left\langle W_{i}(s), \frac{\mathrm{d} f\left(x_{k} ; w\right)}{\mathrm{d} W_{i}(s)}\right\rangle \mathrm{d} s \\
& =-\int_{0}^{t} \underset{k}{\mathbb{E}} \ell_{k}^{\prime}(s) f\left(x_{k} ; w\right) \mathrm{d} s .
\end{aligned}
$$
This final expression does not depend on $i$, which gives the desired equality.
Remark 9.6 One interesting application is to classification losses like $\exp (-z)$ and $\ln (1+$ $\exp (-z))$, where $\widehat{\mathcal{R}}(w) \rightarrow 0$ implies $\min _{k} y_{k} f\left(x_{k} ; w\right) \rightarrow \infty$.

This by itself implies $\left\|W_{j}\right\| \rightarrow \infty$ for some $j$; combined with norm preservation, $\min _{j}\left\|W_{j}\right\| \rightarrow$ $\infty!$
[ mjt : need to update this in light of the new material i've included?]

\subsection*{9.4 Smoothness inequality adapted to ReLU}

Let's consider: single hidden ReLU layer, only bottom trainable:
$$
f(x ; w):=\frac{1}{\sqrt{m}} \sum_{j} a_{j} \sigma\left(\left\langle x, w_{j}\right\rangle\right), \quad a_{j} \in\{ \pm 1\} .
$$
Let $W_{s} \in \mathbb{R}^{m \times d}$ denote parameters at time $s$, suppose $\|x\| \leq 1$.
$$
\begin{aligned}
\frac{\mathrm{d} f(x ; W)}{\mathrm{d} W} & =\left[\begin{array}{c}
a_{1} x \sigma^{\prime}\left(w_{1}^{\top} x\right) / \sqrt{m} \\
\vdots \\
a_{m} x \sigma^{\prime}\left(w_{m}^{\top} x\right) / \sqrt{m}
\end{array}\right], \\
\left\|\frac{\mathrm{d} f(x ; W)}{\mathrm{d} W}\right\|_{\mathrm{F}}^{2} & =\sum_{j}\left\|a_{j} x \sigma^{\prime}\left(w_{j}^{\top} x\right) / \sqrt{m}\right\|_{2}^{2} \leq \frac{1}{m} \sum_{j}\|x\|_{2}^{2} \leq 1 .
\end{aligned}
$$
We'll use the logistic loss, whereby
$$
\begin{aligned}
\ell(z) & =\ln (1+\exp (-z)), \\
\ell^{\prime}(z) & =\frac{-\exp (-z)}{1+\exp (-z)} \in(-1,0), \\
\widehat{\mathcal{R}}(W) & :=\frac{1}{n} \sum_{k} \ell\left(y_{k} f\left(x_{k} ; W\right)\right) .
\end{aligned}
$$
A key fact (can be verified with derivatives) is
$$
\left|\ell^{\prime}(z)\right|=-\ell^{\prime}(z) \leq \ell(z),
$$
whereby
$$
\begin{aligned}
\frac{d \widehat{\mathcal{R}}}{d W} & =\frac{1}{n} \sum_{k} \ell^{\prime}\left(y_{k} f\left(x_{k} ; W\right)\right) y_{k} \nabla_{W} f\left(x_{k} W\right), \\
\left\|\frac{d \widehat{\mathcal{R}}}{d W}\right\|_{F} & \leq \frac{1}{n} \sum_{k}\left|\ell^{\prime}\left(y_{k} f\left(x_{k} ; W\right)\right)\right| \cdot\left\|y_{k} \nabla_{W} f\left(x_{k} W\right)\right\|_{F} \\
& \leq \frac{1}{n} \sum_{k}\left|\ell^{\prime}\left(y_{k} f\left(x_{k} ; W\right)\right)\right| \leq \min \{1, \widehat{\mathcal{R}}(W)\} .
\end{aligned}
$$
Now we can state a non-smooth, non-convex analog to +Theorem 7.3
Lemma 9.4 ((Lemma 2.6, Ji and Telgarsky 2019a)) If $\eta \leq 1$, for any $Z$,
$$
\left\|W_{t}-Z\right\|_{\mathrm{F}}^{2}+\eta \sum_{i<t} \widehat{\mathcal{R}}^{(i)}\left(W_{i}\right) \leq\left\|W_{0}-Z\right\|_{\mathrm{F}}^{2}+2 \eta \sum_{i<t} \widehat{\mathcal{R}}^{(i)}(Z),
$$
where $\widehat{\mathcal{R}}^{(i)}(W)=\frac{1}{n} \sum_{k} \ell\left(y_{k}\left\langle W, \nabla f\left(x_{k} ; W_{i}\right)\right\rangle\right)$.

Remark 9.7
\begin{itemize}
\item[-] $\widehat{\mathcal{R}}^{(i)}\left(W_{i}\right)=\widehat{\mathcal{R}}\left(W_{i}\right)$.
\item[-] $\widehat{\mathcal{R}}^{(i)}(Z) \approx \widehat{\mathcal{R}}(Z)$ if $W_{i}$ and $Z$ have similar activations.
\item[-] (Ji and Telgarsky 2019a) uses this in a proof scheme like (Chizat and Bach 2019): consider those iterations where the activations are similar, and then prove it actually happens a lot. (Ji and Telgarsky 2019a), with additional work, can use this to prove low test error.
\end{itemize}

Proof. Using the squared distance potential as usual,
$$
\left\|W_{i+1}-Z\right\|_{\mathrm{F}}^{2}=\left\|W_{i}-Z\right\|_{\mathrm{F}}^{2}-2 \eta\left\langle\nabla \widehat{\mathcal{R}}\left(W_{i}\right), W_{i}-Z\right\rangle+\eta^{2}\left\|\nabla \widehat{\mathcal{R}}\left(W_{i}\right)\right\|_{\mathrm{F}}^{2},
$$
where $\left\|\nabla \widehat{\mathcal{R}}\left(W_{i}\right)\right\|_{\mathrm{F}}^{2} \leq\left\|\nabla \widehat{\mathcal{R}}\left(W_{i}\right)\right\|_{\mathrm{F}} \leq \widehat{\mathcal{R}}\left(W_{i}\right)=\widehat{\mathcal{R}}^{(i)}\left(W_{i}\right)$, and
$$
\begin{aligned}
& n\left\langle\nabla \widehat{\mathcal{R}}\left(W_{i}\right), Z-W_{i}\right\rangle \\
& =\sum_{k} y_{k} \ell^{\prime}\left(y_{k} f\left(x_{k} ; W_{i}\right)\right)\left\langle\nabla_{W} f\left(x_{k} ; W_{i}\right), Z-W_{i}\right\rangle \\
& =\sum_{k} \ell^{\prime}\left(y_{k} f\left(x_{k} ; W_{i}\right)\right)\left(y_{k}\left\langle\nabla_{W} f\left(x_{k} ; W_{i}\right), Z\right\rangle-y_{k} f\left(x_{k} ; W_{i}\right)\right) \\
& \leq \sum_{k}\left(\ell\left(y_{k}\left\langle\nabla_{W} f\left(x_{k} ; W_{i}\right), Z\right\rangle\right)-\ell\left(y_{k} f\left(x_{k} ; W_{i}\right)\right)\right) \\
& =n\left(\widehat{\mathcal{R}}^{(i)}(Z)-\widehat{\mathcal{R}}^{(i)}\left(W_{i}\right)\right) .
\end{aligned}
$$
Together,
$$
\left\|W_{i+1}-Z\right\|_{\mathrm{F}}^{2} \leq\left\|W_{i}-Z\right\|_{\mathrm{F}}^{2}+2 \eta\left(\widehat{\mathcal{R}}^{(i)}(Z)-\widehat{\mathcal{R}}^{(i)}\left(W_{i}\right)\right)+\eta \widehat{\mathcal{R}}_{i}\left(W_{i}\right) ;
$$
applying $\sum_{i<t}$ to both sides gives the bound.

\section*{10 Margin maximization and implicit bias}

During 2015-2016, various works pointed out that deep networks generalize well, even though parameter norms are large, and there is no explicit generalization (Neyshabur, Tomioka, and Srebro 2014; Zhang et al. 2017). This prompted authors to study implicit bias of gradient descent, the first such result being an analysis of linear predictors with linearly separable data, showing that gradient descent on the cross-entropy loss is implicitly biased towards a maximum margin direction (Soudry, Hoffer, and Srebro 2017).

This in turn inspired many other works, handling other types of data, networks, and losses (Ji and Telgarsky 2019b, 2018, 2020; Gunasekar et al. 2018a; Lyu and Li 2019; Chizat and Bach 2020; Ji et al. 2020).

Margin maximization of first-order methods applied to exponentially-tailed losses was first proved for coordinate descent (Telgarsky 2013). The basic proof scheme there was pretty straightforward, and based on the similarity of the empirical risk (after the monotone transformation $\ln (\cdot)$ ) to $\ln \sum \exp$, itself similar to max $(\cdot)$ and thus to margin maximization; we will use this connection as a basis for all proofs in this section (see also (Ji and Telgarsky 2019b; Gunasekar et al. 2018b)).

Throughout this section, fix training data $\left(\left(x_{i}, y_{i}\right)\right)_{i=1}^{n}$, define a (an unnormalized) margin mapping
$$
m_{i}(w):=y_{i} f\left(x_{i} ; w\right) ;
$$
by this choice, we can also conveniently write an unnormalized risk $\mathcal{L}$ :
$$
\mathcal{L}(w):=\sum_{i} \ell\left(m_{i}(w)\right)=\sum_{i} \ell\left(y_{i} f\left(x_{i} ; w\right)\right) .
$$
Throughout this section, we will always assume $f$ is locally-Lipschitz and $L$-homogeneous in $w$, which also means each $m_{i}$ is locally-Lipschitz and $L$-homogeneous.

We will also use the exponential loss $\ell(z)=\exp (-z)$. The results go through for similar losses.
Remark 10.1 (generalization) As hinted before, margin maximization is one way gradient descent prefers a solution which has a hope to generalize well, and not merely achieve low empirical risk. This low generalization error of large-margin predictors will appear explicitly later on in section 13.4.
Remark 10.2 (implicit bias) As mentioned above, the proofs here will show implicit margin maximization, which is enough to invoke the generalization theory in section 13.4. However, in certain cases it is valuable to moreover prove converges rates to the maximum margin direction. In the linear case, is is possible to convert a margin maximization rate to an implicit bias rate, however the rate degrades by a factor $\sqrt{\cdot}$ (Ji and Telgarsky 2019b); analyzing the implicit bias without degradation in the rate is more involved, and not treated here (Soudry, Hoffer, and Srebro 2017).
Remark 10.3 (squared loss) While the focus here is on losses with exponential tails and on bias towards the maximum margin direction, there are also many works (not further discussed here) which consider the squared loss (Gunasekar et al. 2017; Arora, Cohen, et al. 2018b, 2019).

\subsection*{10.1 Separability and margin maximization}

We just said "maximum margin" and "separable data." What do these mean?
Consider a linear predictor, meaning $x \mapsto\langle w, x\rangle$ for some $w \in \mathbb{R}^{d}$. This $w$ "separates the data" if $y_{i}$ and $\operatorname{sgn}\left(\left\langle w, x_{i}\right\rangle\right)$ agree, which we can relax to the condition of strict separability, namely
$$
\min _{i} y_{i}\left\langle w, x_{i}\right\rangle>0 .
$$
It seems reasonable, or a nice inductive bias, if we are as far from 0 as possible:
$$
\max _{w \in ?} \min _{i} y_{i}\left\langle w, x_{i}\right\rangle>0
$$
The "?" indicates that we must somehow normalize or constrain, since otherwise, for separable data, this max becomes a sup and has value $+\infty$.

Definition 10.1 Data is linearly separable when there exists $w \in \mathbb{R}^{d}$ so that $\min _{i} y_{i}\left\langle w, x_{i}\right\rangle>0$. In this situation, the ( $\ell_{2}$ ) maximum margin predictor (which is unique!) is given by
$$
\bar{u}:=\underset{\|w\|=1}{\arg \max } \min _{i} y_{i}\left\langle w, x_{i}\right\rangle,
$$
and the margin is $\gamma:=\min _{i} y_{i}\left\langle\bar{u}, x_{i}\right\rangle$.

Remark 10.4 This concept has a long history. Margins first appeared in the classical perceptron analysis (Novikoff 1962), and maximum margin predictors were a guiding motivation for the SVM [ mjt : need to add many more refs].

Consider now the general case of $L$-homogeneous predictors, where $y_{i}\left\langle w, x_{i}\right\rangle$ is replaced by $m_{i}(w)$.
Proposition 10.1 Suppose $f(x ; w)$ is $L$-homogeneous in $w, \ell$ is the exponential loss, and there exists $\hat{w}$ with $\widehat{\mathcal{R}}(\hat{w})<\ell(0) / n$. Then $\inf _{w} \widehat{\mathcal{R}}(w)=0$, and the infimum is not attained.

Proof. Note
$$
\max _{i} \ell\left(-m_{i}(\hat{w})\right) \leq \sum_{i} \ell\left(-m_{i}(\hat{w})\right)=n \hat{\mathcal{R}}(\hat{w})<\ell(0),
$$
thus applying $\ell^{-1}$ to both sides gives $\left.\min _{i} m_{i}(\hat{w})\right)>0$. Therefore
$$
0 \leq \inf _{w} \widehat{\mathcal{R}}(w) \leq \limsup _{c \rightarrow \infty} \widehat{\mathcal{R}}(c \hat{w})=\sum_{i} \limsup _{c \rightarrow \infty} \ell\left(-m_{i}(c \hat{w})\right)=\sum_{i} \limsup _{c \rightarrow \infty} \ell\left(-c^{L} m_{i}(\hat{w})\right)=0 .
$$
This seems to be problematic; how can we "find" an "optimum," when solutions are off at infinity? Moreover, we do not even have unique directions, nor a way to tell different ones apart!

We can use margins, now appropriately generalized to the $L$-homogeneous case, to build towards a better-behaved objective function. First note that since
$$
\min _{i} m_{i}(w)=\|w\|^{L} \min _{i} m_{i}\left(\frac{w}{\|w\|}\right),
$$
we can compare different directions by normalizing the margin by $\|w\|^{L}$. Moreover, again using the exponential loss,
$$
\begin{align*}
\frac{\ell^{-1}(\mathcal{L}(w))}{\|w\|^{L}}+\frac{\ln (n)}{\|w\|^{L}} & =\frac{\ell^{-1}\left(\sum_{i} \ell\left(m_{i}(w)\right) / n\right)}{\|w\|^{L}} \geq \frac{\min _{i} m_{i}(w)}{\|w\|^{L}} \\
& =\frac{\ell^{-1}\left(\max _{i} \ell\left(m_{i}(w)\right)\right)}{\|w\|^{L}}  \tag{5}\\
& \geq \frac{\ell^{-1}(\mathcal{L}(w))}{\|w\|^{L}} .
\end{align*}
$$
This motivates the following definition.
Definition 10.2 Say the data is $\vec{m}$-separable when there exists $w$ so that $\min _{i} m_{i}(w)>0$. Define the margin, maximum margin, and smooth margin respectively as
$$
\begin{equation*}
\gamma(w):=\min _{i} m_{i}(w /\|w\|)=\frac{\min _{i} m_{i}(w)}{\|w\|^{L}}, \quad \bar{\gamma}:=\max _{\|w\|=1} \gamma(w), \quad \tilde{\gamma}(w):=\frac{\ell^{-1}(\mathcal{L}(w))}{\|w\|^{L}} . \tag{6}
\end{equation*}
$$
[ mjt ®: decide something about $w=0 \ldots$.]
Remark 10.5 The terminology "smoothed margin" is natural for $L$-homogeneous predictors, but even so it seems to have only appeared recently in (Lyu and Li 2019). In the 1-homogeneous case, the smoothed margin appeared much earlier, indeed throughout the boosting literature (Schapire and Freund 2012).
Remark 10.6 (multiclass margins) There is also a natural notion of multiclass margin:
$$
\min _{i} \frac{f\left(x_{i} ; w\right)_{y_{i}}-\max _{j \neq y_{i}} f\left(x_{i} ; w\right)_{j}}{\|w\|^{L}} .
$$

The natural loss to consider in this setting is the cross-entropy loss.
The basic properties can be summarized as follows.
Proposition 10.2 Suppose data is $\vec{m}$-separable. Then:
\begin{itemize}
\item[-] $\bar{\gamma}:=\max _{\|w\| \leq 1} \gamma(w)>0$ is well-defined (the maximum is attained).
\item[-] For any $w \neq 0$, For any $\hat{w}$ with $\bar{\gamma}=\gamma(\hat{w})$,
$$
\lim _{c \rightarrow \infty} \tilde{\gamma}(c w)=\gamma(w) .
$$
In particular, for $\hat{w}$ satisfying $\bar{\gamma}=\gamma(\hat{w})$, then $\lim _{c \rightarrow \infty} \tilde{\gamma}(c \hat{w})=\bar{\gamma}$.
\end{itemize}

Proof. The first part follows by continuity of $m_{i}(w)$ and compactness of $\left\{w \in \mathbb{R}^{p}:\|w\|=1\right\}$, and the second from eq. 6 and eq. 5.

Remark 10.7 For the linear case, margins have a nice geometric interpretation. This is not currently true for the general homogeneous case: there is no known reasonable geometric characterization of large margin predictors even for simple settings.

\subsection*{10.2 Gradient flow maximizes margins of linear predictors}

Let's first see how far we can get in the linear case, using one of our earlier convex optimization tools, namely Theorem 7.4.

Lemma 10.1 Consider the linear case, with linearly separable data and the exponential loss, and $\max _{i}\left\|x_{i} y_{i}\right\| \leq 1$. Then
$$
\begin{aligned}
\mathcal{L}\left(w_{t}\right) & \leq \frac{1+\ln \left(2 n t \gamma^{2}\right)}{2 t \gamma^{2}}, \\
\left\|w_{t}\right\| & \geq \ln \left(2 t n \gamma^{2}\right)-\ln \left(1+\ln \left(2 t n \gamma^{2}\right)\right) .
\end{aligned}
$$

Remark 10.8 The intuition we will follow for the proof is: for every unit of norm, the (unnormalized) margin increases by at least $\gamma$. Thus the margin bias affects the entire gradient descent process.

Later, when we study the $L$-homogeneous case, we are only able to show for every unit norm (to the power L), the (unnormalized) margin increases by at least the current margin, which implies nondecreasing, but not margin maximization.

Proof. By Theorem 7.4 with $z=\ln (c) \bar{u} / \gamma$ for some $c>0$,
$$
\begin{aligned}
\mathcal{L}(w(t)) & \leq \mathcal{L}(z)+\frac{1}{2 t}\left(\|z\|^{2}-\|w(t)-z\|^{2}\right) \leq \sum_{i} \ell\left(m_{i}(z)\right)+\frac{\|z\|^{2}}{2 t} \\
& \leq \sum_{i} \exp (-\ln (c))+\frac{\ln (c)^{2}}{2 t \gamma^{2}}=\frac{n}{c}+\frac{\ln (c)^{2}}{2 t \gamma^{2}}
\end{aligned}
$$
and the first inequality follows from the choice $c:=2 t n \gamma^{2}$. For the lower bound on $\left\|w_{t}\right\|$, using
the preceding inequality,
$$
\ell\left(\left\|w_{t}\right\|\right) \leq \min _{i} \ell\left(m_{i}\left(w_{t}\right)\right) \leq \frac{1}{n} \mathcal{L}\left(w_{t}\right) \leq \frac{1+\ln \left(2 t n \gamma^{2}\right)^{2}}{2 t n \gamma^{2}},
$$
and the second inequality follows by applying $\ell^{-1}$ to both sides.
This nicely shows that we decrease the risk to 0, but not that we maximize margins. For this, we need a more specialized analysis.

Theorem 10.1 Consider the linear case, with linearly separable data and the exponential loss, and $\max _{i}\left\|x_{i} y_{i}\right\| \leq 1$. Then
$$
\gamma\left(w_{t}\right) \geq \tilde{\gamma}\left(w_{t}\right) \geq \bar{\gamma}-\frac{\ln n}{\ln t+\ln \left(2 n \gamma^{2}\right)-2 \ln \ln \left(2 t n e \gamma^{2}\right)}
$$
[ mjt o: need to check some constants. also that denominator is hideous, maybe require slightly larger $t$ to remove it?]

Proof. For convenience, define $u(t):=\ell^{-1}(\mathcal{L}(w(t)))$ and $v(t):=\|w(t)\|$, whereby
$$
\gamma(w(t))=\frac{u(t)}{v(t)}=\frac{u(0)}{v(t)}+\frac{\int_{0}^{t} \dot{u}(s) \mathrm{d} s}{v(t)} .
$$
Let's start by lower bounding the second term. Since $\ell^{\prime}=-\ell$,
$$
\begin{aligned}
\dot{u}(t) & =\left\langle\frac{-\nabla \mathcal{L}(w(t))}{\mathcal{L}(w(t))}, \dot{w}(t)\right\rangle=\frac{\|\dot{w}(t)\|^{2}}{\mathcal{L}(w(t))}, \\
\|\dot{w}(s)\| & \geq\langle\dot{w}(s), \bar{u}\rangle=\left\langle-\sum_{i} x_{i} y_{i} \ell^{\prime}\left(m_{i}(w(s))\right), \bar{u}\right\rangle \\
& =\sum_{i} \ell\left(m_{i}(w(s))\right)\left\langle x_{i} y_{i}, \bar{u}\right\rangle \geq \gamma \sum_{i} \ell\left(m_{i}(w(s))\right)=\gamma \mathcal{L}(w(s)), \\
v(t) & =\|w(t)-w(0)\|=\left\|\int_{0}^{t} \dot{w}(s) \mathrm{d} s\right\| \leq \int_{0}^{t}\|\dot{w}(s)\| \mathrm{d} s,
\end{aligned}
$$
thus
$$
\frac{\int_{0}^{t} \dot{u}(s) \mathrm{d} s}{v(t)} \geq \frac{\int_{0}^{t} \frac{\|\dot{w}(s)\|^{2}}{\mathcal{L}(w(s))} \mathrm{d} s}{v(t)}=\frac{\int_{0}^{t}\|\dot{w}(s)\| \frac{\|\dot{w}(s)\|}{\mathcal{L}(w(s))} \mathrm{d} s}{v(t)} \geq \frac{\gamma \int_{0}^{t}\|\dot{w}(s)\| \mathrm{d} s}{v(t)}=\gamma .
$$
For the first term $u(0) / v(t)$, note $\mathcal{L}(w(0))=n$ and thus $u(0)=-\ln n$, whereas by the lower bound on $\|w(t)\|$ from Lemma 10.1,
$$
\frac{u(0)}{v(t)}=\frac{-\ln (n)}{\|w(t)\|} \geq \frac{-\ln (n)}{\ln (t)+\ln \left(2 n \gamma^{2}\right)-2 \ln \ln \left(2 t n e \gamma^{2}\right)} .
$$
Combining these inequalities gives the bound.
We are maximizing margins, but at a glacial rate of $1 / \ln (t)$ !
To get some inspiration, notice that we keep running into $\ell^{-1}(\mathcal{L}(w))$ in all the analysis. Why don't we just run gradient flow on this modified objective? In fact, the two gradient flows are the same!

Remark 10.9 (time rescaling) Let $w(t)$ be given by gradient flow on $\mathcal{L}(w(t))$, and define a time rescaling $h(t)$ via integration, namely so that $\dot{h}(t)=1 / \mathcal{L}(w(h(t)))$. Then, by the substitution rule for integration,
$$
\begin{aligned}
w(t)-w(0) & =\int_{0}^{t} \dot{w}(s) \mathrm{d} s=-\int_{0}^{t} \nabla \mathcal{L}(w(s)) \mathrm{d} s=\int_{h^{-1}([0, t])} \nabla \mathcal{L}(w(h(s))|\dot{h}(s)| \mathrm{d} s \\
& =\int_{h^{-1}([0, t])} \frac{\nabla \mathcal{L}(w(h(s))}{\mathcal{L}(w(h(s)))} \mathrm{d} s=\int_{h^{-1}([0, t])} \nabla \ln \mathcal{L}(w(h(s)) \mathrm{d} s
\end{aligned}
$$
As such, the gradient flow on $\mathcal{L}$ and on $\ell^{-1} \circ \mathcal{L}$ are the same, modulo a time rescaling. This perspective was first explicitly stated by Chizat and Bach (2020), though analyses using this rescaled time (and alternate flow characterization) existed before Lyu and Li (2019).
Theorem 10.2 (time-rescaled flow) Consider linear predictors with linearly separable data, and the logistic loss. Suppose $\dot{\theta}(t):=\nabla_{\theta} \ell^{-1} \mathcal{L}(\theta(t))$. Then
$$
\gamma\left(\theta(t) \geq \tilde{\gamma}(\theta(t)) \geq \gamma-\frac{\ln n}{t \gamma^{2}-\ln n} .\right.
$$

Proof. We start as before: set $u(t):=\ell^{-1} \mathcal{L}(\theta(t))$ and $v(t):=\|\theta(t)\|$; then
$$
\tilde{\gamma}(t)=\frac{u(t)}{v(t)}=\frac{u(0)}{v(t)}+\frac{\int_{0}^{t} \dot{u}(s) \mathrm{d} s}{v(t)}=\frac{-\ln n}{v(t)}+\frac{\int_{0}^{t} \dot{u}(s) \mathrm{d} s}{v(t)} .
$$
Bounding these terms is now much simpler than for the regular gradient flow. Note
$$
\begin{aligned}
\|\dot{\theta}(s)\| & \geq\langle\nabla \ln \mathcal{L}(\theta(s)), \bar{u}\rangle=\sum_{i} \frac{\ell^{\prime}\left(m_{i}(\theta(s))\right)}{\mathcal{L}(\theta(s))}\left\langle x_{i} y_{i}, \bar{u}\right\rangle \geq \gamma \sum_{i} \frac{\ell^{\prime}\left(m_{i}(\theta(s))\right)}{\mathcal{L}(\theta(s))}=\gamma, \\
\dot{u}(s) & =\langle\nabla \ln \mathcal{L}(\theta(s)), \dot{\theta}(s)\rangle=\|\dot{\theta}(s)\|^{2},
\end{aligned}
$$
thus
$$
\begin{aligned}
& \ell^{-1} \mathcal{L}(\theta(t))=\ell^{-1} \mathcal{L}(\theta(0))+\int_{0}^{t} \frac{\mathrm{~d}}{\mathrm{~d} s} \ell^{-1} \mathcal{L}(\theta(s)) \mathrm{d} s \geq-\ln (n)+t \gamma^{2} \\
& \frac{\int_{0}^{t} \dot{u}(s) \mathrm{d} s}{v(t)}=\frac{\int_{0}^{t}\|\dot{\theta}(s)\|^{2} \mathrm{~d} s}{v(t)} \geq \frac{\gamma \int_{0}^{t}\|\dot{\theta}(s)\| \mathrm{d} s}{v(t)} \geq \frac{\gamma\left\|\int_{0}^{t} \dot{\theta}(s) \mathrm{d} s\right\|}{v(t)}=\gamma .
\end{aligned}
$$
On the other hand,
$$
\|\theta(t)\| \gamma \geq\|\theta(t)\| \gamma(\theta(t)) \geq \ell^{-1} \mathcal{L}(\theta(t)) \geq t \gamma^{2}-\ln (n) .
$$
Together,
$$
\gamma(t)=\frac{u(t)}{v(t)} \geq \gamma-\frac{\ln (n)}{t \gamma^{2}-\ln n} .
$$

Remark 10.10 The preceding two proofs are simplified from (Ji and Telgarsky 2019b), but follow a general scheme from the (coordinate descent!) analysis in (Telgarsky 2013); this scheme was also followed in (Gunasekar et al. 2018b). The proof in (Soudry, Hoffer, and Srebro 2017) is different, and is based on an SVM analogy, since $\tilde{\gamma} \rightarrow \gamma$.
Note also that the proofs here do not show $w(t)$ converges to (the unique) maximum margin linear separator, which is easy to do with worse rates, and harder to do with good rates. However, large margins is sufficient for generalization in the linear case, as in section 13.4.

\subsection*{10.3 Smoothed margins are nondecreasing for homogeneous functions}

In the nonlinear case, we do not have a general result, and instead only prove that smoothed margins are nondecreasing.

Theorem 10.3 (originally from (Lyu and Li 2019), simplification due to (Ji 2020))
Consider the Clarke flow $\dot{w}_{t} \in-\partial \ln \sum_{i} \exp \left(-m_{i}\left(w_{t}\right)\right)$ with $w_{0}=0$, and once again suppose the chain rule holds for almost all $t \geq 0$. If there exists $t_{0}$ with $\tilde{\gamma}\left(w\left(t_{0}\right)\right)>0$, then $t \mapsto \tilde{\gamma}(w(t))$ is nondecreasingalong $\left[t_{0}, \infty\right)$.

The proof will use the following interesting approximate homogeneity property of $\ln \sum \exp$.
Lemma 10.2 (taken from (Ji and Telgarsky 2020)) For every $w$ and every $v \in$ $-\partial \ln \sum \exp \left(-m_{i}(w)\right)$, assuming the chain rule holds,
$$
-L \ln \sum_{i} \exp \left(-m_{i}(w)\right) \leq\langle v, w\rangle .
$$
If $-\ln \sum_{i} \exp$ were itself homogeneous, this would be an equality; instead, using only the $L$ -homegeneity of $m_{i}$, we get a lower bound.

Proof. Let $v \in-\partial \ln \sum \exp \left(m_{i}(w)\right)$ be given, whereby (thanks to assuming a chain rule) there exists $v_{i} \in \partial m_{i}(w)$ for each $i$ such that
$$
v=\sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right) v_{i}}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)} .
$$
Since $\exp \left(-m_{k}(w)\right) \geq 0$ for every $k$ and since - ln is monotone decreasing, Then
$$
\begin{aligned}
\langle v, w\rangle & =\left\langle\sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right) v_{i}}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)}, w\right\rangle \\
& =\sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right)}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)}\left\langle v_{i}, w\right\rangle \\
& =L \sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right)}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)} m_{i}(w) \\
& =L \sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right)}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)}\left(-\ln \exp \left(-m_{i}(w)\right)\right) \\
& \geq L \sum_{i=1}^{n} \frac{\exp \left(-m_{i}(w)\right)}{\sum_{j=1}^{m} \exp \left(-m_{j}(w)\right)}\left(-\ln \sum_{k} \exp \left(-m_{k}(w)\right)\right) \\
& =-L \ln \sum_{k} \exp \left(-m_{k}(w)\right)
\end{aligned}
$$
as desired.
Lemma 10.2 (taken from (Ji and Telgarsky 2020)) leads to a fairly easy proof of Theorem 10.3 (originally from (Lyu and Li 2019), simplification due to (Ji 2020)).

Proof of Theorem 10.3 (originally from (Lyu and Li 2019), simplification due to (Ji 2020)). It will be shown that $(\mathrm{d} / \mathrm{d} t) \tilde{\gamma}(t) \geq 0$ whenever $\tilde{\gamma}(t)>0$, which completes the proof via
the following contradiction. Let $t>t_{0}$ denote the earliest time where $\tilde{\gamma}(t)<\tilde{\gamma}\left(t_{0}\right)$. But that means $\tilde{\gamma}\left(t^{\prime}\right)>0$ for $t^{\prime} \in\left[t_{0}, t\right)$, whereby
$$
\tilde{\gamma}(t)=\tilde{\gamma}\left(t_{0}\right)+\int_{t_{0}}^{t} \frac{\mathrm{~d}}{\mathrm{~d} s} \tilde{\gamma}(s) \mathrm{d} s \geq \tilde{\gamma}\left(t_{0}\right)+0,
$$
a contradiction, thus completing the proof.
To this end, fix any $t$ with $\tilde{\gamma}(t)>0$, and the goal is to show $(\mathrm{d} / \mathrm{d} t) \tilde{\gamma}(t) \geq 0$. Define
$$
u(t):=-\ln \sum_{i} \exp \left(-m_{i}(w(t))\right), \quad v(t):=\|w(t)\|^{L},
$$
whereby $\tilde{\gamma}(t):=\tilde{\gamma}(w(t)):=u(t) / v(t)$, and
$$
\frac{\mathrm{d}}{\mathrm{~d} t} \tilde{\gamma}(t)=\frac{\dot{u}(t) v(t)-u(t) \dot{v}(t)}{v(t)^{2}},
$$
where $v(t)>0$ since $\tilde{\gamma}(t)>0$ is impossible otherwise, which means the ratio is well-defined. Making use of Lemma 10.2 (taken from (Ji and Telgarsky 2020)),
$$
\begin{aligned}
\dot{u}(t) & =\|\dot{w}(t)\|^{2} \\
& \geq\|\dot{w}(t)\|\left\langle\frac{w(t)}{\|w(t)\|}, \dot{w}(t)\right\rangle \\
& \geq \frac{L u(t)\|\dot{w}(t)\|}{\|w(t)\|}, \\
\dot{v}(t) & =\frac{\mathrm{d}}{\mathrm{~d} t}\|w(t)\|^{L / 2} \\
& =L\|w(t)\|^{L-1}\left\langle\frac{w(t)}{\|w(t)\|}, \dot{w}(t)\right\rangle \\
& \leq L\|w(t)\|^{L-1}\|\dot{w}(t)\|,
\end{aligned}
$$
whereby
$$
\dot{u}(t) v(t)-\dot{v}(t) u(t) \geq \frac{L u(t)\|\dot{w}(t)\|}{\|w(t)\|} v(t)-u(t) L\|w(t)\|^{L-1}\|\dot{w}(t)\|=0,
$$
which completes the proof.
Remark 10.11 The linear case achieves a better bound by having not only a unique global hard margin solution $u$, but having the structural property $\left\langle u, y_{i} x_{i}\right\rangle \geq \gamma$, which for instance implies $\|\dot{w}(t)\| \geq \gamma$.
Instead, the preceding proof uses the much weaker inequality $\|\dot{w}(t)\| \geq \frac{L u(t)}{\|w(t)\|}$.
Remark 10.12 As mentioned, +Theorem 10.3 (originally from (Lyu and Li 2019), simplification due to (Ji 2020)) was originally presented in (Lyu and Li 2019), though this simplification is due to (Ji 2020), and its elements can be found throughout (Ji and Telgarsky 2020). The version in (Lyu and Li 2019) is significantly different, and makes heavy (and interesting) use of a polar decomposition of homogeneous functions and gradient flow on them.
For the case of an infinite-width 2-homogeneous network, assuming a number of convergence properties of the flow (which look technical, but are not "merely technical," and indeed difficult to prove), margins are globally maximized (Chizat and Bach 2020).

\section*{11 Generalization: preface}

The purpose of this generalization part is to bound the gap between testing and training error for standard (multilayer ReLU) deep networks via the classical uniform convergence tools, and also to present and develop these classical tools (based on Rademacher complexity).

These bounds are very loose, and there is extensive criticism now both of them and of the general approach, as will be discussed shortly (Neyshabur, Tomioka, and Srebro 2014; Zhang et al. 2017; Nagarajan and Kolter 2019; Dziugaite and Roy 2017); this work is ongoing and moving quickly and there are even already many responses to these criticisms (Negrea, Dziugaite, and Roy 2019; L. Zhou, Sutherland, and Srebro 2020; P. L. Bartlett and Long 2020).

\subsection*{11.1 Omitted topics}
\begin{itemize}
\item[-] Domain adaptation / covariate shift.
\item[-] Generalization properties of more architectures. One key omission is of convolution layers; for one generalization analysis, see (Long and Sedghi 2019).
\item[-] Other approaches and perspectives on generalization (possibly changing the basic definitions of "generalization"), for instance:
\begin{itemize}
\item[-] PAC-Bayes approaches (Dziugaite and Roy 2017). In the present notes, we only focus on uniform convergence bounds, which give high probability bounds between training and test error which hold simultaneously for every element of some class.
By contrast, PAC-Bayes consider a distribution over predictors, and bound the expected gap between testing and training error for these predictors in terms of how close this distribution is to some prior distribution over the predictors.
\item[-] The looseness of the uniform-convergence bounds presented in these notes leads many authors to instead use them as explanatory tools, e.g., by studying their correlation with observed generalization. A correlation was claimed and presented in (P. Bartlett, Foster, and Telgarsky 2017), however it was on a single dataset and architecture. More extensive investigations have appeared recently (Jiang et al. 2020; Dziugaite et al. 2020), and highlight that while some bounds are correlated with generalization (or rather predictive of generalization) in some settings, there are other situations (e.g., large width) where no bound is correlated with observed generalization gaps.
\item[-] Compression-based approaches (Arora, Ge, et al. 2018), which bound the generalization of the network after applying some compression procedure, with no guarantees on the original network; that said, it is a promising approach, and there has been some effort to recover guarantees on the original network (Suzuki, Abe, and Nishimura 2019).
Another relevant work, from an explicitly PAC-Bayes perspective, is (W. Zhou et al. 2018). For further connections between PAC-Bayes methodology and compression, see (Blum and Langford 2003), and for more on the concept of compression schemes, see for instance (Moran and Yehudayoff 2015).
\item[-] Double descent (Belkin et al. 2018; Belkin, Hsu, and Xu 2019; Hastie et al. 2019), and related "interpolating predictors."
\end{itemize}
\end{itemize}
\begin{itemize}
\item[-] Various omitted bounds in our uniform deviation framework:
\begin{itemize}
\item[-] (Wei and Ma 2019) give a bound which requires smooth activations; if we convert it to ReLU, it introduces a large factor which does not seem to improve over those presented here. That said, it is an interesting bound and approach. (There are a number of other bounds we don't discuss since similarly they degrade for ReLU.)
\item[-] (Golowich, Rakhlin, and Shamir 2018) have an additional bound over the one of theirs we present here: interestingly, it weakens the depends on $\sqrt{n}$ to $n^{1 / 4}$ or $n^{1 / 5}$ but in exchange vastly improves the dependence on norms in the numerator, and is a very interesting bound.
\end{itemize}
\end{itemize}

\section*{12 Concentration of measure}
\begin{itemize}
\item[-] Concentration of measure studies how certain distribution families and operations on distributions lead to "clumping up" of probability mass. Examples we've seen:
\begin{itemize}
\item[-] Gaussians concentrate around the one-standard-deviation shell; we used this in NTK to say few activations change (so it's concentrated away from 0, sometimes this is called "anti-concentration").
\item[-] Azuma-Hoeffding gave us control on the errors in SGD; note that we averaged together many errors before studying concentration!
\end{itemize}
\item[-] We'll see in this section that concentration of measure allows us to handle the generalization gap of single predictors fixed in advance, but is insufficient to handle the output of training algorithms.
\item[-] We will be absurdly brief. Some other resources:
\begin{itemize}
\item[-] Martin Wainwright's lecture notes (Wainwright 2015), now turned into a book (Wainwright 2019).
\item[-] My learning theory class, as well as Maxim Raginsky's.
\end{itemize}
\end{itemize}

\section*{12.1 sub-Gaussian random variables and Chernoff's bounding technique}

Our main concentration tool will be the Chernoff bounding method, which works nicely with sub-Gaussian random variables.

Definition 12.1 Random variable $Z$ is sub-Gaussian with mean $\mu$ and variance proxy $\sigma^{2}$ when $\mathbb{E} e^{\lambda(Z-\mu)} \leq e^{\lambda^{2} \sigma^{2} / 2}$.

Example 12.1
\begin{itemize}
\item[-] Gaussian $\mathcal{N}\left(\mu, \sigma^{2}\right)$ is $\left(\mu, \sigma^{2}\right)$-sub-Gaussian.
\item[-] $\sum_{i} Z_{i}$ is $\left(\sum_{i} \mu,\|\vec{\sigma}\|^{2}\right)$ when $Z_{i}$ is $\left(\mu_{i}, \sigma^{2}\right)$-sub-Gaussian.
\item[-] If $Z \in[a, b]$ a.s., then $Z$ is $\left(\mathbb{E} Z,(b-a)^{2} / 4\right)$-sub-Gaussian (this is called the Hoeffding lemma [ mjt : I should pick a proof.]).
\end{itemize}

Remark 12.1 There is also "sub-exponential"; we will not use it but it is fundamental.
Sometimes $\mu$ is dropped from definition; in this case, one can study $X-\mathbb{E} X$, and we'll just say " $\sigma^{2}$-sub-Gaussian."
$\mathbb{E} \exp (\lambda Z)$ is the moment generating function of $Z$; it has many nice properties, though we'll only use it in a technical way.
sub-Gaussian random variables will be useful to us due to their vanishing tail probabilities. This indeed is an equivalent way to define sub-Gaussian (see (Wainwright 2015)), but we'll just prove implication. The first step is Markov's inequality.

Theorem 12.1 (Markov's inequality) For any nonnegative r.v. $X$ and $\epsilon>0$,
$$
\operatorname{Pr}[X \geq \epsilon] \leq \frac{\mathbb{E} X}{\epsilon} .
$$

Proof. Apply $\mathbb{E}$ to both sides of $\epsilon \mathbf{1}[X \geq \epsilon] \leq X$.
Corollary 12.1 For any nonnegative, nondecreasing $f \geq 0$ and $f(\epsilon)>0$,
$$
\operatorname{Pr}[X \geq \epsilon] \leq \frac{\mathbb{E} f(X)}{f(\epsilon)} .
$$

Proof. Note $\operatorname{Pr}[X \geq \epsilon] \leq \operatorname{Pr}[f(X) \geq f(\epsilon)]$ and apply Markov.
The Chernoff bounding technique is as follows. We can apply the proceeding corollary to the mapping $t \mapsto \exp (t X)$ for all $t>0$ : supposing $\mathbb{E} X=0$,
$$
\operatorname{Pr}[X \geq \epsilon]=\inf _{t \geq 0} \operatorname{Pr}[\exp (t X) \geq \exp (t \epsilon)] \leq \inf _{t \geq 0} \frac{\mathbb{E} \exp (t X)}{\exp (t \epsilon)} .
$$
Simplifying the RHS via sub-Guassianity,
$$
\begin{aligned}
\inf _{t>0} \frac{\mathbb{E} \exp (t X)}{\exp (t \epsilon)} & \leq \inf _{t>0} \frac{\exp \left(t^{2} \sigma^{2} / 2\right)}{\exp (t \epsilon)}=\inf _{t>0} \exp \left(t^{2} \sigma^{2} / 2-t \epsilon\right) \\
& =\exp \left(\inf _{t>0} t^{2} \sigma^{2} / 2-t \epsilon\right) .
\end{aligned}
$$
The minimum of this convex quadratic is $t:=\frac{\epsilon}{\sigma^{2}}>0$, thus
$$
\begin{equation*}
\operatorname{Pr}[X \geq \epsilon]=\inf _{t>0} \frac{\mathbb{E} \exp (t X)}{\exp (t \epsilon)} \leq \exp \left(\inf _{t>0} t^{2} \sigma^{2} / 2-t \epsilon\right)=\exp \left(-\frac{\epsilon^{2}}{2 \sigma^{2}}\right) . \tag{7}
\end{equation*}
$$
What if we apply this to an average of sub-Gaussian r.v.'s? (The point is: this starts to look like an empirical risk!)

Theorem 12.2 (Chernoff bound for subgaussian r.v.'s) Suppose $\left(X_{1}, \ldots, X_{n}\right)$ independent and respectively $\sigma_{i}^{2}$-subgaussian. Then
$$
\operatorname{Pr}\left[\frac{1}{n} \sum_{i} X_{i} \geq \epsilon\right] \leq \exp \left(-\frac{n^{2} \epsilon^{2}}{2 \sum_{i} \sigma_{i}^{2}}\right) .
$$

In other words ("inversion form"), with probability $\geq 1-\delta$,
$$
\frac{1}{n} \sum_{i} \mathbb{E} X_{i} \leq \frac{1}{n} \sum_{i} X_{i}+\sqrt{\frac{2 \sum_{i} \sigma_{i}^{2}}{n^{2}} \ln \left(\frac{1}{\delta}\right)} .
$$

Proof. $S_{n}:=\sum_{i} X_{i} / n$ is $\sigma^{2}$-subgaussian with $\sigma^{2}=\sum_{i} \sigma_{i}^{2} / n^{2}$; plug this into the sub-Gaussian tail bound in eq. 7.

Remark 12.2 (Gaussian sanity check.) Let's go back to the case $n=1$. It's possible to get a tighter tail for the Gaussian directly (see (Wainwright 2015)), but it only changes log factors in the "inversion form" of the bound. Note also the bound is neat for the Gaussian since it says the tail mass and density are of the same order (algebraically this makes sense, as with geometric series).
("Inversion" form.) This form is how things are commonly presented in machine learning; think of $\delta$ as "confidence"; $\ln (1 / \delta)$ term means adding more digits to the confidence (e.g., bound holds with probability 99.999\%) means a linear increase in the term $\ln (1 / \delta)$.

There are more sophisticated bounds (e.g., Bernstein, Freedman, McDiarmid) proved in similar ways, often considering a Martingale rather than IID r.v.s.
[ mjt : I should say something about necessary and sufficient, like convex lipschitz bounded vs lipschitz gaussian.]
[ mjt : maybe give heavy tail poiinter? dunno.]

\subsection*{12.2 Hoeffding's inequality and the need for uniform deviations}

Let's use what we've seen to bound misclassifications!
Theorem 12.3 (Hoeffding inequality) Given independent $\left(X_{1}, \ldots, X_{n}\right)$ with $X_{i} \in\left[a_{i}, b_{i}\right]$ a.s.,
$$
\operatorname{Pr}\left[\frac{1}{n} \sum_{i}\left(X_{i}-\mathbb{E} X_{i}\right) \geq \epsilon\right] \leq \exp \left(-\frac{2 n^{2} \epsilon^{2}}{\sum_{i}\left(b_{i}-a_{i}\right)^{2}}\right) .
$$

Proof. Plug Hoeffding Lemma into sub-Gaussian Chernoff bound.
Example 12.2 Fix classifier $f$, sample $\left(\left(X_{i}, Y_{i}\right)\right)_{i=1}^{n}$, and define $Z_{i}:=\mathbf{1}\left[f\left(X_{i}\right) \neq Y_{i}\right]$. With probability at least $1-\delta$,
$$
\operatorname{Pr}[f(X) \neq Y]-\frac{1}{n} \sum_{i=1}^{n} \mathbf{1}\left[f\left(x_{i}\right)=y_{i}\right]=\mathbb{E} Z_{1}-\frac{1}{n} \sum_{i=1}^{n} Z_{i} \leq \sqrt{\frac{1}{2 n} \ln \left(\frac{1}{\delta}\right)} .
$$
As in, test error is upper bounded by training error plus a term which goes ↓ 0 as $n \rightarrow \infty!$
Example 12.3 Classifier $f_{n}$ memorizes training data:
$$
f_{n}(x):= \begin{cases}y_{i} & x=x_{i} \in\left(x_{1}, \ldots, x_{n}\right), \\ 17 & \text { otherwise } .\end{cases}
$$
Consider two situations with $\operatorname{Pr}[Y=+1 \mid X=x]=1$.
\begin{itemize}
\begin{itemize}
\item[-] Suppose marginal on $X$ has finite support. Eventually (large $n$ ), this support is memorized and $\widehat{\mathcal{R}}_{\mathrm{Z}}\left(f_{n}\right)=0=\mathcal{R}_{\mathrm{z}}\left(f_{n}\right)$.
\item[-] Suppose marginal on $X$ is continuous. With probability $1, \widehat{\mathcal{R}}_{\mathrm{z}}\left(f_{n}\right)=0$ but $\mathcal{R}_{\mathrm{z}}\left(f_{n}\right)=1$ !
\end{itemize}
\end{itemize}

What broke Hoeffding's inequality (and its proof) between these two examples?
\begin{itemize}
\item[-] $f_{n}$ is a random variable depending on $S=\left(\left(x_{i}, y_{i}\right)\right)_{i=1}^{n}$. Even if $\left(\left(x_{i}, y_{i}\right)\right)_{i=1}^{n}$ are independent, the new random variables $Z_{i}:=\mathbf{1}\left[f_{n}\left(x_{i}\right) \neq y_{i}\right]$ are not !
\end{itemize}

This $f_{n}$ overfit: $\widehat{\mathcal{R}}\left(f_{n}\right)$ is small, but $\mathcal{R}\left(f_{n}\right)$ is large.
Possible fixes.
\begin{itemize}
\item[-] Two samples: train on $S_{1}$, evaluate on $S_{2}$. But now we're using less data, and run into the same issue if we evaluate multiple predictors on $S_{2}$.
\item[-] Restrict access to data within training algorithm: SGD does this, and has a specialized (martingale-based) deviation analysis.
\item[-] Uniform deviations: define a new r.v. controlling errors of all possible predictors $\mathcal{F}$ the algorithm might output:
$$
\left[\sup _{f \in \mathcal{F}} \mathcal{R}(f)-\widehat{\mathcal{R}}(f)\right] .
$$
This last one is the approach we'll follow here. It can be adapted to data and algorithms by adapting $\mathcal{F}$ (we'll discuss this more shortly).
\end{itemize}

Remark 12.3 There are measure-theoretic issues with the uniform deviation approach, which we'll omit here. Specifically, the most natural way to reason about
$$
\left[\sup _{f \in \mathcal{F}} \mathcal{R}(f)-\widehat{\mathcal{R}}(f)\right]
$$
is via uncountably intersections of events, which are not guaranteed to be within the $\sigma$-algebra. The easiest fix is to worth with countable subfamilies, which will work for the standard ReLU networks we consider.

\section*{13 Rademacher complexity}

As before we will apply a brute-force approach to controlling generalization over a function family $\mathcal{F}$ : we will simultaneously control generalization for all elements of the class by working with the random variable
$$
\left[\sup _{f \in \mathcal{F}} \mathcal{R}(f)-\widehat{\mathcal{R}}(f)\right] .
$$
This is called "uniform deviations" because we prove a deviation bound that holds uniformly over all elements of $\mathcal{F}$.

Remark 13.1 The idea is that even though our algorithms output predictors which depend on data, we circumvent the independence issue by invoking a uniform bound on all elements of $\mathcal{F}$ before we see the algorithm's output, and thus generalization is bounded for the algorithm output (and for everything else in the class). This is a brute-force approach because it potentially controls much more than is necessary.

On the other hand, we can adapt the approach to the output of the algorithm in various ways, as we will discuss after presenting the main Rademacher bound.

Example 13.1 (finite classes) As an example of what is possible, suppose we have $\mathcal{F}=$ $\left(f_{1}, \ldots, f_{k}\right)$, meaning a finite function class $\mathcal{F}$ with $|\mathcal{F}|=k$. If we apply Hoeffding's inequality to each element of $\mathcal{F}$ and then union bound, we get, with probability at least $1-\delta$, for every $f \in \mathcal{F}$,
$$
\operatorname{Pr}[f(X) \neq Y]-\widehat{\operatorname{Pr}}[f(X) \neq Y] \leq \sqrt{\frac{\ln (k / \delta)}{2 n}} \leq \sqrt{\frac{\ln |\mathcal{F}|}{2 n}}+\sqrt{\frac{\ln (1 / \delta)}{2 n}} .
$$
Rademacher complexity will give us a way to replace $\ln |\mathcal{F}|$ in the preceding finite class example with something non-trivial in the case $|\mathcal{F}|=\infty$.
Definition 13.1 (Rademacher complexity) Given a set of vectors $V \subseteq \mathbb{R}^{n}$, define the (unnormalized) Rademacher complexity as
$$
\operatorname{URad}(V):=\mathbb{E} \sup _{u \in V}\langle\epsilon, u\rangle, \quad \operatorname{Rad}(V):=\frac{1}{n} \operatorname{URad}(V),
$$
where $\mathbb{E}$ is uniform over the corners of the hyerpcube over $\epsilon \in\{ \pm 1\}^{n}$ (each coordinate $\epsilon_{i}$ is a Rademacher random variable, meaning $\operatorname{Pr}\left[\epsilon_{i}=+1\right]=\frac{1}{2}=\operatorname{Pr}\left[\epsilon_{i}=-1\right]$, and all coordinates are iid).

This definition can be applied to arbitrary elements of $\mathbb{R}^{n}$, and is useful outside machine learning. We will typically apply it to the behavior of a function class on $S=\left(z_{i}\right)_{i=1}^{n}$ :
$$
\mathcal{F}_{\mid S}:=\left\{\left(f\left(x_{1}\right), \ldots, f\left(x_{n}\right)\right): f \in \mathcal{F}\right\} \subseteq \mathbb{R}^{n} .
$$
With this definition,
$$
\operatorname{URad}\left(\mathcal{F}_{\mid S}\right)=\underset{\epsilon}{\mathbb{E}} \sup _{u \in \mathcal{F}_{\mid S}}\langle\epsilon, u\rangle=\underset{\epsilon}{\mathbb{E}} \sup _{f \in \mathcal{F}} \sum_{i} \epsilon_{i} f\left(z_{i}\right) .
$$

Remark 13.2 (Loss classes.) This looks like fitting random signs, but is not exactly that; often we apply it to the loss class: overloading notation,
$$
\operatorname{URad}\left((\ell \circ \mathcal{F})_{\mid S}\right)=\operatorname{URad}\left(\left\{\left(\ell\left(y_{1} f\left(x_{1}\right)\right), \ldots, \ell\left(y_{n} f\left(x_{n}\right)\right)\right): f \in \mathcal{F}\right\}\right) .
$$
(Sanity checks.) We'd like $\operatorname{URad}(V)$ to measure how "big" or "complicated" $V$ is. Here are a few basic checks:
\begin{itemize}
\item[1.] $\operatorname{URad}(\{u\})=\mathbb{E}\langle\epsilon, u\rangle=0$; this seems desirable, as a $|V|=1$ is simple.
\item[2.] More generally, $\operatorname{URad}(V+\{u\})=\operatorname{URad}(V)$.
\item[3.] If $V \subseteq V^{\prime}$, then $\operatorname{URad}(V) \leq \operatorname{URad}\left(V^{\prime}\right)$.
\item[4.] $\operatorname{URad}\left(\{ \pm 1\}^{n}\right)=\mathbb{E}_{\epsilon} \epsilon^{2}=n$; this also seems desirable, as $V$ is as big/complicated as possible (amongst bounded vectors).
\item[5.] $\operatorname{URad}(\{(-1, \ldots,-1),(+1, \ldots,+1)\})=\mathbb{E}_{\epsilon}\left|\sum_{i} \epsilon_{i}\right|=\Theta(\sqrt{n})$. This also seems reasonable: $|V|=2$ and it is not completely trivial.
\end{itemize}
(URad vs Rad.) I don't know other texts or even papers which use URad, I only see Rad. I prefer URad for these reasons:
\begin{itemize}
\item[1.] The $1 / n$ is a nuisance while proving Rademacher complexity bounds.
\item[2.] When we connect Rademacher complexity to covering numbers, we need to change the norms to account for this $1 / n$.
\item[3.] It looks more like a regret quantity.
\end{itemize}
(Absolute value version.) The original definition of Rademacher complexity (P. L. Bartlett and Mendelson 2002), which still appears in many papers and books, is
$$
\operatorname{URad}_{|\cdot|}(V)=\underset{\epsilon}{\mathbb{E}} \sup _{u \in V}|\langle\epsilon, u\rangle| .
$$
Most texts now drop the absolute value. Here are my reasons:
\begin{itemize}
\item[1.] $\operatorname{URad}_{|\cdot|}$ violates basic sanity checks: it is possible that $\operatorname{URad}_{|\cdot|}(\{u\}) \neq 0$ and more generally $\operatorname{URad}_{|\cdot|}(V+\{u\}) \neq \operatorname{URad}_{|\cdot|}(V)$, which violates my basic intuition about a "complexity measure."
\item[2.] To obtain $1 / n$ rates rather than $1 / \sqrt{n}$, the notion of local Rademacher complexity was introduced, which necessitated dropping the absolute value essentially due to the preceding sanity checks.
\item[3.] We can use URad to reason about $\operatorname{URad}_{|\cdot|}$, since $\operatorname{URad}_{|\cdot|}(V)=\operatorname{URad}(V \cup-V)$.
\item[4.] While $\operatorname{URad}_{|\cdot|}$ is more convenient for certain operations, e.g., $\operatorname{URad}_{|\cdot|}\left(\cup_{i} V_{i}\right) \leq$ $\sum_{i} \operatorname{URad}_{|\cdot|}\left(V_{i}\right)$, there are reasonable surrogates for URad (as below).
\end{itemize}
The following theorem shows indeed that we can use Rademacher complexity to replace the $\ln |\mathcal{F}|$ term from the finite-class bound with something more general (we'll treat the Rademacher complexity of finite classes shortly).

Theorem 13.1 Let $\mathcal{F}$ be given with $f(z) \in[a, b]$ a.s. $\forall f \in \mathcal{F}$.
\begin{itemize}
\item[1.] With probability $\geq 1-\delta$,
$$
\sup _{f \in \mathcal{F}} \mathbb{E} f(Z)-\frac{1}{n} \sum_{i} f\left(z_{i}\right) \leq \underset{\left(z_{i}\right)_{i=1}^{n}}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \mathbb{E} f(z)-\frac{1}{n} \sum_{i} f\left(z_{i}\right)\right)+(b-a) \sqrt{\frac{\ln (1 / \delta)}{2 n}} .
$$
\item[2.] With probability $\geq 1-\delta$,
$$
\underset{\left(z_{i}\right)_{i=1}^{n}}{\mathbb{E}} \operatorname{URad}\left(\mathcal{F}_{\mid S}\right) \leq \operatorname{URad}\left(\mathcal{F}_{\mid S}\right)+(b-a) \sqrt{\frac{n \ln (1 / \delta)}{2}} .
$$
\item[3.] With probability $\geq 1-\delta$,
$$
\sup _{f \in \mathcal{F}} \mathbb{E} f(Z)-\frac{1}{n} \sum_{i} f\left(z_{i}\right) \leq \frac{2}{n} \operatorname{URad}\left(\mathcal{F}_{\mid S}\right)+3(b-a) \sqrt{\frac{\ln (2 / \delta)}{2 n}} .
$$
\end{itemize}

Remark 13.3 To flip which side has an expectation and which side has an average of random variables, replace $\mathcal{F}$ with $-\mathcal{F}:=\{-f: f \in \mathcal{F}\}$.

The proof of this bound has many interesting points and is spread out over the next few subsections. It has these basic steps:
\begin{itemize}
\item[1.] The expected uniform deviations are upper bounded by the expected Rademacher complexity. This itself is done in two steps:
\begin{itemize}
\item[1.] The expected deviations are upper bounded by expected deviations between two finite samples. This is interesting since we could have reasonably defined generalization in terms of this latter quantity.
\item[2.] These two-sample deviations are upper bounded by expected Rademacher complexity by introducing random signs.
\end{itemize}
\item[2.] We replace this difference in expectations with high probability bounds via a more powerful concentration inequality which we haven't discussed, McDiarmid's inequality.
\end{itemize}

\subsection*{13.1 Generalization without concentration; symmetrization}

We'll use further notation throughout this proof.
$$
\begin{aligned}
Z & \text { r.v.; e.g., }(x, y), \\
\mathcal{F} & \text { functions; e.g., } f(Z)=\ell(g(X), Y), \\
\mathbb{E} & \text { expectation over } Z, \\
\mathbb{E}_{n} & \text { expectation over }\left(Z_{1}, \ldots, Z_{n}\right), \\
\mathbb{E} f & =\mathbb{E} f(Z), \\
\widehat{\mathbb{E}}_{n} f & =\frac{1}{n} \sum_{i} f\left(Z_{i}\right) .
\end{aligned}
$$
In this notation, $\mathcal{R}_{\ell}(g)=\mathbb{E} \ell \circ g$ and $\widehat{\mathcal{R}}_{\ell}(g)=\widehat{\mathbb{E}} \ell \circ g$.

\subsection*{13.1.1 Symmetrization with a ghost sample}

In this first step we'll introduce another sample ("ghost sample"). Let $\left(Z_{1}^{\prime}, \ldots, Z_{n}^{\prime}\right)$ be another iid draw from $Z$; define $\mathbb{E}_{n}^{\prime}$ and $\widehat{\mathbb{E}}_{n}^{\prime}$ analogously.
Lemma $13.1 \mathbb{E}_{n}\left(\sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f\right) \leq \mathbb{E}_{n} \mathbb{E}_{n}^{\prime}\left(\sup _{f \in \mathcal{F}} \widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right)$.
Proof. Fix any $\epsilon>0$ and apx max $f_{\epsilon} \in \mathcal{F}$; then
$$
\begin{aligned}
\underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f\right) & \leq \underset{n}{\mathbb{E}}\left(\mathbb{E} f_{\epsilon}-\widehat{\mathbb{E}}_{n} f_{\epsilon}\right)+\epsilon \\
& =\underset{n}{\mathbb{E}}\left(\underset{n}{\prime} \widehat{\mathbb{E}}_{n}^{\prime} f_{\epsilon}-\widehat{\mathbb{E}}_{n} f_{\epsilon}\right)+\epsilon \\
& =\underset{n}{\prime} \mathbb{E}\left(\widehat{\mathbb{E}}_{n}^{\prime} f_{\epsilon}-\widehat{\mathbb{E}}_{n} f_{\epsilon}\right)+\epsilon \\
& \leq \underset{n}{\prime} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right)+\epsilon
\end{aligned}
$$
Result follows since $\epsilon>0$ was arbitrary.

Remark 13.4 As above, in this section we are working only in expectation for now. In the subsequent section, we'll get high probability bounds. But $\sup _{f \in \mathcal{F}} \mathbb{E} f-\mathbb{E}_{n}^{\prime} f$ is a random variable; can describe it in many other ways too! (E.g., "asymptotic normality.")

As mentioned before, the preceding lemma says we can instead work with two samples. Working with two samples could have been our starting point (and definition of generalization): by itself it is a meaningful and interpretable quantity!

\subsection*{13.1.2 Symmetrization with random signs}

The second step swaps points between the two samples; a magic trick with random signs boils this down into Rademacher complexity.
Lemma $13.2 \mathbb{E}_{n} \mathbb{E}_{n}^{\prime} \sup _{f \in \mathcal{F}}\left(\widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right) \leq \frac{2}{n} \mathbb{E}_{n} \operatorname{URad}\left(\mathcal{F}_{\mid S}\right)$.
Proof. Fix a vector $\epsilon \in\{-1,+1\}^{n}$ and define a r.v. $\left(U_{i}, U_{i}^{\prime}\right):=\left(Z_{i}, Z_{i}^{\prime}\right)$ if $\epsilon=1$ and $\left(U_{i}, U_{i}^{\prime}\right)=$ $\left(Z_{i}^{\prime}, Z_{i}\right)$ if $\epsilon=-1$. Then
$$
\begin{aligned}
\underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right) & =\underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i}\left(f\left(Z_{i}^{\prime}\right)-f\left(Z_{i}\right)\right)\right) \\
& =\underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(U_{i}^{\prime}\right)-f\left(U_{i}\right)\right)\right) .
\end{aligned}
$$
Here's the big trick: since ( $Z_{1}, \ldots, Z_{n}, Z_{1}^{\prime}, \ldots, Z_{n}^{\prime}$ ) and ( $U_{1}, \ldots, U_{n}, U_{1}^{\prime}, \ldots, U_{n}^{\prime}$ ) have same distribution, and $\epsilon$ arbitrary, then (with $\operatorname{Pr}\left[\epsilon_{i}=+1\right]=1 / 2$ iid "Rademacher")
$$
\begin{aligned}
\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right) & =\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(U_{i}^{\prime}\right)-f\left(U_{i}\right)\right)\right) \\
& =\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(Z_{i}^{\prime}\right)-f\left(Z_{i}\right)\right)\right) .
\end{aligned}
$$
Since similarly replacing $\epsilon_{i}$ and $-\epsilon_{i}$ doesn't change $\mathbb{E}_{\epsilon}$,
$$
\begin{aligned}
& \underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \widehat{\mathbb{E}}_{n}^{\prime} f-\widehat{\mathbb{E}}_{n} f\right) \\
& =\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(Z_{i}^{\prime}\right)-f\left(Z_{i}\right)\right)\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f, f^{\prime} \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(Z_{i}^{\prime}\right)-f^{\prime}\left(Z_{i}\right)\right)\right) \\
& =\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f^{\prime} \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(f\left(Z_{i}^{\prime}\right)\right)\right)+\underset{\epsilon}{\mathbb{E}} \underset{n}{\mathbb{E}}\left(\sup _{f \in \mathcal{F}} \frac{1}{n} \sum_{i} \epsilon_{i}\left(-f^{\prime}\left(Z_{i}\right)\right)\right) \\
& =\underset{n}{2} \underset{n}{\mathbb{E}} \frac{1}{\mathbb{E}_{\epsilon}} \sup _{f \in \mathcal{F}} \sum_{i} \epsilon_{i}\left(f\left(Z_{i}\right)\right)=2 \underset{n}{\mathbb{E}} \frac{1}{n} \operatorname{URad}\left(\mathcal{F}_{\mid S}\right) .
\end{aligned}
$$

\subsection*{13.2 Generalization with concentration}

We controlled expected uniform deviations: $\mathbb{E}_{n} \sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f$.
High probability bounds will follow via concentration inequalities.
Theorem 13.2 (McDiarmid) Suppose $F: \mathbb{R}^{n} \rightarrow \mathbb{R}$ satisfies "bounded differences": $\forall i \in$ $\{1, \ldots, n\} \exists c_{i}$,
$$
\sup _{z_{1}, \ldots, z_{n}, z_{i}^{\prime}}\left|F\left(z_{1}, \ldots, z_{i}, \ldots, z_{n}\right)-F\left(z_{1}, \ldots, z_{i}^{\prime}, \ldots, z_{n}\right)\right| \leq c_{i} .
$$
With $\mathrm{pr} \geq 1-\delta$,
$$
\underset{n}{\mathbb{E}} F\left(Z_{1}, \ldots, Z_{n}\right) \leq F\left(Z_{1}, \ldots, Z_{n}\right)+\sqrt{\frac{\sum_{i} c_{i}^{2}}{2} \ln (1 / \delta)} .
$$

Remark 13.5 I'm omitting the proof. A standard way is via a Martingale variant of the Chernoff bounding method. The Martingale adds one point at a time, and sees how things grow.
Hoeffding follows by setting $F(\vec{Z})=\sum_{i} Z_{i} / n$ and verifying bounded differences $c_{i}:=\left(b_{i}-a_{i}\right) / n$.
Proof of +Theorem 13.1.
The third bullet item follows from the first two by union bounding. To prove the first two, it suffices to apply the earlier two lemmas on expectations and verify the quantities satisfy bounded differences with constant $(b-a) / n$ and $(b-a)$, respectively.
For the first quantity, for any $i$ and $\left(z_{1}, \ldots, z_{n}, z_{i}^{\prime}\right)$ and writing $z_{j}^{\prime}:=z_{j}$ for $z_{j} \neq z_{i}$ for convenience,
$$
\begin{aligned}
\left|\sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f-\sup _{g \in \mathcal{F}}\left(\mathbb{E} g-\widehat{\mathbb{E}}_{n}^{\prime} g\right)\right| & =\left|\sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f-\sup _{g \in \mathcal{F}}\left(\mathbb{E} g-\widehat{\mathbb{E}}_{n} g+g\left(z_{i}\right)-g\left(z_{i}^{\prime}\right)\right)\right| \\
& \leq \sup _{h \in \mathcal{F}}\left|\sup _{f \in \mathcal{F}} \mathbb{E} f-\widehat{\mathbb{E}}_{n} f-\sup _{g \in \mathcal{F}}\left(\mathbb{E} g-\widehat{\mathbb{E}}_{n} g+h\left(z_{i}\right) / n-h\left(z_{i}^{\prime}\right)\right) / n\right| \\
& \left.=\sup _{h \in \mathcal{F}} \mid h\left(z_{i}\right)-h\left(z_{i}^{\prime}\right)\right) \mid / n \\
& \leq \frac{b-a}{n} .
\end{aligned}
$$
Using similar notation, and additionally writing $S$ and $S^{\prime}$ for the two samples, for the Rademacher complexity,
$$
\begin{aligned}
\left|\operatorname{URad}\left(\mathcal{F}_{\mid S}\right)-\operatorname{URad}\left(\mathcal{F}_{\mid S^{\prime}}\right)\right| & =\left|\operatorname{URad}\left(\mathcal{F}_{\mid S}\right)-\underset{\epsilon}{\mathbb{E}} \sup _{f \in \mathcal{F}} \sum_{i=1}^{n} \epsilon_{i} f\left(z_{i}^{\prime}\right)\right| \\
& =\left|\operatorname{URad}\left(\mathcal{F}_{\mid S}\right)-\underset{\epsilon}{\mathbb{E}} \sup _{f \in \mathcal{F}} \sum_{i=1}^{n} \epsilon_{i} f\left(z_{i}\right)-\epsilon_{i} f\left(z_{i}\right)+\epsilon_{i} f\left(z_{i}^{\prime}\right)\right| \\
& \leq \sup _{h \in \mathcal{F}}\left|\operatorname{URad}\left(\mathcal{F}_{\mid S}\right)-\underset{\epsilon}{\mathbb{E}} \sup _{f \in \mathcal{F}} \sum_{i=1}^{n} \epsilon_{i} f\left(z_{i}\right)-\epsilon_{i} h\left(z_{i}\right)+\epsilon_{i} h\left(z_{i}^{\prime}\right)\right| \\
& \leq \sup _{h \in \mathcal{F}} \underset{\epsilon_{i}}{\mathbb{E}}\left|\epsilon_{i} h\left(z_{i}\right)+\epsilon_{i} h\left(z_{i}^{\prime}\right)\right| \leq(b-a)
\end{aligned}
$$

\subsection*{13.3 Example: basic logistic regression generalization analysis}

Let's consider logistic regression with bounded weights:
$$
\begin{aligned}
\ell(y f(x)) & :=\ln (1+\exp (-y f(x))), \\
\left|\ell^{\prime}\right| & \leq 1, \\
\mathcal{F} & :=\left\{w \in \mathbb{R}^{d}:\|w\| \leq B\right\}, \\
(\ell \circ \mathcal{F})_{\mid S} & :=\left\{\left(\ell\left(y_{1} w^{\top} x_{1}\right), \ldots, \ell\left(y_{n} w^{\top} x_{n}\right)\right):\|w\| \leq B\right\}, \\
\mathcal{R}_{\ell}(w) & :=\mathbb{E} \ell\left(Y w^{\top} X\right), \\
\widehat{\mathcal{R}}_{\ell}(w) & :=\frac{1}{n} \sum_{i} \ell\left(y_{i} w^{\top} x_{i}\right) .
\end{aligned}
$$
The goal is to control $\mathcal{R}_{\ell}-\widehat{\mathcal{R}}_{\ell}$ over $\mathcal{F}$ via the earlier theorem; our main effort is in controlling $\operatorname{URad}\left((\ell \circ \mathcal{F})_{S}\right)$.

This has two steps:
\begin{itemize}
\item[-] "Peeling" off $\ell$.
\item[-] Rademacher complexity of linear predictors.
\end{itemize}

Lemma 13.3 Let $\ell: \mathbb{R}^{n} \rightarrow \mathbb{R}^{n}$ be a vector of univariate $L$-lipschitz functions. Then $\operatorname{URad}(\ell \circ$ $V) \leq L \cdot \operatorname{URad}(V)$.

Proof. The idea of the proof is to "de-symmetrize" and get a difference of coordinates to which we can apply the definition of $L$. To start,
$$
\begin{aligned}
\operatorname{URad}(\ell \circ V) & =\mathbb{E} \sup _{u \in V} \sum_{i} \epsilon_{i} \ell_{i}\left(u_{i}\right) \\
& =\frac{1}{2} \underset{\epsilon_{2: n}}{\mathbb{E}} \sup _{u, w \in V}\left(\ell_{1}\left(u_{1}\right)-\ell_{1}\left(w_{1}\right)+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) \\
& \leq \frac{1}{2} \underset{\epsilon_{2: n}}{\mathbb{E}} \sup _{u, w \in V}\left(L\left|u_{1}-w_{1}\right|+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) .
\end{aligned}
$$
To get rid of the absolute value, for any $\epsilon$, by considering swapping $u$ and $w$,
$$
\begin{aligned}
& \sup _{u, w \in V}\left(L\left|u_{1}-w_{1}\right|+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) \\
= & \max \left\{\sup _{u, w \in V}\left(L\left(u_{1}-w_{1}\right)+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right),\right. \\
& \left.\sup _{u, w}\left(L\left(w_{1}-u_{1}\right)+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right)\right\} \\
= & \sup _{u, w \in V}\left(L\left(u_{1}-w_{1}\right)+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) .
\end{aligned}
$$

As such,
$$
\begin{aligned}
\operatorname{URad}(\ell \circ V) & \leq \frac{1}{2} \underset{\epsilon_{2: n}}{\mathbb{E}} \sup _{u, w \in V}\left(L\left|u_{1}-w_{1}\right|+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) \\
& =\frac{1}{2} \underset{\epsilon_{2: n}}{\mathbb{E}} \sup _{u, w \in V}\left(L\left(u_{1}-w_{1}\right)+\sum_{i=2}^{n} \epsilon_{i}\left(\ell_{i}\left(u_{i}\right)+\ell_{i}\left(w_{i}\right)\right)\right) \\
& =\underset{\epsilon}{\mathbb{E}} \sup _{u \in V}\left[L \epsilon_{1} u_{1}+\sum_{i=2}^{n} \epsilon_{i} \ell_{i}\left(u_{i}\right)\right] .
\end{aligned}
$$
Repeating this procedure for the other coordinates gives the bound.
Revisiting our overloaded composition notation:
$$
\begin{aligned}
(\ell \circ f) & =((x, y) \mapsto \ell(-y f(x))), \\
\ell \circ \mathcal{F} & =\{\ell \circ f: f \in \mathcal{F}\} .
\end{aligned}
$$

Corollary 13.1 Suppose $\ell$ is $L$-lipschitz and $\ell \circ \mathcal{F} \in[a, b]$ a.s.. With probability $\geq 1-\delta$, every $f \in \mathcal{F}$ satisfies
$$
\mathcal{R}_{\ell}(f) \leq \widehat{\mathcal{R}}_{\ell}(f)+\frac{2 L}{n} \operatorname{URad}\left(\mathcal{F}_{\mid S}\right)+3(b-a) \sqrt{\frac{\ln (2 / \delta)}{2 n}} .
$$

Proof. Use the lipschitz composition lemma with
$$
\begin{aligned}
\mid \ell\left(-y_{i} f\left(x_{i}\right)-\ell\left(-y_{i} f^{\prime}\left(x_{i}\right)\right) \mid\right. & \left.\leq L \mid-y_{i} f\left(x_{i}\right)+y_{i} f^{\prime}\left(x_{i}\right)\right) \mid \\
& \left.\leq L \mid f\left(x_{i}\right)-f^{\prime}\left(x_{i}\right)\right) \mid .
\end{aligned}
$$
Now let's handle step 2: Rademacher complexity of linear predictors (in $\ell_{2}$ ).
Theorem 13.3 Collect sample $S:=\left(x_{1}, \ldots, x_{n}\right)$ into rows of $X \in \mathbb{R}^{n \times d}$.
$$
\left.\operatorname{URad}\left(\left\{x \mapsto\langle w, x\rangle:\|w\|_{2} \leq B\right\}_{\mid S}\right\}\right) \leq B\|X\|_{F} .
$$

Proof. Fix any $\epsilon \in\{-1,+1\}^{n}$. Then
$$
\sup _{\|w\| \leq B} \sum_{i} \epsilon_{i}\left\langle w, x_{i}\right\rangle=\sup _{\|w\| \leq B}\left\langle w, \sum_{i} \epsilon_{i} x_{i}\right\rangle=B\left\|\sum_{i} \epsilon_{i} x_{i}\right\| .
$$
We'll bound this norm with Jensen's inequality (only inequality in whole proof!):
$$
\mathbb{E}\left\|\sum_{i} \epsilon_{i} x_{i}\right\|=\mathbb{E} \sqrt{\left\|\sum_{i} \epsilon_{i} x_{i}\right\|^{2}} \leq \sqrt{\mathbb{E}\left\|\sum_{i} \epsilon_{i} x_{i}\right\|^{2}} .
$$
To finish,
$$
\mathbb{E}\left\|\sum_{i} \epsilon_{i} x_{i}\right\|^{2}=\mathbb{E}\left(\sum_{i}\left\|\epsilon_{i} x_{i}\right\|^{2}+\sum_{i, j}\left\langle\epsilon_{i} x_{i}, \epsilon_{j} x_{j}\right\rangle\right)=\mathbb{E} \sum_{i}\left\|x_{i}\right\|^{2}=\|X\|_{F}^{2} .
$$

Remark 13.6 By Khinchine's inequality, the preceding Rademacher complexity estimate is tight up to constants.

Let's now return to the logistic regression example!
Example 13.2 (logistic regression) Suppose $\|w\| \leq B$ and $\left\|x_{i}\right\| \leq 1$, and the loss is the 1-Lipschitz logistic loss $\ell_{\log }(z):=\ln (1+\exp (z))$. Note $\ell(\langle w, y x\rangle) \geq 0$ and $\ell(\langle w, y x\rangle) \leq$ $\ln (2)+\langle w, y x\rangle \leq \ln (2)+B$.

Combining the main Rademacher bound with the Lipschitz composition lemma and the Rademacher bound on linear predictors, with probability at least $1-\delta$, every $w \in \mathbb{R}^{d}$ with $\|w\| \leq B$ satisfies
$$
\begin{aligned}
\mathcal{R}_{\ell}(w) & \leq \widehat{\mathcal{R}}_{\ell}(w)+\frac{2}{n} \operatorname{URad}\left((\ell \circ \mathcal{F})_{\mid S}\right)+3(\ln (2)+B) \sqrt{\ln (2 / \delta) /(2 n)} \\
& \leq \widehat{\mathcal{R}}_{\ell}(w)+\frac{2 B\|X\|_{F}}{n}+3(\ln (2)+B) \sqrt{\ln (2 / \delta) /(2 n)} \\
& \leq \widehat{\mathcal{R}}_{\ell}(w)+\frac{2 B+3(B+\ln (2)) \sqrt{\ln (2 / \delta) / 2}}{\sqrt{n}} .
\end{aligned}
$$

Remark 13.7 (Average case vs worst case.) Here we replaced $\|X\|_{F}$ with the looser $\sqrt{n}$.
This bound scales as the SGD logistic regression bound proved via Azuma, despite following a somewhat different route (Azuma and McDiarmid are both proved with Chernoff bounding method; the former approach involves no symmetrization, whereas the latter holds for more than the output of an algorithm).

It would be nice to have an "average Lipschitz" bound rather than "worst-case Lipschitz"; e.g., when working with neural networks and the ReLU, which seems it can kill off many inputs! But it's not clear how to do this. Relatedly: regularizing the gradient is sometimes used in practice?

\subsection*{13.4 Margin bounds}

In the logistic regression example, we peeled off the loss and bounded the Rademacher complexity of the predictors.

If most training labels are predicted not only accurately, but with a large margin, as in section 10, then we can further reduce the generalization bound.

Define $\ell_{\gamma}(z):=\max \{0, \min \{1,1-z / \gamma\}\}, \mathcal{R}_{\gamma}(f):=\mathcal{R}_{\ell_{\gamma}}(f)=\mathbb{E} \ell_{\gamma}(Y f(X))$, and recall $\mathcal{R}_{\mathrm{z}}(f)=$ $\operatorname{Pr}[f(X) \neq Y]$.

Theorem 13.4 For any margin $\gamma>0$, with probability $\geq 1-\delta, \forall f \in \mathcal{F}$,
$$
\mathcal{R}_{\mathrm{z}}(f) \leq \mathcal{R}_{\gamma}(f) \leq \widehat{\mathcal{R}}_{\gamma}(f)+\frac{2}{n \gamma} \operatorname{URad}(\mathcal{F})+3 \sqrt{\frac{\ln (2 / \delta)}{2 n}} .
$$

Proof. Since
$$
\mathbf{1}[\operatorname{sgn}(f(x)) \neq y] \leq \mathbf{1}[-f(x) y \geq 0] \leq \ell_{\gamma}(f(x) y),
$$
then $\mathcal{R}_{\mathrm{z}}(f) \leq \mathcal{R}_{\gamma}(f)$. The bound between $\mathcal{R}_{\gamma}$ and $\widehat{\mathcal{R}}_{\gamma}$ follows from the fundamental Rademacher bound, and by peeling the $\frac{1}{\gamma}$-Lipschitz function $\ell_{\gamma}$.
[ mjt : is that using per-example lipschitz? need to restate peeling? also, properly invoke peeling?]

Remark 13.8 (bibliographic notes) As a generalization notion, this was first introduced for 2-layer networks in (P. L. Bartlett 1996), and then carried to many other settings (SVM, boosting, ...)

There are many different proof schemes; another one uses sparsification (Schapire et al. 1997).
This approach is again being extensively used for deep networks, since it seems that while weight matrix norms grow indefinitely, the margins grow along with them (P. Bartlett, Foster, and Telgarsky 2017).

\subsection*{13.5 Finite class bounds}

In our warm-up example of finite classes, our complexity term was $\ln |\mathcal{F}|$. Here we will recover that, via Rademacher complexity. Moreover, the bound has a special form which will be useful in the later VC dimension and especially covering sections.

Theorem 13.5 (Massart finite lemma) $\operatorname{URad}(V) \leq \sup _{u \in V}\|u\|_{2} \sqrt{2 \ln |V|}$.
Remark $13.9 \ln |V|$ is what we expect from union bound.
The $\|\cdot\|_{2}$ geometry here is intrinsic here; I don't know how to replace it with other norms without introducing looseness. This matters later when we encounter the Dudley Entropy integral.

We'll prove this via a few lemmas.
Lemma 13.4 If ( $X_{1}, \ldots, X_{n}$ ) are $c^{2}$-subgaussian, then $\mathbb{E} \max _{i} X_{i} \leq c \sqrt{2 \ln (n)}$.
Proof.
$$
\begin{aligned}
\mathbb{E} \max _{i} X_{i} & =\inf _{t>0} \mathbb{E} \frac{1}{t} \ln \max _{i} \exp \left(t X_{i}\right) \leq \inf _{t>0} \mathbb{E} \frac{1}{t} \ln \sum_{i} \exp \left(t X_{i}\right) \\
& \leq \inf _{t>0} \frac{1}{t} \ln \sum_{i} \mathbb{E} \exp \left(t X_{i}\right) \leq \inf _{t>0} \frac{1}{t} \ln \sum_{i} \exp \left(t^{2} c^{2} / 2\right) \\
& =\inf _{t>0}\left(\ln (n) / t+c^{2} t / 2\right)
\end{aligned}
$$
and plug in minimizer $t=\sqrt{2 \ln (n) / c^{2}}$
Lemma 13.5 If ( $X_{1}, \ldots, X_{n}$ ) are $c_{i}^{2}$-subgaussian and independent, $\sum_{i} X_{i}$ is $\|\vec{c}\|_{2}^{2}$-subgaussian.
Proof. We did this in the concentration lecture, but here it is again:
$$
\mathbb{E} \exp \left(t \sum_{i} X_{i}\right)=\prod_{i} \mathbb{E} \exp \left(t X_{i}\right) \leq \prod_{i} \exp \left(t^{2} c_{i}^{2} / 2\right)=\exp \left(t^{2}\|\vec{c}\|_{2}^{2} / 2\right) .
$$

Proof of +Theorem 13.5 (Massart finite lemma).
Let $\vec{\epsilon}$ be iid Rademacher and fix $u \in V$. Define $X_{u, i}:=\epsilon_{i} u_{i}$ and $X_{u}:=\sum_{i} X_{u, i}$.
By Hoeffding lemma, $X_{u, i}$ is $\left(u_{i}--u_{i}\right)^{2} / 4=u_{i}^{2}$-subgaussian, thus (by Lemma) $X_{u}$ is $\|u\|_{2}^{2}$ - subgaussian. Thus
$$
\operatorname{URad}(V)=\underset{\epsilon}{\mathbb{E}} \max _{u \in V}\langle\epsilon, u\rangle=\underset{\epsilon}{\mathbb{E}} \max _{u \in V} X_{u} \leq \max _{u \in V}\|u\|_{2} \sqrt{2 \ln |V|} .
$$

\subsection*{13.6 Weaknesses of Rademacher complexity}
[ mjt®: not an exhaustive list...]
\begin{itemize}
\item[-] The bounds we will prove shortly are all loose. To some extent, it was argued in (Neyshabur, Tomioka, and Srebro 2014; Zhang et al. 2017) and (Nagarajan and Kolter 2019) that this may be intrinsic to Rademacher complexity, though these arguments can be overturned in various settings (in the former, via a posteriori bounds, e.g., as obtained via union bound; in the latter case, by considering a modified set of good predictors for the same problem); as such, that particular criticism is unclear. An alternative approach was highlighted in (Dziugaite and Roy 2017), however the bounds produced there are averages over some collection of predictors, and not directly comparable to the bounds here. Overall, though, many authors are investigating alternatives to the definition of generalization.
\item[-] Looking outside the specific setting of neural network generalization, Rademacher complexity has been widely adopted since, to a great extent, it can cleanly re-prove many existing bounds, and moreover elements of Rademacher complexity proofs exist many decades prior to the coining of the term (P. L. Bartlett and Mendelson 2002). However, already in these settings, Rademacher complexity has extensive weaknesses.
\begin{itemize}
\item[-] For many learning problems, extensive effort was put into fast or optimal learning rates, which often boiled down to replacing a $1 / \sqrt{n}$ dependency with a $1 / n$. While Local Rademacher Complexity is able to recover some of these bounds, it does not seem to recover all of them, and moreover the proofs are often very complicated.
\item[-] In many non-parametric learning settings, for example $k$-nearest-neighbor, the best bounds all use a direct analysis (Chaudhuri and Dasgupta 2014), and attempts to recover these analyses with Rademacher complexity have been unsuccessful.
\item[-] Closer to the investigation in these lecture notes, there are even cases where a direct Martingale analysis of SGD slightly beats the application of uniform convergence to the output of gradient descent, and similarly to the preceding case, attempts to close this gap have been unsuccessful (Ji and Telgarsky 2019a).
\end{itemize}
\end{itemize}

\section*{14 Two Rademacher complexity proofs for deep networks}

We will give two bounds, obtained by inductively peeling off layers.
\begin{itemize}
\item[-] One will depend on $\left\|W_{i}^{\mathrm{T}}\right\|_{1, \infty}$. This bound has a pretty clean proof, and appeared in (P. L. Bartlett and Mendelson 2002).
\item[-] The other will depend on $\left\|W_{i}^{\mathrm{T}}\right\|_{\mathrm{F}}$, and is more recent (Golowich, Rakhlin, and Shamir 2018).
\end{itemize}
[ mjt®: also i didn't mention yet that the other proof techniques reduce to this one?]

\subsection*{14.1 First "layer peeling" proof: $(1, \infty)$ norm}

Theorem 14.1 Let $\rho$-Lipschitz activations $\sigma_{i}$ satisfy $\sigma_{i}(0)=0$, and
$$
\mathcal{F}:=\left\{x \mapsto \sigma_{L}\left(W_{L} \sigma_{L_{1}}\left(\cdots \sigma_{1}\left(W_{1} x\right) \cdots\right)\right):\left\|W_{i}^{\mathrm{T}}\right\|_{1, \infty} \leq B\right\}
$$

Then $\operatorname{URad}\left(\mathcal{F}_{\mid S}\right) \leq\|X\|_{2, \infty}(2 \rho B)^{L} \sqrt{2 \ln (d)}$.
Remark 14.1 Notation $\|M\|_{b, c}=\left\|\left(\left\|M_{: 1}\right\|_{b}, \ldots,\left\|M_{: d}\right\|_{b}\right)\right\|_{c}$ means apply $b$-norm to columns, then $c$-norm to resulting vector.

Many newer bounds replace $\left\|W_{i}^{\top}\right\|$ with a distance to initialization. (The NTK is one regime where this helps.) I don't know how to use distance to initialize in the bounds in this section, but a later bound can handle it.
$(\rho B)^{L}$ is roughly a Lipschitz constant of the network according to $\infty$-norm bounded inputs. Ideally we'd have "average Lipschitz" not "worst case," but we're still far from that...

The factor $2^{L}$ is not good and the next section gives one technique to remove it.
We'll prove this with an induction "peeling" off layers. This peeling will use the following lemma, which collects many standard Rademacher properties.

Lemma 14.1
\begin{itemize}
\item[1.] $\operatorname{URad}(V) \geq 0$.
\item[2.] $\operatorname{URad}(c V+\{u\})=|c| \operatorname{URad}(V)$.
\item[3.] $\operatorname{URad}(\operatorname{conv}(V))=\operatorname{URad}(V)$.
\item[4.] Let $\left(V_{i}\right)_{i \geq 0}$ be given with $\sup _{u \in V_{i}}\langle u, \epsilon\rangle \geq 0 \forall \epsilon \in\{-1,+1\}^{n}$. (E.g., $V_{i}=-V_{i}$, or $0 \in V_{i}$.) Then $\operatorname{URad}\left(\cup_{i} V_{i}\right) \leq \sum_{i} \operatorname{URad}\left(V_{i}\right)$.
\item[5.] $\operatorname{URad}(V)=\operatorname{URad}(-V)$.
\end{itemize}

Remark 14.2
\begin{itemize}
\item[(3)] is a mixed blessing: "Rademacher is insensitive to convex hulls,"
\item[(4)] is true for $\operatorname{URad}_{|\cdot|}$ directly, where $\operatorname{URad}_{|\cdot|}(V)=\mathbb{E}_{\epsilon} \sup _{u \in V}|\langle\epsilon, u\rangle|$ is the original definition of (unnormalized) Rademacher complexity: define $W_{i}:=V_{i} \cup-V_{i}$, which satisfies the conditions, and note $\left(\cup_{i} V_{i}\right) \cup-\left(\cup_{i} V_{i}\right)=\cup_{i} W_{i}$. Since $\operatorname{URad}_{|\cdot|}\left(V_{i}\right)=\operatorname{URad}\left(W_{i}\right)$, then $\operatorname{URad}_{|\cdot|}\left(\cup_{i} V_{i}\right)=\operatorname{URad}\left(\cup_{i} W_{i}\right) \leq \sum_{i \geq 1} \operatorname{URad}\left(W_{i}\right)=\sum_{i \geq 1} \operatorname{URad}_{|\cdot|}\left(V_{i}\right)$. [ mjt®: is this where i messed up and clipped an older Urada remark?]
\item[(6)] is important and we'll do the proof and some implications in homework.
\end{itemize}

Proof of +Lemma 14.1.
\begin{itemize}
\item[1.] Fix any $u_{0} \in V$; then $\mathbb{E}_{\epsilon} \sup _{u \in V}\langle\epsilon, v\rangle \geq \mathbb{E}_{\epsilon}\left\langle\epsilon, u_{0}\right\rangle=0$.
\item[2.] Can get inequality with $|c|$-Lipschitz functions $\ell_{i}(r):=c \cdot r+u_{i}$; for equality, note $-\epsilon c$ and $\epsilon c$ are same in distribution.
\end{itemize}
\begin{itemize}
\item[3.] This follows since optimization over a polytope is achieved at a corner. In detail,
$$
\begin{aligned}
\operatorname{URad}(\operatorname{conv}(V)) & =\underset{\epsilon}{\mathbb{E}} \sup _{\substack{k \geq 1 \\
\alpha \in \Delta_{k}}} \sup _{u_{1}, \ldots, u_{k} \in V}\left\langle\epsilon, \sum_{j} \alpha_{j} u_{j}\right\rangle \\
& =\underset{\epsilon}{\mathbb{E}} \sup _{\substack{k \geq 1 \\
\alpha \in \Delta_{k}}} \sum_{j} \alpha_{j} \sup _{u_{j} \in V}\left\langle\epsilon, u_{j}\right\rangle \\
& =\underset{\epsilon}{\mathbb{E}}\left(\sup _{\substack{k \geq 1 \\
\alpha \in \Delta_{k}}} \sum_{j} \alpha_{j}\right) \sup _{u \in V}\langle\epsilon, u\rangle \\
& =\operatorname{URad}(V) .
\end{aligned}
$$
\item[4.] Using the condition,
$$
\begin{aligned}
\underset{\epsilon}{\mathbb{E}} \sup _{u \in \cup_{i} V_{i}}\langle\epsilon, u\rangle & =\underset{\epsilon}{\mathbb{E}} \sup _{i} \sup _{u \in V_{i}}\langle\epsilon, u\rangle \leq \underset{\epsilon}{\mathbb{E}} \sum_{i} \sup _{u \in V_{i}}\langle\epsilon, u\rangle \\
& =\sum_{i \geq 1} \operatorname{URad}\left(V_{i}\right) .
\end{aligned}
$$
\item[5.] Since integrating over $\epsilon$ is the same as integrating over $-\epsilon$ (the two are equivalent distributions),
$$
\operatorname{URad}(-V)=\underset{\epsilon}{\mathbb{E}} \sup _{u \in V}\langle\epsilon,-u\rangle=\underset{\epsilon}{\mathbb{E}} \sup _{u \in V}\langle-\epsilon,-u\rangle=\operatorname{URad}(V) .
$$
\end{itemize}

Proof of +Theorem 14.1.
Let $\mathcal{F}_{i}$ denote functions computed by nodes in layer $i$. It'll be shown by induction that
$$
\operatorname{URad}\left(\left(\mathcal{F}_{i}\right)_{\mid S}\right) \leq\|X\|_{2, \infty}(2 \rho B)^{i} \sqrt{2 \ln (d)} .
$$

Base case $(i=0)$ : by the Massart finite lemma,
$$
\begin{aligned}
\operatorname{URad}\left(\left(\mathcal{F}_{i}\right)_{\mid S}\right) & =\operatorname{URad}\left(\left\{x \mapsto x_{j}: j \in\{1, \ldots, d\}\right\}_{\mid S}\right) \\
& \leq\left(\max _{j}\left\|\left(x_{1}\right)_{j}, \ldots,\left(x_{n}\right)_{j}\right\|_{2}\right) \sqrt{2 \ln (d)} \\
& =\|X\|_{2, \infty} \sqrt{2 \ln d}=\|X\|_{2, \infty}(2 \rho B)^{0} \sqrt{2 \ln d} .
\end{aligned}
$$

Inductive step. Since $0=\sigma(\langle 0, F(x)\rangle) \in \mathcal{F}_{i+1}$, applying both Lipschitz peeling and the preceding multi-part lemma,
$$
\begin{aligned}
& \operatorname{URad}\left(\left(\mathcal{F}_{i+1}\right)_{\mid S}\right) \\
& =\operatorname{URad}\left(\left\{x \mapsto \sigma_{i+1}\left(\left\|W_{i+1}^{\top}\right\|_{1, \infty} g(x)\right): g \in \operatorname{conv}\left(-\mathcal{F}_{i} \cup \mathcal{F}_{i}\right)\right\}_{\mid S}\right) \\
& \leq \rho B \cdot \operatorname{URad}\left(-\left(\mathcal{F}_{i}\right)_{\mid S} \cup\left(\mathcal{F}_{i}\right)_{\mid S}\right) \\
& \leq 2 \rho B \cdot \operatorname{URad}\left(\left(\mathcal{F}_{i}\right)_{\mid S}\right) \\
& \leq(2 \rho B)^{i+1}\|X\|_{2, \infty} \sqrt{2 \ln d} .
\end{aligned}
$$

Remark 14.3 There are many related norm-based proofs now changing constants and also
$(1, \infty)$; see for instance Neyshabur-Tomioka-Srebro, Bartlett-Foster-Telgarsky (we'll cover this), Golowich-Rakhlin-Shamir (we'll cover this), Barron-Klusowski.

The best lower bound is roughly what you get by writing a linear function as a deep network .

The proof does not "coordinate" the behavior of adjacent layers in any way, and worst-cases what can happen.

\subsection*{14.2 Second "layer peeling" proof: Frobenius norm}

Theorem 14.2 ((Theorem 1, Golowich, Rakhlin, and Shamir 2018)) Let 1-Lipschitz positive homogeneous activation $\sigma_{i}$ be given, and
$$
\mathcal{F}:=\left\{x \mapsto \sigma_{L}\left(W_{L} \sigma_{L_{1}}\left(\cdots \sigma_{1}\left(W_{1} x\right) \cdots\right)\right):\left\|W_{i}\right\|_{\mathrm{F}} \leq B\right\} .
$$
Then
$$
\operatorname{URad}\left(\mathcal{F}_{\mid S}\right) \leq B^{L}\|X\|_{\mathrm{F}}(1+\sqrt{2 L \ln (2)}) .
$$

Remark 14.4 The criticisms of the previous layer peeling proof still apply, except we've removed $2^{L}$.

The proof technique can also handle other matrix norms (though with some adjustment), bringing it closer to the previous layer peeling proof.

For an earlier version of this bound but including things like $2^{L}$, see Neyshabur-Tomioka-Srebro. [ mjt ® : I need a proper citation]
The main proof trick (to remove $2^{L}$ ) is to replace $\mathbb{E}_{\epsilon}$ with $\ln \mathbb{E}_{\epsilon} \exp$; the $2^{L}$ now appears inside the ln.

To make this work, we need two calculations, which we'll wrap up into lemmas.
\begin{itemize}
\item[-] When we do "Lipschitz peeling," we now have to deal with exp inside $\mathbb{E}_{\epsilon}$. Magically, things still work, but the proof is nastier, and we'll not include it.
\item[-] That base case of the previous layer peeling could by handled by the Massart finite lemma; this time we end up with something of the form $\mathbb{E}_{\epsilon} \exp \left(t\left\|X^{\top} \epsilon\right\|_{2}\right)$.
\item[-] Comparing to the $\infty \rightarrow \infty$ operator norm (aka $(1, \infty))$ bound, let's suppose $W \in \mathbb{R}^{m \times m}$ has row/node norm $\left\|W_{j:}\right\|_{2} \approx 1$, thus $\left\|W_{j:}\right\|_{1} \approx \sqrt{m}$, and
$$
\|W\|_{\mathrm{F}} \approx \sqrt{m} \approx\left\|W^{\mathrm{T}}\right\|_{1, \infty},
$$
so this bound only really improves on the previous one by removing $2^{L}$ ?
\end{itemize}
Here is our refined Lipschitz peeling bound, stated without proof.
Lemma 14.2 ((Eq. 4.20, Ledoux and Talagrand 1991)) Let $\ell: \mathbb{R}^{n} \rightarrow \mathbb{R}^{n}$ be a vector of univariate $\rho$-lipschitz functions with $\ell_{i}(0)=0$. Then
$$
\underset{\epsilon}{\mathbb{E}} \exp \left(\sup _{u \in V} \sum_{i} \epsilon_{i} \ell_{i}\left(u_{i}\right)\right) \leq \underset{\epsilon}{\mathbb{E}} \exp \left(\rho \sup _{u \in V} \sum_{i} \epsilon_{i} u_{i}\right) .
$$

Remark 14.5 With exp gone, our proof was pretty clean, but all proofs I know of this are more complicated case analyses. So I will not include a proof

The peeling proof will end with a term $\mathbb{E} \exp \left(t\left\|X^{\top} \epsilon\right\|\right)$, and we'll optimize the $t$ to get the final bound. Consequently, we are proving $\left\|X^{\top} \epsilon\right\|$ is sub-Gaussian!

Lemma $14.3 \mathbb{E}\left\|X^{\top} \epsilon\right\|_{2} \leq\|X\|_{\mathrm{F}}$ and $\left\|X^{\top} \epsilon\right\|$ is ( $\mathbb{E}\left\|X^{\top} \epsilon\right\|,\|X\|_{\mathrm{F}}^{2}$ )-sub-Gaussian.
Proof. Following the notation of (Wainwright 2015), define
$$
Y_{k}:=\mathbb{E}\left[\left\|X^{\top} \epsilon\right\|_{2} \mid \epsilon_{1}, \ldots, \epsilon_{k}\right], D_{k}:=Y_{k}-Y_{k-1},
$$
whereby $Y_{n}-Y_{0}=\sum_{k} D_{k}$. For the base case, as usual
$$
\mathbb{E}\left\|X^{\top} \epsilon\right\|_{2} \leq \sqrt{\mathbb{E}\left\|X^{\top} \epsilon\right\|^{2}}=\sqrt{\sum_{j=1}^{d} \mathbb{E}\left(X_{: j}^{\top} \epsilon\right)^{2}}=\sqrt{\sum_{j=1}^{d}\left\|X_{: j}\right\|^{2}}=\|X\|_{\mathrm{F}} .
$$
Supposing $\epsilon$ and $\epsilon^{\prime}$ only differ on $\epsilon_{k}$,
$$
\begin{aligned}
\sup _{\epsilon_{k}}\left|\left\|X^{\top} \epsilon\right\|-\left\|X^{\top} \epsilon^{\prime}\right\|\right|^{2} & \leq \sup _{\epsilon_{k}}\left\|X^{\top}\left(\epsilon-\epsilon^{\prime}\right)\right\|^{2}=\sup _{\epsilon_{k}} \sum_{j=1}^{d}\left(X_{: j}^{\top}\left(\epsilon-\epsilon^{\prime}\right)\right)^{2} \\
& =\sup _{\epsilon_{k}} \sum_{j=1}^{d}\left(X_{k, j}\left(\epsilon_{k}-\epsilon_{k}^{\prime}\right)\right)^{2} \leq 4\left\|X_{k:}\right\|^{2},
\end{aligned}
$$
therefore by the (conditional) Hoeffding lemma, $D_{k}$ is $\left\|X_{k}:\right\|^{2}$-sub-Gaussian, thus (Theorem 2.3, Wainwright 2015) grants $\sum_{k} D_{k}$ is $\sigma^{2}$-sub-Gaussian with $\sigma^{2}=\sum_{k}\left\|X_{k:}\right\|^{2}=\|X\|_{\mathrm{F}}^{2}$.

Remark 14.6 (pointed out by Ziwei Ji) Alternatively, we can use the Lipschitz-convex concentration bound for bounded random variables, and get a variance proxy of roughly $\|X\|_{2}$. Plugging this into the full peeling proof, we get an interesting bound $B^{L}\left(\|X\|_{\mathrm{F}}+\|X\|_{2} \sqrt{128 L \ln (2)}\right)$, thus dimension and depth don't appear together.

Proof of +Theorem 14.2 ((Theorem 1, Golowich, Rakhlin, and Shamir 2018)). For convenience, let $X_{i}$ denote the output of layer $i$, meaning
$$
X_{0}=X \quad \text { and } \quad X_{i}:=\sigma_{i}\left(X_{i-1} W_{i}^{\top}\right) .
$$
Let $t>0$ be a free parameter and let $w$ denote all parameters across all layers; the bulk of the proof will show (by induction on layers) that
$$
\mathbb{E} \sup _{w} \exp \left(t\left\|\epsilon^{\top} X_{i}\right\|\right) \leq \mathbb{E} 2^{i} \exp \left(t B^{i}\left\|\epsilon^{\top} X_{0}\right\|\right) .
$$
To see how to complete the proof from here, note by the earlier "base case lemma" (setting
$\mu:=\mathbb{E}\left\|X_{0}^{\top} \epsilon\right\|$ for convenience) and Jensen's inequality that
$$
\begin{aligned}
\operatorname{URad}\left(\mathcal{F}_{\mid S}\right) & =\mathbb{E} \sup _{w} \epsilon^{\top} X_{L}=\mathbb{E} \frac{1}{t} \ln \sup _{w} \exp \left(t \epsilon^{\top} X_{L}\right) \\
& \leq \frac{1}{t} \ln \mathbb{E} \sup _{w} \exp \left(t\left|\epsilon^{\top} X_{L}\right|\right) \leq \frac{1}{t} \ln \mathbb{E} 2^{L} \exp \left(t B^{L}\left\|\epsilon^{\top} X_{0}\right\|\right) \\
& \leq \frac{1}{t} \ln \mathbb{E} 2^{L} \exp \left(t B^{L}\left(\left\|\epsilon^{\top} X_{0}\right\|-\mu+\mu\right)\right) \\
& \leq \frac{1}{t} \ln \left[2^{L} \exp \left(t^{2} B^{2 L}\|X\|_{\mathrm{F}}^{2} / 2+t B^{L} \mu\right)\right] \\
& \leq \frac{L \ln 2}{t}+\frac{t B^{2 L}\|X\|_{\mathrm{F}}^{2}}{2}+B^{L}\|X\|_{\mathrm{F}},
\end{aligned}
$$
whereby the final bound follows with the minimizing choice
$$
t:=\sqrt{\frac{2 L \ln (2)}{B^{2 L}\|X\|_{\mathrm{F}}^{2}}} \Longrightarrow \operatorname{URad}\left(\mathcal{F}_{\mid S}\right) \leq \sqrt{2 \ln (2) L B^{2 L}\|X\|_{\mathrm{F}}^{2}}+B^{L}\|X\|_{\mathrm{F}} .
$$
The main inequality is now proved via induction.
For convenience, define $\sigma:=\sigma_{i}$ and $Y:=X_{i-1}$ and $V:=W_{i}$ and $\tilde{V}$ has $\ell_{2}$-normalized rows. By positive homogeneity and definition,
$$
\begin{aligned}
\sup _{w}\left\|\epsilon^{\top} X_{i}\right\|^{2} & =\sup _{w} \sum_{j}\left(\epsilon^{\top} \sigma\left(Y V^{\top}\right)_{: j}\right)^{2} \\
& =\sup _{w} \sum_{j}\left(\epsilon^{\top} \sigma\left(Y V_{j:}^{\top}\right)\right)^{2} \\
& =\sup _{w} \sum_{j}\left(\epsilon^{\top} \sigma\left(\left\|V_{j:}\right\| Y \tilde{V}_{j:}^{\top}\right)\right)^{2} \\
& =\sup _{w} \sum_{j}\left\|V_{j:}\right\|^{2}\left(\epsilon^{\top} \sigma\left(Y \tilde{V}_{j:}^{\top}\right)\right)^{2} .
\end{aligned}
$$
The maximum over row norms is attained by placing all mass on a single row; thus, letting $u$ denote an arbitrary unit norm (column) vector, and finally applying the peeling lemma, and re-introducing the dropped terms, and closing with the IH,
$$
\begin{aligned}
\underset{\epsilon}{\mathbb{E}} \exp \left(t \sqrt{\sup _{w}\left\|\epsilon^{\top} X_{i}\right\|^{2}}\right) & =\underset{\epsilon}{\mathbb{E}} \exp \left(t \sqrt{\sup _{w, u} B^{2}\left(\epsilon^{\top} \sigma(Y u)\right)^{2}}\right) \\
& =\underset{\epsilon}{\mathbb{E}} \sup _{w, u} \exp \left(t B\left|\epsilon^{\top} \sigma(Y u)\right|\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} \sup _{w, u} \exp \left(t B \epsilon^{\top} \sigma(Y u)\right)+\exp \left(-t B \epsilon^{\top} \sigma(Y u)\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} \sup _{w, u} \exp \left(t B \epsilon^{\top} \sigma(Y u)\right)+\underset{\epsilon}{\mathbb{E}} \sup _{w, u} \exp \left(-t B \epsilon^{\top} \sigma(Y u)\right) \\
& =\underset{\epsilon}{\mathbb{E}} 2 \sup _{w, u} \exp \left(t B \epsilon^{\top} \sigma(Y u)\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} 2 \sup _{w, u} \exp \left(t B \epsilon^{\top} Y u\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} 2 \sup _{w} \exp \left(t B\left\|\epsilon^{\top} Y\right\|_{2}\right) \\
& \leq \underset{\epsilon}{\mathbb{E}} 2^{i} \sup _{w} \exp \left(t B^{i}\left\|\epsilon^{\top} X_{0}\right\|_{2}\right) .
\end{aligned}
$$

\section*{15 Covering numbers}
\begin{itemize}
\item[-] Covering numbers are another way to do generalization. Covering numbers and Rademacher complexities are in some usual settings nearly tight with each other, though in these lectures we will only produce a way to upper bound Rademacher complexity with covering numbers.
\item[-] Covering numbers are a classical concept. The idea is we discretize or cover the function class with some finite collection of representative elements; in this way, it's tight to the "totally bounded" definition of compact set. Their first use in a statistical context is due to (Kolmogorov and Tikhomirov 1959).
\item[-] [ mjt®: i should discuss relating it to uniform convergence via rademacher, and how we have two ways, and neither is really tight, need chaining, and pointer to vershynin maybe.]
\end{itemize}

Definition 15.1 Given a set $U$, scale $\epsilon$, norm $\|\cdot\|, V \subseteq U$ is a (proper) cover when
$$
\sup _{a \in U} \inf _{b \in V}\|a-b\| \leq \epsilon .
$$
Let $\mathcal{N}(U, \epsilon,\|\cdot\|)$ denote the covering number: the minimum cardinality (proper) cover.
Remark 15.1 "Improper" covers drop the requirement $V \subseteq U$. (We'll come back to this.)
Most treatments define special norms with normalization $1 / n$ baked in; we'll use unnormalized Rademacher complexity and covering numbers.

Although the definition can handle directly covering functions $\mathcal{F}$, we get nice bounds by covering $\mathcal{F}_{\mid S}$, and conceptually it also becomes easier, just a vector (or matrix) covering problem with vector (and matrix) norms.

\subsection*{15.1 Basic Rademacher-covering relationship}

Theorem 15.1 Given $U \subseteq \mathbb{R}^{n}$,
$$
\operatorname{URad}(U) \leq \inf _{\alpha>0}\left(\alpha \sqrt{n}+\left(\sup _{a \in U}\|a\|_{2}\right) \sqrt{2 \ln \mathcal{N}\left(U, \alpha,\|\cdot\|_{2}\right)}\right) .
$$

Remark $15.2\|\cdot\|_{2}$ comes from applying Massart. It's unclear how to handle other norms without some technical slop.

Proof. Let $\alpha>0$ be arbitrary, and suppose $\mathcal{N}\left(U, \alpha,\|\cdot\|_{2}\right)<\infty$ (otherwise bound holds trivially).

Let $V$ denote a minimal cover, and $V(a)$ its closest element to $a \in U$. Then
$$
\begin{aligned}
\operatorname{URad}(U) & =\mathbb{E} \sup _{a \in U}\langle\epsilon, a\rangle \\
& =\mathbb{E} \sup _{a \in U}\langle\epsilon, a-V(a)+V(a)\rangle \\
& =\mathbb{E} \sup _{a \in U}(\langle\epsilon, V(a)\rangle+\langle\epsilon, a-V(a)\rangle) \\
& \leq \mathbb{E} \sup _{a \in U}(\langle\epsilon, V(a)\rangle+\|\epsilon\| \cdot\|a-V(a)\|) \\
& \leq \operatorname{URad}(V)+\alpha \sqrt{n} \\
& \leq \sup _{b \in V}\left(\|b\|_{2}\right) \sqrt{2 \ln |V|}+\alpha \sqrt{n} \\
& \leq \sup _{a \in U}\left(\|a\|_{2}\right) \sqrt{2 \ln |V|}+\alpha \sqrt{n},
\end{aligned}
$$
and the bound follows since $\alpha>0$ was arbitrary.
Remark 15.3 The same proof handles improper covers with minor adjustment: for every $b \in V$, there must be $U(b) \in U$ with $\|b-U(v)\| \leq \alpha$ (otherwise, $b$ can be moved closer to $U$ ), thus
$$
\sup _{b \in V}\|b\|_{2} \leq \sup _{b \in V}\|b-U(b)\|_{2}+\|U(b)\|_{2} \leq \alpha+\sup _{a \in U}\|a\|_{2} .
$$
To handle other norms, superficially we need two adjustments: Cauchy-Schwarz can be replaced with Hölder, but it's unclear how to replace Massart without slop relating different norms.

\subsection*{15.2 Second Rademacher-covering relationship: Dudley's entropy integral}

There is a classical proof that says that covering numbers and Rademacher complexities are roughly the same; the upper bound uses the Dudley entropy integral, and the lower bound uses a "Sudakov lower bound" which we will not include here.
[ mjt : crappy commment, needs to be improved.]
\begin{itemize}
\item[-] The Dudley entropy integral works at multiple scales.
\begin{itemize}
\item[-] Suppose we have covers $\left(V_{N}, V_{N-1}, \ldots\right)$ at scales $\left(\alpha_{N}, \alpha_{N} / 2, \alpha_{N} / 4, \ldots\right)$.
\item[-] Given $a \in U$, choosing $V_{i}(a):=\arg \min _{b \in V_{i}}\|a-b\|$,
$$
a=\left(a-V_{N}(a)\right)+\left(V_{N}(a)-V_{N-1}(a)\right)+\left(V_{N-1}(a)-V_{N-2}(a)\right)+\cdots .
$$
We are thus rewriting $a$ as a sequence of increments at different scales.
\item[-] One way to think of it is as writing a number as its binary expansion
$$
x=\left(0 . b_{1} b_{2} b_{3} \ldots\right)=\sum_{i \geq 1} \frac{\left(b_{i} \cdot b_{i+1} \ldots\right)-\left(0 . b_{i+1} \ldots\right)}{2^{i}}=\sum_{i \geq 1} \frac{b_{i}}{2^{i}} .
$$
In the Dudley entropy integral, we are covering these increments $b_{i}$, rather than the number $x$ directly.
\end{itemize}
\end{itemize}
\begin{itemize}
\item[-] One can cover increments via covering numbers for the base set, and that is why these basic covering numbers appear in the Dudley entropy integral. But internally, the argument really is about these increments.
\end{itemize}
[ mjt ® : Seems this works with improper covers. I should check carefully and include it in the statement or a remark.]
[ mjt ®: citation for dudley? to dudley lol?]
Theorem 15.2 (Dudley) Let $U \subseteq[-1,+1]^{n}$ be given with $0 \in U$.
$$
\begin{aligned}
\operatorname{URad}(U) & \leq \inf _{N \in \mathbb{Z}_{\geq 1}}\left(n \cdot 2^{-N+1}+6 \sqrt{n} \sum_{i=1}^{N-1} 2^{-i} \sqrt{\ln \mathcal{N}\left(U, 2^{-i} \sqrt{n},\|\cdot\|_{2}\right.}\right) \\
& \leq \inf _{\alpha>0}\left(4 \alpha \sqrt{n}+12 \int_{\alpha}^{\sqrt{n} / 2} \sqrt{\ln \mathcal{N}\left(U, \beta,\|\cdot\|_{2}\right.} \mathrm{d} \beta\right) .
\end{aligned}
$$

Proof. We'll do the discrete sum first. The integral follows by relating an integral to its Riemann sum.
\begin{itemize}
\item[-] Let $N \geq 1$ be arbitrary.
\item[-] For $i \in\{1, \ldots, N\}$, define scales $\alpha_{i}:=\sqrt{n} 2^{1-i}$.
\item[-] Define cover $V_{1}:=\{0\}$; since $U \subseteq[-1,+1]^{n}$, this is a minimal cover at scale $\sqrt{n}=\alpha_{1}$.
\item[-] Let $V_{i}$ for $i \in\{2, \ldots, N\}$ denote any minimal cover at scale $\alpha_{i}$, meaning $\left|V_{i}\right|=\mathcal{N}\left(U, \alpha_{i},\|\cdot\|_{2}\right)$. Since $U \ni a=\left(a-V_{N}(a)\right)+\sum_{i=1}^{N-1}\left(V_{i+1}(a)-V_{i}(a)\right)+V_{1}(a)$,
$$
\begin{aligned}
& \operatorname{URad}(U) \\
& =\mathbb{E} \sup _{a \in U}\langle\epsilon, a\rangle \\
& =\mathbb{E} \sup _{a \in U}\left(\left\langle\epsilon, a-V_{N}(a)\right\rangle+\sum_{i=1}^{N-1}\left\langle\epsilon, V_{i+1}(a)-V_{i}(a)\right\rangle+\left\langle\epsilon, V_{1}(a)\right\rangle\right) \\
& \leq \mathbb{E} \sup _{a \in U}\left\langle\epsilon, a-V_{N}(a)\right\rangle \\
& \quad+\sum_{i=1}^{N-1} \mathbb{E} \sup _{a \in U}\left\langle\epsilon, V_{i+1}-V_{i}(a)\right\rangle \\
& \quad+\mathbb{E} \sup _{a \in U}\left\langle\epsilon, V_{1}(a)\right\rangle .
\end{aligned}
$$
\end{itemize}
Let's now control these terms separately.
The first and last terms are easy:
$$
\begin{aligned}
\mathbb{E} \sup _{a \in U} \epsilon V_{1}(a) & =\mathbb{E}\langle\epsilon, 0\rangle=0, \\
\mathbb{E} \sup _{a \in U}\left\langle\epsilon, a-V_{N}(a)\right\rangle & \leq \mathbb{E} \sup _{a \in U}\|\epsilon\|\left\|a-V_{N}(a)\right\| \leq \sqrt{n} \alpha_{N}=n 2^{1-N} .
\end{aligned}
$$
For the middle term, define increment class $W_{i}:=\left\{V_{i+1}(a)-V_{i}(a): a \in U\right\}$, whereby
$$
\begin{aligned}
\left|W_{i}\right| \leq\left|V_{i+1}\right| \cdot\left|V_{i}\right| \leq\left|V_{i+1}\right|^{2} & \text {, and } \\
\mathbb{E} & \sup _{a \in U}\left\langle\epsilon, V_{i+1}(a)-V_{i}(a)\right\rangle=\operatorname{URad}\left(W_{i}\right) \\
& \leq\left(\sup _{w \in W_{i}}\|w\|_{2}\right) \sqrt{2 \ln \left|W_{i}\right|} \leq\left(\sup _{w \in W_{i}}\|w\|_{2}\right) \sqrt{4 \ln \left|V_{i+1}\right|}, \\
\sup _{w \in W_{i}}\|w\| & \leq \sup _{a \in U}\left\|V_{i+1}\right\|+\left\|a-V_{i}(a)\right\| \leq \alpha_{i+1}+\alpha_{i}=3 \alpha_{i+1} .
\end{aligned}
$$
Combining these bounds,
$$
\operatorname{URad}(U) \leq n 2^{1-N}+0+\sum_{i=1}^{N} 6 \sqrt{n} 2^{-i} \sqrt{\ln \mathcal{N}\left(U, 2^{-i} \sqrt{n},\|\cdot\|_{2}\right.} .
$$
$N \geq 1$ was arbitrary, so applying $\inf _{N \geq 1}$ gives the first bound.
Since $\ln \mathcal{N}\left(U, \beta,\|\cdot\|_{2}\right)$ is nonincreasing in $\beta$, the integral upper bounds the Riemann sum:
$$
\begin{aligned}
\operatorname{URad}(U) & \leq n 2^{1-N}+6 \sum_{i=1}^{N-1} \alpha_{i+1} \sqrt{\ln \mathcal{N}\left(U, \alpha_{i+1},\|\cdot\|\right)} \\
& \left.=n 2^{1-N}+12 \sum_{i=1}^{N-1}\left(\alpha_{i+1}-\alpha_{i+2}\right) \sqrt{\ln \mathcal{N}\left(U, \alpha_{i+1},\|\cdot\|\right.}\right) \\
& \leq \sqrt{n} \alpha_{N}+12 \int_{\alpha_{N+1}}^{\alpha_{2}} \sqrt{\ln \mathcal{N}\left(U, \alpha_{i+1},\|\cdot\|\right.} \mathrm{d} \beta .
\end{aligned}
$$
To finish, pick $\alpha>0$ and $N$ with
$$
\alpha_{N+1} \geq \alpha>\alpha_{N+2}=\frac{\alpha_{N+1}}{2}=\frac{\alpha_{N+2}}{4},
$$
whereby
$$
\begin{aligned}
\operatorname{URad}(U) & \leq \sqrt{n} \alpha_{N}+12 \int_{\alpha_{N+1}}^{\alpha_{2}} \sqrt{\ln \mathcal{N}\left(U, \alpha_{i+1},\|\cdot\|\right)} \mathrm{d} \beta \\
& \leq 4 \sqrt{n} \alpha+12 \int_{\alpha}^{\sqrt{n} / 2} \sqrt{\ln \mathcal{N}\left(U, \alpha_{i+1},\|\cdot\|\right)} \mathrm{d} \beta .
\end{aligned}
$$

Remark 15.4 Tightness of Dudley: Sudakov's lower bound says there exists a universal $C$ with
$$
\operatorname{URad}(U) \geq \frac{c}{\ln (n)} \sup _{\alpha>0} \alpha \sqrt{\ln \mathcal{N}(U, \alpha,\|\cdot\|)},
$$
which implies $\operatorname{URad}(U)=\widetilde{\Theta}$ (Dudley entropy integral). [ mjt : needs references, detail, explanation.]

Taking the notion of increments to heart and generalizing the proof gives the concept of chaining. One key question there is tightening the relationship with Rademacher complexity (shrinking constants and log factors in the above bound).

Another term for covering is "metric entropy."
Recall once again that we drop the normalization $1 / n$ from URad and the choice of norm when covering.

\section*{16 Two deep network covering number bounds}

We will give two generalization bounds.
\begin{itemize}
\item[-] The first will be for arbitrary Lipschitz functions, and will be horifically loose (exponential in dimension).
\item[-] The second will be, afaik, the tightest known bound for ReLU networks.
\end{itemize}

\subsection*{16.1 First covering number bound: Lipschitz functions}

This bound is intended as a point of contrast with our deep network generalization bounds.
Theorem 16.1 Let data $S=\left(x_{1}, \ldots, x_{n}\right)$ be given with $R:=\max _{i, j}\left\|x_{i}-x_{j}\right\|_{\infty}$. Let $\mathcal{F}$ denote all $\rho$-Lipschitz functions from $[-R,+R]^{d} \rightarrow[-B,+B]$ (where Lipschitz is measured wrt $\|\cdot\|_{\infty}$ ). Then the improper covering number $\widetilde{\mathcal{N}}$ satisfies
$$
\ln \widetilde{\mathcal{N}}\left(\mathcal{F}, \epsilon,\|\cdot\|_{\mathrm{u}}\right) \leq \max \left\{0,\left\lceil\frac{4 \rho(R+\epsilon)}{\epsilon}\right\rceil^{d} \ln \left\lceil\frac{2 B}{\epsilon}\right\rceil\right\} .
$$

Remark 16.1 Exponential in dimension!
Revisiting the "point of contrast" comment above, our deep network generalization bounds are polynomial and not exponential in dimension; consequently, we really are doing much better than simply treating the networks as arbitrary Lipschitz functions.

Proof.
\begin{itemize}
\item[-] Suppose $B>\epsilon$, otherwise can use the trivial cover $\{x \mapsto 0\}$.
\item[-] Subdivide $[-R-\epsilon,+R+\epsilon]^{d}$ into $\left(\frac{4(R+\epsilon) \rho}{\epsilon}\right)^{d}$ cubes of side length $\frac{\epsilon}{2 \rho}$; call this $U$.
\item[-] Subdivide $[-B,+B]$ into intervals of length $\epsilon$, thus $2 B / \epsilon$ elements; call this $V$.
\item[-] Our candidate cover $\mathcal{G}$ is the set of all piecewise constant maps from $[-R-\epsilon,+R+\epsilon]^{d}$ to $[-B,+B]$ discretized according to $U$ and $V$, meaning
$$
|\mathcal{G}| \leq\left\lceil\frac{2 B}{\epsilon}\right\rceil^{\left\lceil\frac{4(R+\epsilon) \rho}{\epsilon}\right\rceil^{d}} .
$$
\end{itemize}
To show this is an improper cover, given $f \in \mathcal{F}$, choose $g \in \mathcal{G}$ by proceeding over each $C \in U$, and assigning $g_{\mid C} \in V$ to be the closest element to $f\left(x_{C}\right)$, where $x_{C}$ is the midpoint of $C$. Then
$$
\begin{aligned}
\|f-g\|_{\mathrm{u}} & =\sup _{C \in U} \sup _{x \in C}|f(x)-g(x)| \\
& \leq \sup _{C \in U} \sup _{x \in C}\left(\left|f(x)-f\left(x_{C}\right)\right|+\left|f\left(x_{C}\right)-g(x)\right|\right) \\
& \leq \sup _{C \in U} \sup _{x \in C}\left(\rho\left\|x-x_{C}\right\|_{\infty}+\frac{\epsilon}{2}\right) \\
& \leq \sup _{C \in U} \sup _{x \in C}\left(\rho(\epsilon /(4 \rho))+\frac{\epsilon}{2}\right) \leq \epsilon
\end{aligned}
$$
[ mjt \%: hmm the proof used uniform norm... is it defined?]

\section*{16.2 "Spectrally-normalized" covering number bound}

Theorem 16.2 (P. Bartlett, Foster, and Telgarsky (2017)) Fix multivariate activations $\left(\sigma_{i}\right)_{i=1}^{L}$ with $\|\sigma\|_{\text {Lip }}=: \rho_{i}$ and $\sigma_{i}(0)=0$, and data $X \in \mathbb{R}^{n \times d}$, and define
$$
\mathcal{F}_{n}:=\left\{\sigma_{L}\left(W_{L} \sigma_{L-1} \cdots \sigma_{1}\left(W_{1} X^{\top}\right) \cdots\right):\left\|W_{i}^{\top}\right\|_{2} \leq s_{i},\left\|W_{i}^{\top}\right\|_{2,1} \leq b_{i}\right\},
$$
and all matrix dimensions are at most $m$. Then
$$
\ln \mathcal{N}\left(\mathcal{F}_{n}, \epsilon,\|\cdot\|_{\mathrm{F}}\right) \leq \frac{\|X\|_{\mathrm{F}}^{2} \prod_{j=1}^{L} \rho_{j}^{2} s_{j}^{2}}{\epsilon^{2}}\left(\sum_{i=1}^{L}\left(\frac{b_{i}}{s_{i}}\right)^{2 / 3}\right)^{3} \ln \left(2 m^{2}\right) .
$$

Remark 16.2 Applying Dudley,
$$
\operatorname{URad}\left(\mathcal{F}_{n}\right)=\widetilde{\mathcal{O}}\left(\|X\|_{\mathrm{F}}\left[\prod_{j=1}^{L} \rho_{j} s_{j}\right] \cdot\left[\sum_{i=1}^{L}\left(\frac{b_{i}}{s_{i}}\right)^{2 / 3}\right]^{3 / 2}\right) .
$$
[ mjt \%: that's annoying and should be included/performed rigorously.]
Proof uses $\left\|\sigma(M)-\sigma\left(M^{\prime}\right)\right\|_{\mathrm{F}} \leq\|\sigma\|_{\text {Lip }} \cdot\left\|M-M^{\prime}\right\|_{\mathrm{F}}$; in particular, it allows multi-variate gates like max-pooling! See (P. Bartlett, Foster, and Telgarsky 2017) for $\left\|\sigma_{i}\right\|_{\text {Lip }}$ estimates.

This proof can be adjusted to handle "distance to initialization"; see (P. Bartlett, Foster, and Telgarsky 2017) and the notion "reference matrices."

Let's compare to our best "layer peeling" proof from before, which had $\prod_{i}\left\|W_{i}\right\|_{\mathrm{F}} \lesssim$ $m^{L / 2} \prod_{i}\left\|W_{i}\right\|_{2}$. That proof assumed $\rho_{i}=1$, so the comparison boils down to
$$
m^{L / 2}\left(\prod_{i}\left\|W_{i}\right\|_{2}\right) \quad \text { vs. } \quad\left[\sum_{i}\left(\frac{\left\|W_{i}^{\mathrm{T}}\right\|_{2,1}^{2 / 3}}{\left\|W_{i}\right\|_{2}^{2 / 3}}\right)\right]^{3 / 2}\left(\prod_{i}\left\|W_{i}\right\|_{2}\right),
$$
where $L \leq \sum_{i}\left(\frac{\left\|W_{i}^{\mathrm{T}}\right\|_{2,1}^{2 / 3}}{\left\|W_{i}\right\|_{2}^{2 / 3}}\right) \leq L m^{2 / 3}$. So the bound is better but still leaves a lot to be desired, and is loose in practice.

It is not clear how to prove exactly this bound with Rademacher peeling, which is a little eerie (independent of whether this bound is good or not).

The proof, as with Rademacher peeling proofs, is an induction on layers, similarly one which does not "coordinate" the behavior of the layers; this is one source of looseness.

Remark 16.3 (practical regularization schemes) This bound suggests regularization based primarily on the Lipschitz constant of the network; similar ideas appeared in parallel applied work, both for classification problems (Cisse et al. 2017), and for GANs (Arjovsky, Chintala, and Bottou 2017).

Remark 16.4 (another proof) For an alternate proof a similar fact (albeit requiring univariate gates), see (Neyshabur, Bhojanapalli, and Srebro 2018).

The first step of the proof is a covering number for individual layers.
Lemma 16.1
$$
\ln \mathcal{N}\left(\left\{W X^{\top}: X \in \mathbb{R}^{m \times d},\left\|W^{\top}\right\|_{2,1} \leq b\right\}, \epsilon,\|\cdot\|_{\mathrm{F}}\right) \leq\left\lceil\frac{\|X\|_{\mathrm{F}}^{2} b^{2}}{\epsilon^{2}}\right\rceil \ln (2 d m) .
$$

Proof. Let $W \in \mathbb{R}^{m \times d}$ be given with $\left\|W^{\mathrm{T}}\right\|_{2,1} \leq r$. Define $s_{i j}:=W_{i j} /\left|W_{i j}\right|$, and note
$$
W X^{\top}=\sum_{i, j} \mathbf{e}_{i} \mathbf{e}_{i}^{\top} W \mathbf{e}_{j} \mathbf{e}_{j}^{\top} X^{\top}=\sum_{i, j} \mathbf{e}_{i} W_{i j}\left(X \mathbf{e}_{j}\right)^{\top}=\sum_{i, j} \underbrace{\frac{\left|W_{i j}\right|\left\|X \mathbf{e}_{j}\right\|_{2}}{r\|X\|_{\mathrm{F}}}}_{=: q_{i j}} \underbrace{\frac{r\|X\|_{\mathrm{F}} s_{i j} \mathbf{e}_{i}\left(X \mathbf{e}_{j}\right)^{\top}}{\left\|X \mathbf{e}_{j}\right\|}}_{=: U_{i j}} .
$$
Note by Cauchy-Schwarz that
$$
\sum_{i, j} q_{i j} \leq \frac{1}{r\|X\|_{\mathrm{F}}} \sum_{i} \sqrt{\sum_{j} W_{i j}^{2}}\|X\|_{\mathrm{F}}=\frac{\left\|W^{\mathrm{T}}\right\|_{2,1}\|X\|_{\mathrm{F}}}{r\|X\|_{\mathrm{F}}} \leq 1,
$$
potentially with strict inequality, thus $q$ is not a probability vector, which we will want later. To remedy this, construct probability vector $p$ from $q$ by adding in, with equal weight, some $U_{i j}$ and its negation, so that the above summation form of $W X^{\top}$ goes through equally with $p$ as with $q$. Now define IID random variables $\left(V_{1}, \ldots, V_{k}\right)$, where
$$
\begin{aligned}
\operatorname{Pr}\left[V_{l}=U_{i j}\right] & =p_{i j}, \\
\mathbb{E} V_{l} & =\sum_{i, j} p_{i j} U_{i j}=\sum_{i, j} q_{i j} U_{i j}=W X^{\top}, \\
\left\|U_{i j}\right\| & =\left\|\frac{s_{i j} \mathbf{e}_{i}\left(X \mathbf{e}_{j}\right)}{\left\|X \mathbf{e}_{j}\right\|_{2}}\right\|_{\mathrm{F}} \cdot r\|X\|_{\mathrm{F}}=\left|s_{i j}\right| \cdot\left\|\mathbf{e}_{i}\right\|_{2} \cdot\left\|\frac{X \mathbf{e}_{j}}{\left\|X \mathbf{e}_{j}\right\|_{2}}\right\|_{2} \cdot r\|X\|_{\mathrm{F}}=r\|X\|_{\mathrm{F}}, \\
\mathbb{E}\left\|V_{l}\right\|^{2} & =\sum_{i, j} p_{i j}\left\|U_{i j}\right\|^{2} \leq \sum_{i j} p_{i j} r^{2}\|X\|_{\mathrm{F}}^{2}=r^{2}\|X\|_{\mathrm{F}}^{2} .
\end{aligned}
$$
By +Lemma 3.1 (Maurey (Pisier 1980)), there exist $\left(\hat{V}_{1}, \ldots, \hat{V}_{k}\right) \in S^{k}$ with
$$
\left\|W X^{\top}-\frac{1}{k} \sum_{l} \hat{V}_{l}\right\|^{2} \leq \mathbb{E}\left\|\mathbb{E} V_{1}-\frac{1}{k} \sum_{l} V_{l}\right\|^{2} \leq \frac{1}{k} \mathbb{E}\left\|V_{1}\right\|^{2} \leq \frac{r^{2}\|X\|_{\mathrm{F}}^{2}}{k} .
$$
Furthermore, the matrices $\hat{V}_{l}$ have the form
$$
\frac{1}{k} \sum_{l} \hat{V}_{l}=\frac{1}{k} \sum_{l} \frac{s_{l} \mathbf{e}_{i_{l}}\left(X \mathbf{e}_{j_{l}}\right)^{\top}}{\left\|X \mathbf{e}_{j_{l}}\right\|}=\left[\frac{1}{k} \sum_{l} \frac{s_{l} \mathbf{e}_{i_{l}} \mathbf{e}_{j_{l}}^{\top}}{\left\|X \mathbf{e}_{j_{l}}\right\|}\right] X^{\top} ;
$$
by this form, there are at most $(2 n d)^{k}$ choices for $\left(\hat{V}_{1}, \ldots, \hat{V}_{k}\right)$.
Lemma 16.2 Let $\mathcal{F}_{n}$ be the same image vectors as in the theorem, and let per-layer tolerances $\left(\epsilon_{1}, \ldots, \epsilon_{L}\right)$ be given. then
$$
\ln \mathcal{N}\left(\mathcal{F}_{n}, \sum_{j=1}^{L} \rho_{j} \epsilon_{j} \prod_{k=j+1}^{L} \rho_{k} s_{k},\|\cdot\|_{\mathrm{F}}\right) \leq \sum_{i=1}^{L}\left\lceil\frac{\|X\|_{\mathrm{F}}^{2} b_{i}^{2} \prod_{j<i} \rho_{j}^{2} s_{j}^{2}}{\epsilon_{i}^{2}}\right\rceil \ln \left(2 m^{2}\right) .
$$

Proof. Let $X_{i}$ denote the output of layer $i$ of the network, using weights $\left(W_{i}, \ldots, W_{1}\right)$, meaning
$$
X_{0}:=X \quad \text { and } \quad X_{i}:=\sigma_{i}\left(X_{i-1} W_{i}^{\mathrm{T}}\right) .
$$
The proof recursively constructs cover elements $\hat{X}_{i}$ and weights $\hat{W}_{i}$ for each layer with the following basic properties.
\begin{itemize}
\item[-] Define $\hat{X}_{0}:=X_{0}$, and $\hat{X}_{i}:=\Pi_{B_{i}} \sigma_{i}\left(\hat{X}_{i-1} \hat{W}_{i}^{\mathrm{T}}\right)$, where $B_{i}$ is the Frobenius-norm ball of radius $\|X\|_{\mathrm{F}} \prod_{j<i} \rho_{j} s_{j}$.
\item[-] Due to the projection $\Pi_{B_{i}},\left\|\hat{X}_{i}\right\|_{\mathrm{F}} \leq\|X\|_{\mathrm{F}} \prod_{j \leq i} \rho_{j} s_{j}$. Similarly, using $\rho_{i}(0)=0,\left\|X_{i}\right\|_{\mathrm{F}} \leq$ $\|X\|_{\mathrm{F}} \prod_{j<i} \rho_{j} s_{j}$.
\item[-] Given $\hat{X}_{i-1}$, choose $\hat{W}_{i}$ via +Lemma 16.1 so that $\left\|\hat{X}_{i-1} W_{i}^{\top}-\hat{X}_{i-1} \hat{W}_{i}^{\top}\right\|_{\mathrm{F}} \leq \epsilon_{i}$, whereby the corresponding covering number $\mathcal{N}_{i}$ for this layer satisfies
$$
\ln \mathcal{N}_{i} \leq\left\lceil\frac{\left\|\hat{X}_{i-1}\right\|_{\mathrm{F}}^{2} b_{i}^{2}}{\epsilon_{i}^{2}}\right\rceil \ln \left(2 m^{2}\right) \leq\left\lceil\frac{\|X\|_{\mathrm{F}}^{2} b_{i}^{2} \prod_{j<i} \rho_{j}^{2} s_{j}^{2}}{\epsilon_{i}^{2}}\right\rceil \ln \left(2 m^{2}\right) .
$$
\item[-] Since each cover element $\hat{X}_{i}$ depends on the full tuple $\left(\hat{W}_{i}, \ldots, \hat{W}_{1}\right)$, the final cover is the product of the individual covers (and not their union), and the final cover log cardinality is upper bounded by
$$
\ln \prod_{i=1}^{L} \mathcal{N}_{i} \leq \sum_{i=1}^{L}\left\lceil\frac{\|X\|_{\mathrm{F}}^{2} b_{i}^{2} \prod_{j<i} \rho_{j}^{2} s_{j}^{2}}{\epsilon_{i}^{2}}\right\rceil \ln \left(2 m^{2}\right) .
$$
\end{itemize}
It remains to prove, by induction, an error guarantee
$$
\left\|X_{i}-\hat{X}_{i}\right\|_{\mathrm{F}} \leq \sum_{j=1}^{i} \rho_{j} \epsilon_{j} \prod_{k=j+1}^{i} \rho_{k} s_{k} .
$$
The base case $\left\|X_{0}-\hat{X}_{0}\right\|_{\mathrm{F}}=0=\epsilon_{0}$ holds directly. For the inductive step, by the above ingredients and the triangle inequality,
$$
\begin{aligned}
\left\|X_{i}-\hat{X}_{i}\right\|_{\mathrm{F}} & \leq \rho_{i}\left\|X_{i-1} W_{i}^{\top}-\hat{X}_{i-1} \hat{W}_{i}^{\top}\right\|_{\mathrm{F}} \\
& \leq \rho_{i}\left\|X_{i-1} W_{i}^{\top}-\hat{X}_{i-1} W_{i}^{\top}\right\|_{\mathrm{F}}+\rho_{i}\left\|\hat{X}_{i-1} W_{i}^{\top}-\hat{X}_{i-1} \hat{W}_{i}^{\top}\right\|_{\mathrm{F}} \\
& \leq \rho_{i} s_{i}\left\|X_{i-1}-\hat{X}_{i-1}\right\|_{\mathrm{F}}+\rho_{i} \epsilon_{i} \\
& \leq \rho_{i} s_{i}\left[\sum_{j=1}^{i-1} \rho_{j} \epsilon_{j} \prod_{k=j+1}^{i-1} \rho_{k} s_{k}\right]+\rho_{i} \epsilon_{i} \\
& =\left[\sum_{j=1}^{i-1} \rho_{j} \epsilon_{j} \prod_{k=j+1}^{i} \rho_{k} s_{k}\right]+\rho_{i} \epsilon_{i} \\
& =\sum_{j=1}^{i} \rho_{j} \epsilon_{j} \prod_{k=j+1}^{i} \rho_{k} s_{k} .
\end{aligned}
$$

Proof of +Theorem 16.2 (P. Bartlett, Foster, and Telgarsky (2017)). By solving a

Lagrangian (minimize cover size subject to total error $\leq \epsilon$ ), choose
$$
\epsilon_{i}:=\frac{\alpha_{i} \epsilon}{\rho_{i} \prod_{j>i} \rho_{j} s_{j}}, \quad \alpha_{i}:=\frac{1}{\beta}\left(\frac{b_{i}}{s_{i}}\right)^{2 / 3}, \quad \beta:=\sum_{i=1}^{L}\left(\frac{b_{i}}{s_{i}}\right)^{2 / 3} .
$$
Invoking the induction lemma with these choices, the resulting cover error is
$$
\sum_{i=1}^{L} \epsilon_{i} \rho_{i} \prod_{j>i} \rho_{j} s_{j}=\epsilon \sum_{j=1}^{L} \alpha_{i}=\epsilon .
$$
and the main term of the cardinality (ignoring $\ln \left(2 m^{2}\right)$ ) satisfies
$$
\begin{aligned}
& \sum_{i=1}^{L} \frac{\|X\|_{\mathrm{F}}^{2} b_{i}^{2} \prod_{j<i} \rho_{j}^{2} s_{j}^{2}}{\epsilon_{i}^{2}}=\frac{\|X\|_{\mathrm{F}}^{2}}{\epsilon^{2}} \sum_{i=1}^{L} \frac{b_{i}^{2} \prod_{j=1}^{L} \rho_{j}^{2} s_{j}^{2}}{\alpha_{i}^{2} s_{i}^{2}} \\
& =\frac{\|X\|_{\mathrm{F}}^{2} \prod_{j=1}^{L} \rho_{j}^{2} s_{j}^{2}}{\epsilon^{2}} \sum_{i=1}^{L} \frac{\beta^{2} b_{i}^{2 / 3}}{s_{i}^{2 / 3}}=\frac{\|X\|_{\mathrm{F}}^{2} \prod_{j=1}^{L} \rho_{j}^{2} s_{j}^{2}}{\epsilon^{2}}\left(\sum_{i=1}^{L}\left(\frac{b_{i}}{s_{i}}\right)^{2 / 3}\right)^{3} .
\end{aligned}
$$
[ mjt ®: I should include the Lagrangian explicitly and also explicit Dudley.]

\section*{17 VC dimension}
[ mjt \%: ok if VC dim is one section, covering numbers should be as well?]
[ mjt \%: remainder is copy/pasted from fall2018, was not taught in fall2019.]
[ mjt ® : should include in preamble various bounds not taught, and a comment that VC dim proofs are interesting and reveal structure not captured above.]
\begin{itemize}
\item[-] VC dimension is an ancient generalization technique; essentially the quantity itself appears in the work of Kolmogorov, and was later rediscovered a few times, and named after Vapnik and Chervonenkis, whose used it for generalization.
\item[-] To prove generalization, we will upper bound Rademacher complexity with VC dimension; classical VC dimension generalization proofs include Rademacher averages.
\item[-] There is some huge ongoing battle of whether VC dimension is a good measure or not. I think the proofs are interesting and are sensitive to interesting properties of deep networks in ways not capture by many of the bounds we spent time on. Anyway, a discussion for another time...
\begin{itemize}
\item[-] As stated the bounds are worst-case-y; I feel they could be adapted into more averagecase-y bounds, though this has not been done yet…
\end{itemize}
\end{itemize}

First, some definitions. First, the zero-one/classification risk/error:
$$
\mathcal{R}_{\mathrm{Z}}(\operatorname{sgn}(f))=\operatorname{Pr}[\operatorname{sgn}(f(X)) \neq Y], \widehat{\mathcal{R}}_{\mathrm{Z}}(\operatorname{sgn}(f))=\frac{1}{n} \sum_{i=1}^{n} \mathbf{1}\left[\operatorname{sgn}\left(f\left(x_{i}\right)\right) \neq y_{i}\right] .
$$

The earlier Rademacher bound will now have
$$
\operatorname{URad}\left(\{(x, y) \mapsto \mathbf{1}[\operatorname{sgn}(f(x)) \neq y]: f \in \mathcal{F}\}_{\mid S}\right) .
$$
This is at most $2^{n}$; we'll reduce it to a combinatorial quantity:
$$
\begin{aligned}
\operatorname{sgn}(U) & :=\left\{\left(\operatorname{sgn}\left(u_{1}\right), \ldots, \operatorname{sgn}\left(u_{n}\right)\right): u \in V\right\}, \\
\operatorname{Sh}\left(\mathcal{F}_{\mid S}\right) & :=\left|\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right|, \\
\operatorname{Sh}(\mathcal{F} ; n) & :=\sup _{\substack{S \in ? \\
|S| \leq n}}\left|\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right|, \\
\operatorname{VC}(\mathcal{F}) & :=\sup \left\{i \in \mathbb{Z}_{\geq 0}: \operatorname{Sh}(\mathcal{F} ; i)=2^{i}\right\} .
\end{aligned}
$$

Remark 17.1 Sh is "shatter coefficient," VC is "VC dimension."
Both quantities are criticized as being too tied to their worst case; bounds here depend on (empirical quantity!) $\operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right)$, which can be better, but throws out the labels.

Theorem 17.1 ("VC Theorem") With probability at least $1-\delta$, every $f \in \mathcal{F}$ satisfies
$$
\mathcal{R}_{\mathrm{z}}(\operatorname{sgn}(f)) \leq \widehat{\mathcal{R}}_{\mathrm{z}}\left(\operatorname{sgn}(f)+\frac{2}{n} \operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right)+3 \sqrt{\frac{\ln (2 / \delta)}{2 n}},\right.
$$
and
$$
\begin{aligned}
\operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right) & \leq \sqrt{2 n \ln \operatorname{Sh}\left(\mathcal{F}_{\mid S}\right)} \\
\ln \operatorname{Sh}\left(\mathcal{F}_{\mid S}\right) & \leq \ln \operatorname{Sh}(\mathcal{F} ; n) \leq \operatorname{VC}(\mathcal{F}) \ln (n+1) .
\end{aligned}
$$

Remark 17.2 [ mjt®: Say something like "Need $\operatorname{Sh}\left(\mathcal{F}_{\mid s}\right)=o(n)$ "in order to learn"." ?]
Minimizing $\widehat{\mathcal{R}}_{\mathrm{z}}$ is NP-hard in many trivial cases, but those require noise and neural networks can often get $\widehat{\mathcal{R}}_{\mathrm{Z}}(\operatorname{sgn}(f))=0$.
$\operatorname{VC}(\mathcal{F})<\infty$ suffices; many considered this a conceptual breakthrough, namely "learning is possible!"

The quantities (VC, Sh) appeared in prior work (not by V-C). Symmetrization apparently too, though I haven't dug this up.

First step of proof: pull out the zero-one loss.
Lemma 17.1 URad $\left(\{(x, y) \mapsto \mathbf{1}[\operatorname{sgn}(f(x)) \neq y]: f \in \mathcal{F}\}_{\mid S}\right) \leq \operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right)$.
Proof. For each $i$, define
$$
\ell_{i}(z):=\max \left\{0, \min \left\{1, \frac{1-y_{i}(2 z-1)}{2}\right\}\right\},
$$
which is 1-Lipschitz, and satisfies
$$
\ell_{i}\left(\operatorname{sgn}\left(f\left(x_{i}\right)\right)\right)=\mathbf{1}\left[\operatorname{sgn}\left(f\left(x_{i}\right)\right) \neq y_{i}\right] .
$$
(Indeed, it is the linear interpolation.) Then
$$
\begin{aligned}
& \operatorname{URad}\left(\{(x, y) \mapsto \mathbf{1}[\operatorname{sgn}(f(x)) \neq y]: f \in \mathcal{F}\}_{\mid S}\right) \\
& =\operatorname{URad}\left(\left\{\left(\ell_{1}\left(\operatorname{sgn}\left(f\left(x_{1}\right)\right)\right), \ldots, \ell_{n}\left(\operatorname{sgn}\left(f\left(x_{n}\right)\right)\right)\right): f \in \mathcal{F}\right\}_{\mid S}\right) \\
& =\operatorname{URad}\left(\ell \circ \operatorname{sgn}(\mathcal{F})_{\mid S}\right) \\
& \leq \operatorname{URad}\left(\operatorname{sgn}(\mathcal{F})_{\mid S}\right) .
\end{aligned}
$$
[ mjt : is that using the fancier per-coordinate vector-wise peeling again?]
Plugging this into our Rademacher bound: w/ pr $\geq 1-\delta, \forall f \in \mathcal{F}$,
$$
\mathcal{R}_{\mathrm{z}}(\operatorname{sgn}(f)) \leq \widehat{\mathcal{R}}_{\mathrm{z}}(\operatorname{sgn}(f))+\frac{2}{n} \operatorname{URad}\left(\operatorname{sgn}(\mathcal{F})_{\mid S}\right)+3 \sqrt{\frac{\ln (2 / \delta)}{2 n}} .
$$
The next step is to apply Massart's finite lemma, giving
$$
\operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right) \leq \sqrt{2 n \operatorname{Sh}\left(\mathcal{F}_{\mid S}\right)} .
$$
One last lemma remains for the proof.
[ mjt : lol why mention warren. should be explicit and not passive-aggressive.]
Lemma 17.2 (Sauer-Shelah? Vapnik-Chervonenkis? Warren? ...) Let $\mathcal{F}$ be given, and define $V:=\operatorname{VC}(\mathcal{F})$. Then
$$
\operatorname{Sh}(\mathcal{F} ; n) \leq \begin{cases}2^{n} & \text { when } n \leq V, \\ \left(\frac{e n}{V}\right)^{V} & \text { otherwise } .\end{cases}
$$
Moreover, $\operatorname{Sh}(\mathcal{F} ; n) \leq n^{V}+1$.
(Proof. Omitted. Exists in many standard texts.)
[ mjt ® : okay fine but i should give a reference, and eventually my own clean proof.]

\subsection*{17.1 VC dimension of linear predictors}

Theorem 17.2 Define $\mathcal{F}:=\left\{x \mapsto \operatorname{sgn}(\langle a, x\rangle-b): a \in \mathbb{R}^{d}, b \in \mathbb{R}\right\}$ ("linear classifiers"/"affine classifier"/ "linear threshold function (LTF)"). Then $\operatorname{VC}(\mathcal{F})=d+1$.
Remark 17.3 By Sauer-Shelah, $\operatorname{Sh}(\mathcal{F} ; n) \leq n^{d+1}+1$. Anthony-Bartlett chapter 3 gives an exact equality; only changes constants of $\ln \operatorname{VC}(\mathcal{F} ; n)$.

Let's compare to Rademacher:
$$
\begin{aligned}
\operatorname{URad}\left(\operatorname{sgn}\left(\mathcal{F}_{\mid S}\right)\right) & \leq \sqrt{2 n d \ln (n+1)}, \\
\operatorname{URad}\left(\{x \mapsto\langle w, x\rangle:\|w\| \leq R\}_{\mid S}\right) & \leq R\left\|X_{S}\right\|_{F},
\end{aligned}
$$
where $\left\|X_{S}\right\|_{F}^{2}=\sum_{x \in S}\|x\|_{2}^{2} \leq n \cdot d \cdot \max _{i, j} x_{i, j}$. One is scale-sensitive (and suggests regularization schemes), other is scale-insensitive.

Proof. First let's do the lower bound $\operatorname{VC}(\mathcal{F}) \geq d+1$.
\begin{itemize}
\item[-] Suffices to show $\exists S:=\left\{x_{1}, \ldots, x_{d+1}\right\}$ with $\operatorname{Sh}\left(\mathcal{F}_{\mid S}\right)=2^{d+1}$.
\item[-] Choose $S:=\left\{\mathbf{e}_{1}, \ldots, \mathbf{e}_{d},(0, \ldots, 0)\right\}$.
\end{itemize}
Given any $P \subseteq S$, define $(a, b)$ as
$$
a_{i}:=2 \cdot \mathbf{1}\left[\mathbf{e}_{i} \in P\right]-1, \quad b:=\frac{1}{2}-\mathbf{1}[0 \in P] .
$$
Then
$$
\begin{aligned}
\operatorname{sgn}\left(\left\langle a, \mathbf{e}_{i}\right\rangle-b\right) & =\operatorname{sgn}\left(2 \mathbf{1}\left[\mathbf{e}_{i} \in P\right]-1-b\right)=2 \mathbf{1}\left[\mathbf{e}_{i} \in P\right]-1, \\
\operatorname{sgn}(\langle a, 0\rangle-b) & =\operatorname{sgn}(2 \mathbf{1}[0 \in P]-1 / 2)=2 \mathbf{1}[0 \in P]-1,
\end{aligned}
$$
meaning this affine classifier labels $S$ according to $P$, which was an arbitrary subset.
Now let's do the upper bound $\operatorname{VC}(\mathcal{F})<d+2$.
\begin{itemize}
\item[-] Consider any $S \subseteq \mathbb{R}^{d}$ with $|S|=d+2$.
\item[-] By Radon's Lemma (proved next), there exists a partition of $S$ into nonempty $(P, N)$ with $\operatorname{conv}(P) \cap \operatorname{conv}(N)$.
\item[-] Label $P$ as positive and $N$ as negative. Given any affine classifier, it can not be correct on all of $S$ (and thus $\operatorname{VC}(\mathcal{F})<d+2$ ): either it is incorrect on some of $P$, or else it is correct on $P$, and thus has a piece of $\operatorname{conv}(N)$ and thus $x \in N$ labeled positive.
\end{itemize}
[ mjt \%: needs ref]
Lemma 17.3 (Radon's Lemma) Given $S \subseteq \mathbb{R}^{d}$ with $|S|=d+2$, there exists a partition of $S$ into nonempty $(P, N)$ with $\operatorname{conv}(P) \cap \operatorname{conv}(S) \neq \emptyset$.

Proof. Let $S=\left\{x_{1}, \ldots, x_{d+2}\right\}$ be given, and define $\left\{u_{1}, \ldots, u_{d+1}\right\}$ as $u_{i}:=x_{i}-x_{d+2}$, which must be linearly dependent:
\begin{itemize}
\item[-] Exist scalars $\left(\alpha_{1}, \ldots, \alpha_{d+1}\right)$ and a $j$ with $\alpha_{j}:=-1$ so that
$$
\sum_{i} \alpha_{i} u_{i}=-u_{j}+\sum_{i \neq j} \alpha_{i} u_{i}=0 ;
$$
\item[-] thus $x_{j}-x_{d+2}=\sum_{\substack{i \neq j \\ i<d+2}} \alpha_{i}\left(x_{i}-x_{d+2}\right)$ and $0=\sum_{i<d+2} \alpha_{i} x_{i}-x_{d+2} \sum_{i<d+2} \alpha_{i}=: \sum_{j} \beta_{j} x_{j}$, where $\sum_{j} \beta_{j}=0$ and not all $\beta_{j}$ are zero.
\end{itemize}
Set $P:=\left\{i: \beta_{i}>0\right\}, N:=\left\{i: \beta_{i} \leq 0\right\}$; where neither set is empty.
Set $\beta:=\sum_{i \in P} \beta_{i}-\sum_{i \in N} \beta_{i}>0$.
Since $0=\sum_{i} \beta_{i} x_{i}=\sum_{i \in P} \beta_{i} x_{i}+\sum_{i \in N} \beta_{i} x_{i}$, then
$$
\frac{0}{\beta}=\sum_{i \in P} \frac{\beta_{i}}{\beta} x_{i}+\sum_{i \in N} \frac{\beta_{i}}{\beta} x_{i}
$$
and the point $z:=\sum_{i \in P} \beta_{i} x_{i} / \beta=\sum_{i \in N} \beta_{i} x_{i} /(-\beta)$ satisfies $z \in \operatorname{conv}(P) \cap \operatorname{conv}(N)$.
Remark 17.4 Generalizes Minsky-Papert "xor" construction.
Indeed, the first appearance I know of shattering/VC was in approximation theory, the papers of Warren and Shapiro, and perhaps it is somewhere in Kolmogorov's old papers.

\subsection*{17.2 VC dimension of threshold networks}

Consider iterating the previous construction, giving an "LTF network": a neural network with activation $z \mapsto \mathbf{1}[z \geq 0]$.

We'll analyze this by studying output of all nodes. To analyze this, we'll study not just the outputs, but the behavior of all nodes.
[ mjt ® : another suggestion of definition in pandoc-numbering]
Definition.
\begin{itemize}
\item[-] Given a sample $S$ of size $n$ and an LTF network with $m$ nodes (in any topologically sorted order), define activation matrix $A:=\operatorname{Act}\left(S ; W:=\left(a_{1}, \ldots, a_{m}\right)\right)$ where $A_{i j}$ is the output of node $j$ on input $i$, with fixed network weights $W$.
\item[-] Let $\operatorname{Act}(S ; \mathcal{F})$ denote the set of activation matrices with architecture fixed and weights $W$ varying.
\end{itemize}

Remark 17.5 Since last column is the labeling, $|\operatorname{Act}(S ; \mathcal{F})| \geq \operatorname{Sh}\left(\mathcal{F}_{\mid S}\right)$.
Act seems a nice complexity measure, but it is hard to estimate given a single run of an algorithm (say, unlike a Lipschitz constant).

We'll generalize Act to analyze ReLU networks.
Theorem 17.3 For any LTF architecture $\mathcal{F}$ with $p$ parameters,
$$
\operatorname{Sh}(\mathcal{F} ; n) \leq|\operatorname{Act}(S ; \mathcal{F})| \leq(n+1)^{p} .
$$
When $p \geq 12$, then $\mathrm{VC}(\mathcal{F}) \leq 6 p \ln (p)$.
Proof.
\begin{itemize}
\item[-] Topologically sort nodes, let $\left(p_{1}, \ldots, p_{m}\right)$ denote numbers of respective numbers of parameters (thus $\sum_{i} p_{i}=p$ ).
\item[-] Proof will iteratively construct sets $\left(U_{1}, \ldots, U_{m}\right)$ where $U_{i}$ partitions the weight space of nodes $j \leq i$ so that, within each partition cell, the activation matrix does not vary.
\item[-] The proof will show, by induction, that $\left|U_{i}\right| \leq(n+1)^{\sum_{j \leq i} p_{j}}$. This completes the proof of the first claim, since $\operatorname{Sh}\left(\mathcal{F}_{\mid S}\right) \leq|\operatorname{Act}(\mathcal{F} ; S)|=\left|U_{m}\right|$.
\item[-] For convenience, define $U_{0}=\{\emptyset\},\left|U_{0}\right|=1$; the base case is thus $\left|U_{0}\right|=1=(n+1)^{0}$.
\end{itemize}
(Inductive step). Let $j \geq 1$ be given; the proof will now construct $U_{j+1}$ by refining the partition $U_{j}$.
\begin{itemize}
\item[-] Fix any cell $C$ of $U_{j}$; as these weights vary, the activation is fixed, thus the input to node $j+1$ is fixed for each $x \in S$.
\item[-] Therefore, on this augmented set of $n$ inputs ( $S$ with columns of activations appended to each example), there are $(n+1)^{p_{j+1}}$ possible outputs via Sauer-Shelah and the VC dimension of affine classifiers with $p_{j+1}$ inputs.
\item[-] In other words, $C$ can be refined into $(n+1)^{p_{j+1}}$ sets; since $C$ was arbitrary,
$$
\left|U_{j+1}\right|=\left|U_{j}\right|(n+1)^{p_{j+1}} \leq(n+1)^{\sum_{l \leq j+1} p_{l}} .
$$
This completes the induction and establishes the Shattering number bound.
\end{itemize}

It remains to bound the VC dimension via this Shatter bound:
$$
\begin{aligned}
& \operatorname{VC}(\mathcal{F})<n \\
\Longleftarrow & \forall i \geq n \cdot \operatorname{Sh}(\mathcal{F} ; i)<2^{i} \\
\Longleftrightarrow & \forall i \geq n \cdot(i+1)^{p}<2^{i} \\
\Longleftrightarrow & \forall i \geq n \cdot p \ln (i+1)<i \ln 2 \\
\Longleftrightarrow & \forall i \geq n \cdot p<\frac{i \ln (2)}{\ln (i+1)} \\
\Longleftarrow & p<\frac{n \ln (2)}{\ln (n+1)}
\end{aligned}
$$
If $n=6 p \ln (p)$,
$$
\begin{aligned}
\frac{n \ln (2)}{\ln (n+1)} & \geq \frac{n \ln (2)}{\ln (2 n)}=\frac{6 p \ln (p) \ln (2)}{\ln 12+\ln p+\ln \ln p} \\
& \geq \frac{6 p \ln p \ln 2}{3 \ln p}>p
\end{aligned}
$$

Remark 17.6 Had to do handle $\forall i \geq n$ since VC dimension is defined via sup; one can define funky $\mathcal{F}$ where Sh is not monotonic in $n$.

Lower bound is $\Omega(p \ln m)$; see Anthony-Bartlett chapter 6 for a proof. This lower bound however is for a specific fixed architecture!
Other VC dimension bounds: ReLU networks have $\widetilde{\mathcal{O}}(p L)$, sigmoid networks have $\widetilde{\mathcal{O}}\left(p^{2} m^{2}\right)$, and there exists a convex-concave activation which is close to sigmoid but has VC dimension $\infty$.

Matching lower bounds exist for ReLU, not for sigmoid; but even the "matching" lower bounds are deceptive since they hold for a fixed architecture of a given number of parameters and layers.

\subsection*{17.3 VC dimension of ReLU networks}

Today's ReLU networks will predict with
$$
x \mapsto A_{L} \sigma_{L-1}\left(A_{L-1} \cdots A_{2} \sigma_{1}\left(A_{1} x+b_{1}\right)+b_{2} \cdots+b_{L-1}\right)+b_{L},
$$
where $A_{i} \in \mathbb{R}^{d_{i} \times d_{i-1}}$ and $\sigma_{i}: \mathbb{R}^{d_{i} \rightarrow d_{i}}$ applies the $\operatorname{ReLU} z \mapsto \max \{0, z\}$ coordinate-wise.
Convenient notation: collect data as rows of matrix $X \in \mathbb{R}^{n \times d}$, and define
$$
\begin{array}{ll}
X_{0}:=X^{\top} & Z_{0}:=\text { all 1s matrix }, \\
X_{i}:=A_{i}\left(Z_{i-1} \odot X_{i-1}\right)+b_{i} 1_{n}^{\top}, & X_{i}:=\mathbf{1}\left[X_{i} \geq 0\right],
\end{array}
$$
where $\left(Z_{1}, \ldots, Z_{L}\right)$ are the activation matrices.
[ mjt : i should double check i have the tightest version? which is more sensitive to earlier layers? i should comment on that and the precise structure/meaning of the lower bounds?]

Theorem 17.4 ((Theorem 6, P. L. Bartlett et al. 2017)) Let fixed ReLU architecture $\mathcal{F}$ be given with $p=\sum_{i=1}^{L} p_{i}$ parameters, $L$ layers, $m=\sum_{i=1}^{L} m_{i}$ nodes. Let examples $\left(x_{1}, \ldots, x_{n}\right)$
be given and collected into matrix $X$. There exists a partition $U_{L}$ of the parameter space satisfying:
\begin{itemize}
\item[-] Fix any $C \in U_{L}$. As parameters vary across $C$, activations $\left(Z_{1}, \ldots, Z_{L}\right)$ are fixed.
\item[-] $\operatorname{Sh}(\mathcal{F} ; n) \leq\left|\left\{Z_{L}(C): C \in U_{L}\right\}\right| \leq\left|U_{L}\right| \leq(12 n L)^{p L}$, where $Z_{L}(C)$ denotes the sign pattern in layer $L$ for $C \in U_{L}$.
\item[-] If $p L^{2} \geq 72$, then $\mathrm{VC}(\mathcal{F}) \leq 6 p L \ln (p L)$.
\end{itemize}

Remark 17.7 (on the proof) As with LTF networks, the prove inductively constructs partitions of the weights up through layer $i$ so that the activations are fixed across all weights in each partition cell.

Consider a fixed cell of the partition, whereby the activations are fixed zero-one matrices. As a function of the inputs, the ReLU network is now an affine function; as a function of the weights it is multilinear or rather a polynomial of degree $L$.

Consider again a fixed cell and some layer $i$; thus $\sigma\left(X_{i}\right)=Z_{i} \odot X_{i}$ is a matrix of polynomials of degree $i$ (in the weights). If we can upper bound the number of possible signs of $A_{i+1}\left(Z_{i} \odot\right.$ $\left.X_{i}\right)+b_{i} 1_{n}^{\top}$, then we can refine our partition of weight space and recurse. For that we need a bound on sign patterns of polynomials, as on the next slide.

Theorem 17.5 (Warren '68; see also Anthony-Bartlet Theorem 8.3) Let $F$ denote functions $x \mapsto f(x ; w)$ which are $r$-degree polynomials in $w \in \mathbb{R}^{p}$. If $n \geq p$, then $\operatorname{Sh}(\mathcal{F} ; n) \leq 2\left(\frac{2 e n r}{p}\right)^{p}$.

Remark 17.8 Proof is pretty intricate, and omitted. It relates the VC dimension of $F$ to the zero sets $Z_{i}:=\left\{w \in \mathbb{R}^{p}: f(x ; w)=0\right\}$, which it controls with an application of Bezout's Theorem. The zero-counting technique is also used to obtain an exact Shatter coefficient for affine classifiers.

Proof (of ReLU VC bound).
We'll inductively construct partitions $\left(U_{0}, \ldots, U_{L}\right)$ where $U_{i}$ partitions the parameters of layers $j \leq i$ so that for any $C \in U_{i}$, the activations $Z_{j}$ in layer $j \leq i$ are fixed for all parameter choices within $C$ (thus let $Z_{j}(C)$ denote these fixed activations).
The proof will proceed by induction, showing $\left|U_{i}\right| \leq(12 n L)^{p i}$.
Base case $i=0$ : then $U_{0}=\{\emptyset\}, Z_{0}$ is all ones, and $\left|U_{0}\right|=1 \leq(12 n L)^{p i}$.
(Inductive step).
\begin{itemize}
\item[-] Fix $C \in S_{i}$ and $\left(Z_{1}, \ldots, Z_{i}\right)=\left(Z_{1}(C), \ldots, Z_{i}(C)\right)$.
\item[-] Note $X_{i+1}=A_{i+1}\left(Z_{i} \odot X_{i}\right)+b_{i} 1_{n}^{\top}$ is polynomial (of degree $i+1$ ) in the parameters since $\left(Z_{1}, \ldots, Z_{i}\right)$ are fixed.
\item[-] Therefore
$$
\begin{aligned}
\mid\left\{\mathbf{1}\left[X_{i+1} \geq 0\right]: \text { params } \in C\right\} \mid & \leq \operatorname{Sh}\left(i+1 \text { deg poly; } m_{i} \cdot n \text { functions }\right) \\
& \leq 2\left(\frac{2 e n m_{i+1}}{\sum_{j \leq i} p_{j}}\right)^{\sum_{j \leq i+1} p_{j}} \leq(12 n L)^{p} .
\end{aligned}
$$
[ Technical comment: to apply the earlier shatter bound for polynomials, we needed $n \cdot m_{i+1} \geq \sum_{j} p_{j}$; but if (even more simply) $p \geq n m_{i+1}$, we can only have $\leq 2^{n m_{i+1}} \leq 2^{p}$ activation matrices anyway, so the bound still holds. ]
\end{itemize}
\begin{itemize}
\item[-] Therefore carving $U_{i}$ into pieces according to $Z_{i+1}=\mathbf{1}\left[X_{i+1} \geq 0\right]$ being fixed gives
$$
\left|U_{i+1}\right| \leq\left|U_{i}\right|(12 n L)^{p} \leq(12 n L)^{p(i+1)} .
$$
This completes the induction and upper bounds the number of possible activation patterns and also the shatter coefficient.
\end{itemize}

It remains to upper bound the VC dimension via the Shattering bound. As with LTF networks,
$$
\begin{aligned}
\operatorname{VC}(\mathcal{F})<n & \Longleftarrow \forall i \geq n \cdot \operatorname{Sh}(\mathcal{F} ; i)<2^{i} \\
& \Longleftarrow \forall i \geq n \cdot(12 i L)^{p L}<2^{i} \\
& \Longleftrightarrow \forall i \geq n \cdot p L \ln (12 i L)<i \ln 2 \\
& \Longleftrightarrow \forall i \geq n \cdot p L<\frac{i \ln 2}{\ln (12 i L)} \\
& \Longleftarrow p L<\frac{n \ln 2}{\ln (12 n L)}
\end{aligned}
$$
If $n=6 p L \ln (p L)$,
$$
\begin{aligned}
\frac{n \ln 2}{\ln (12 n L)} & =\frac{6 p L \ln (p L) \ln (2)}{\ln \left(72 p L^{2} \ln (p L)\right)}=\frac{6 p L \ln (p L) \ln (2)}{\ln (72)+\ln \left(p L^{2}\right)+\ln \ln (p L)} \\
& \geq \frac{6 p L \ln (p L) \ln (2)}{\ln (72)+\ln \left(p L^{2}\right)+\ln (p L)-1} \geq \frac{6 \ln (p L) \ln (2)}{3 \ln \left(p L^{2}\right)} \\
& =2 p L \ln 2>p L
\end{aligned}
$$

Remark 17.9 If ReLU is replaced with a degree $r \geq 2$ piecewise polynomial activation, have $r^{i}$-degree polynomial in each cell of partition, and shatter coefficient upper bound scales with $L^{2}$ not $L$. The lower bound in this case still has $L$ not $L^{2}$; it's not known where the looseness is.

Lower bounds are based on digit extraction, and for each pair $(p, L)$ require a fixed architecture.

\section*{References}

Allen-Zhu, Zeyuan, and Yuanzhi Li. 2019. "What Can ResNet Learn Efficiently, Going Beyond Kernels?"

Allen-Zhu, Zeyuan, Yuanzhi Li, and Yingyu Liang. 2018. "Learning and Generalization in Overparameterized Neural Networks, Going Beyond Two Layers." arXiv Preprint arXiv:1811.04918.

Allen-Zhu, Zeyuan, Yuanzhi Li, and Zhao Song. 2018. "A Convergence Theory for Deep Learning via over-Parameterization."

Arjovsky, Martin, Soumith Chintala, and Léon Bottou. 2017. "Wasserstein Generative Adversarial Networks." In ICML.

Arora, Sanjeev, Nadav Cohen, Noah Golowich, and Wei Hu. 2018a. "A Convergence Analysis of Gradient Descent for Deep Linear Neural Networks."
-. 2018b. "A Convergence Analysis of Gradient Descent for Deep Linear Neural Networks."

Arora, Sanjeev, Nadav Cohen, and Elad Hazan. 2018. "On the Optimization of Deep Networks: Implicit Acceleration by Overparameterization." In Proceedings of the 35th International Conference on Machine Learning, edited by Jennifer Dy and Andreas Krause, 80:244-53. Proceedings of Machine Learning Research. Stockholmsmässan, Stockholm Sweden: PMLR. http://proceedings.mlr.press/v80/arora18a.html.

Arora, Sanjeev, Nadav Cohen, Wei Hu, and Yuping Luo. 2019. "Implicit Regularization in Deep Matrix Factorization." In Advances in Neural Information Processing Systems, edited by H. Wallach, H. Larochelle, A. Beygelzimer, F. dAlché-Buc, E. Fox, and R. Garnett, 32:7413-24. Curran Associates, Inc. https://proceedings.neurips.cc/paper/2019/file/c0c783b5fc0d7d808f1d 14a6e9c8280d-Paper.pdf.

Arora, Sanjeev, Simon S Du, Wei Hu, Zhiyuan Li, Ruslan Salakhutdinov, and Ruosong Wang. 2019. "On Exact Computation with an Infinitely Wide Neural Net." arXiv Preprint arXiv:1904.11955.

Arora, Sanjeev, Simon S Du, Wei Hu, Zhiyuan Li, and Ruosong Wang. 2019. "Fine-Grained Analysis of Optimization and Generalization for Overparameterized Two-Layer Neural Networks." arXiv Preprint arXiv:1901.08584.

Arora, Sanjeev, Rong Ge, Behnam Neyshabur, and Yi Zhang. 2018. "Stronger Generalization Bounds for Deep Nets via a Compression Approach."

Bach, Francis. 2017. "Breaking the Curse of Dimensionality with Convex Neural Networks." Journal of Machine Learning Research 18 (19): 1-53.

Barron, Andrew R. 1993. "Universal Approximation Bounds for Superpositions of a Sigmoidal Function." IEEE Transactions on Information Theory 39 (3): 930-45.

Bartlett, Peter L. 1996. "For Valid Generalization, the Size of the Weights Is More Important Than the Size of the Network." In NIPS.

Bartlett, Peter L., Nick Harvey, Chris Liaw, and Abbas Mehrabian. 2017. "Nearly-Tight VC-Dimension and Pseudodimension Bounds for Piecewise Linear Neural Networks."

Bartlett, Peter L., and Philip M. Long. 2020. "Failures of Model-Dependent Generalization Bounds for Least-Norm Interpolation."

Bartlett, Peter L., and Shahar Mendelson. 2002. "Rademacher and Gaussian Complexities: Risk Bounds and Structural Results." JMLR 3 (November): 463-82.

Bartlett, Peter, Dylan Foster, and Matus Telgarsky. 2017. "Spectrally-Normalized Margin Bounds for Neural Networks." NIPS.

Belkin, Mikhail, Daniel Hsu, Siyuan Ma, and Soumik Mandal. 2018. "Reconciling Modern Machine Learning Practice and the Bias-Variance Trade-Off."

Belkin, Mikhail, Daniel Hsu, and Ji Xu. 2019. "Two Models of Double Descent for Weak Features."
Bengio, Yoshua, and Olivier Delalleau. 2011. "Shallow Vs. Deep Sum-Product Networks." In NIPS.
Bietti, Alberto, and Francis Bach. 2020. "Deep Equals Shallow for ReLU Networks in Kernel Regimes."

Blum, Avrim, and John Langford. 2003. "PAC-MDL Bounds." In Learning Theory and Kernel Machines, 344-57. Springer.

Borwein, Jonathan, and Adrian Lewis. 2000. Convex Analysis and Nonlinear Optimization. Springer Publishing Company, Incorporated.

Bubeck, Sébastien. 2014. "Theory of Convex Optimization for Machine Learning."
Cao, Yuan, and Quanquan Gu. 2020a. "Generalization Bounds of Stochastic Gradient Descent for Wide and Deep Neural Networks."
-. 2020b. "Generalization Error Bounds of Gradient Descent for Learning over-Parameterized Deep ReLU Networks."

Carmon, Yair, and John C. Duchi. 2018. "Analysis of Krylov Subspace Solutions of Regularized Nonconvex Quadratic Problems." In NIPS.

Chaudhuri, Kamalika, and Sanjoy Dasgupta. 2014. "Rates of Convergence for Nearest Neighbor Classification."

Chen, Ricky T. Q., Yulia Rubanova, Jesse Bettencourt, and David Duvenaud. 2018. "Neural Ordinary Differential Equations."

Chen, Zixiang, Yuan Cao, Quanquan Gu, and Tong Zhang. 2020. "A Generalized Neural Tangent Kernel Analysis for Two-Layer Neural Networks."

Chen, Zixiang, Yuan Cao, Difan Zou, and Quanquan Gu. 2019. "How Much over-Parameterization Is Sufficient to Learn Deep ReLU Networks?"

Chizat, Lénaïc, and Francis Bach. 2018. "On the Global Convergence of Gradient Descent for Over-parameterized Models using Optimal Transport." arXiv e-Prints, May, arXiv:1805.09545. http://arxiv.org/abs/1805.09545.
-. 2019. "A Note on Lazy Training in Supervised Differentiable Programming."
-. 2020. "Implicit Bias of Gradient Descent for Wide Two-Layer Neural Networks Trained with the Logistic Loss." arXiv:2002.04486 [math.OC].

Cho, Youngmin, and Lawrence K. Saul. 2009. "Kernel Methods for Deep Learning." In NIPS.
Cisse, Moustapha, Piotr Bojanowski, Edouard Grave, Yann Dauphin, and Nicolas Usunier. 2017. "Parseval Networks: Improving Robustness to Adversarial Examples."

Clarke, Francis H., Yuri S. Ledyaev, Ronald J. Stern, and Peter R. Wolenski. 1998. Nonsmooth Analysis and Control Theory. Springer.

Cohen, Nadav, Or Sharir, and Amnon Shashua. 2016. "On the Expressive Power of Deep Learning: A Tensor Analysis." In 29th Annual Conference on Learning Theory, edited by Vitaly Feldman, Alexander Rakhlin, and Ohad Shamir, 49:698-728. Proceedings of Machine Learning Research. Columbia University, New York, New York, USA: PMLR. http://proceedings.mlr.press/v49/co hen16.html.

Cohen, Nadav, and Amnon Shashua. 2016. "Convolutional Rectifier Networks as Generalized Tensor Decompositions." In Proceedings of the 33rd International Conference on Machine Learning, edited by Maria Florina Balcan and Kilian Q. Weinberger, 48:955-63. Proceedings of Machine Learning Research. New York, New York, USA: PMLR. http://proceedings.mlr.press/v48/cohenb16.html.

Cybenko, George. 1989. "Approximation by superpositions of a sigmoidal function." Mathematics of Control, Signals and Systems 2 (4): 303-14.

Daniely, Amit. 2017. "Depth Separation for Neural Networks." In COLT.
Daniely, Amit, and Eran Malach. 2020. "Learning Parities with Neural Networks."
Davis, Damek, Dmitriy Drusvyatskiy, Sham Kakade, and Jason D. Lee. 2018. "Stochastic Subgradient Method Converges on Tame Functions."

Diakonikolas, Ilias, Surbhi Goel, Sushrut Karmalkar, Adam R. Klivans, and Mahdi Soltanolkotabi. 2020. "Approximation Schemes for ReLU Regression."

Du, Simon S., Wei Hu, and Jason D. Lee. 2018. "Algorithmic Regularization in Learning Deep Homogeneous Models: Layers Are Automatically Balanced."

Du, Simon S., Xiyu Zhai, Barnabas Poczos, and Aarti Singh. 2018. "Gradient Descent Provably Optimizes over-Parameterized Neural Networks."

Du, Simon S, Jason D Lee, Haochuan Li, Liwei Wang, and Xiyu Zhai. 2018. "Gradient Descent Finds Global Minima of Deep Neural Networks." arXiv Preprint arXiv:1811.03804.

Du, Simon, and Wei Hu. 2019. "Width Provably Matters in Optimization for Deep Linear Neural Networks."

Dziugaite, Gintare Karolina, Alexandre Drouin, Brady Neal, Nitarshan Rajkumar, Ethan Caballero, Linbo Wang, Ioannis Mitliagkas, and Daniel M. Roy. 2020. "In Search of Robust Measures of Generalization."

Dziugaite, Gintare Karolina, and Daniel M. Roy. 2017. "Computing Nonvacuous Generalization Bounds for Deep (stochastic) Neural Networks with Many More Parameters Than Training Data."

Eldan, Ronen, and Ohad Shamir. 2015. "The Power of Depth for Feedforward Neural Networks."
Folland, Gerald B. 1999. Real Analysis: Modern Techniques and Their Applications. 2nd ed. Wiley Interscience.

Funahashi, K. 1989. "On the Approximate Realization of Continuous Mappings by Neural Networks." Neural Netw. 2 (3): 183-92.

Ge, Rong, Jason D. Lee, and Tengyu Ma. 2016. "Matrix Completion Has No Spurious Local Minimum." In NIPS.

Ghorbani, Behrooz, Song Mei, Theodor Misiakiewicz, and Andrea Montanari. 2020. "When Do Neural Networks Outperform Kernel Methods?"

Goel, Surbhi, Adam Klivans, Pasin Manurangsi, and Daniel Reichman. 2020. "Tight Hardness Results for Training Depth-2 ReLU Networks."

Golowich, Noah, Alexander Rakhlin, and Ohad Shamir. 2018. "Size-Independent Sample Complexity of Neural Networks." In COLT.

Gunasekar, Suriya, Jason D Lee, Daniel Soudry, and Nati Srebro. 2018a. "Implicit Bias of Gradient Descent on Linear Convolutional Networks." In Advances in Neural Information Processing Systems, 9461-71.

Gunasekar, Suriya, Jason Lee, Daniel Soudry, and Nathan Srebro. 2018b. "Characterizing Implicit Bias in Terms of Optimization Geometry." arXiv Preprint arXiv:1802.08246.

Gunasekar, Suriya, Blake Woodworth, Srinadh Bhojanapalli, Behnam Neyshabur, and Nathan Srebro. 2017. "Implicit Regularization in Matrix Factorization."

Gurvits, Leonid, and Pascal Koiran. 1995. "Approximation and Learning of Convex Superpositions." In Computational Learning Theory, edited by Paul Vitányi, 222-36. Springer.

Hanin, Boris, and David Rolnick. 2019. "Deep ReLU Networks Have Surprisingly Few Activation Patterns."

Hastie, Trevor, Andrea Montanari, Saharon Rosset, and Ryan J. Tibshirani. 2019. "Surprises in High-Dimensional Ridgeless Least Squares Interpolation."

Hertz, John, Anders Krogh, and Richard G. Palmer. 1991. Introduction to the Theory of Neural Computation. USA: Addison-Wesley Longman Publishing Co., Inc.

Hiriart-Urruty, Jean-Baptiste, and Claude Lemaréchal. 2001. Fundamentals of Convex Analysis. Springer Publishing Company, Incorporated.

Hornik, K., M. Stinchcombe, and H. White. 1989. "Multilayer Feedforward Networks Are Universal Approximators." Neural Networks 2 (5): 359-66.

Jacot, Arthur, Franck Gabriel, and Clément Hongler. 2018. "Neural Tangent Kernel: Convergence and Generalization in Neural Networks." In Advances in Neural Information Processing Systems, 8571-80.

Ji, Ziwei. 2020. "Personal Communication."
Ji, Ziwei, Miroslav Dudík, Robert E. Schapire, and Matus Telgarsky. 2020. "Gradient Descent Follows the Regularization Path for General Losses." In COLT.

Ji, Ziwei, Justin D. Li, and Matus Telgarsky. 2021. "Early-Stopped Neural Networks Are Consistent."
Ji, Ziwei, and Matus Telgarsky. 2018. "Gradient Descent Aligns the Layers of Deep Linear Networks." arXiv:1810.02032 [cs.LG].
-. 2019a. "Polylogarithmic Width Suffices for Gradient Descent to Achieve Arbitrarily Small Test Error with Shallow ReLU Networks."
-. 2019b. "Risk and Parameter Convergence of Logistic Regression." In COLT.
-. 2020. "Directional Convergence and Alignment in Deep Learning." arXiv:2006. 06657 [cs.LG].

Ji, Ziwei, Matus Telgarsky, and Ruicheng Xian. 2020. "Neural Tangent Kernels, Transportation Mappings, and Universal Approximation." In ICLR.

Jiang, Yiding, Behnam Neyshabur, Hossein Mobahi, Dilip Krishnan, and Samy Bengio. 2020. "Fantastic Generalization Measures and Where to Find Them." In ICLR.

Jin, Chi, Rong Ge, Praneeth Netrapalli, Sham M. Kakade, and Michael I. Jordan. 2017. "How to Escape Saddle Points Efficiently." In ICML.

Jones, Lee K. 1992. "A Simple Lemma on Greedy Approximation in Hilbert Space and Convergence Rates for Projection Pursuit Regression and Neural Network Training." The Annals of Statistics 20 (1): 608-13.

Kakade, Sham, and Jason D. Lee. 2018. "Provably Correct Automatic Subdifferentiation for Qualified Programs."

Kamath, Pritish, Omar Montasser, and Nathan Srebro. 2020. "Approximate Is Good Enough: Probabilistic Variants of Dimensional and Margin Complexity."

Kawaguchi, Kenji. 2016. "Deep Learning Without Poor Local Minima." In NIPS.
Kolmogorov, A. N., and V. M. Tikhomirov. 1959. " $\epsilon$-Entropy and $\epsilon$-Capacity of Sets in Function Spaces." Uspekhi Mat. Nauk 14 (86, 2): 3-86.

Ledoux, M., and M. Talagrand. 1991. Probability in Banach Spaces: Isoperimetry and Processes. Springer.

Lee, Holden, Rong Ge, Tengyu Ma, Andrej Risteski, and Sanjeev Arora. 2017. "On the Ability of Neural Nets to Express Distributions." In COLT.

Lee, Jason D., Max Simchowitz, Michael I. Jordan, and Benjamin Recht. 2016. "Gradient Descent Only Converges to Minimizers." In COLT.

Leshno, Moshe, Vladimir Ya. Lin, Allan Pinkus, and Shimon Schocken. 1993. "Multilayer Feedforward Networks with a Nonpolynomial Activation Function Can Approximate Any Function." Neural Networks 6 (6): 861-67. http://dblp.uni-trier.de/db/journals/nn/nn6.html\#LeshnoLPS93.

Li, Yuanzhi, and Yingyu Liang. 2018. "Learning Overparameterized Neural Networks via Stochastic Gradient Descent on Structured Data."

Long, Philip M., and Hanie Sedghi. 2019. "Generalization Bounds for Deep Convolutional Neural Networks."

Luxburg, Ulrike von, and Olivier Bousquet. 2004. "Distance-Based Classification with Lipschitz Functions." Journal of Machine Learning Research.

Lyu, Kaifeng, and Jian Li. 2019. "Gradient Descent Maximizes the Margin of Homogeneous Neural Networks."

Mei, Song, Andrea Montanari, and Phan-Minh Nguyen. 2018. "A Mean Field View of the Landscape of Two-Layers Neural Networks." arXiv e-Prints, April, arXiv:1804.06561. http://arxiv.org/abs/1804.06561.

Montanelli, Hadrien, Haizhao Yang, and Qiang Du. 2020. "Deep ReLU Networks Overcome the Curse of Dimensionality for Bandlimited Functions."

Montúfar, Guido, Razvan Pascanu, Kyunghyun Cho, and Yoshua Bengio. 2014. "On the Number of Linear Regions of Deep Neural Networks." In NIPS.

Moran, Shay, and Amir Yehudayoff. 2015. "Sample Compression Schemes for VC Classes."
Nagarajan, Vaishnavh, and J. Zico Kolter. 2019. "Uniform Convergence May Be Unable to Explain Generalization in Deep Learning."

Negrea, Jeffrey, Gintare Karolina Dziugaite, and Daniel M. Roy. 2019. "In Defense of Uniform Convergence: Generalization via Derandomization with an Application to Interpolating Predictors."

Nesterov, Yurii. 2003. Introductory Lectures on Convex Optimization - a Basic Course. Springer.
Nesterov, Yurii, and B. T. Polyak. 2006. "Cubic Regularization of Newton Method and Its Global Performance." Math. Program. 108 (1): 177-205.

Neyshabur, Behnam, Srinadh Bhojanapalli, and Nathan Srebro. 2018. "A PAC-Bayesian Approach to Spectrally-Normalized Margin Bounds for Neural Networks." In ICLR.

Neyshabur, Behnam, Ryota Tomioka, and Nathan Srebro. 2014. "In Search of the Real Inductive Bias: On the Role of Implicit Regularization in Deep Learning." arXiv:1412.6614 [cs.LG].

Nguyen, Quynh, and Matthias Hein. 2017. "The Loss Surface of Deep and Wide Neural Networks."
Novak, Roman, Lechao Xiao, Jaehoon Lee, Yasaman Bahri, Greg Yang, Jiri Hron, Daniel A. Abolafia, Jeffrey Pennington, and Jascha Sohl-Dickstein. 2018. "Bayesian Deep Convolutional Networks with Many Channels are Gaussian Processes." arXiv e-Prints. http://arxiv.org/abs/1810.05148.

Novikoff, Albert B. J. 1962. "On Convergence Proofs on Perceptrons." In Proceedings of the Symposium on the Mathematical Theory of Automata 12: 615-22.

Oymak, Samet, and Mahdi Soltanolkotabi. 2019. "Towards Moderate Overparameterization: Global Convergence Guarantees for Training Shallow Neural Networks." arXiv Preprint arXiv:1902.04674.

Pisier, Gilles. 1980. "Remarques Sur Un résultat Non Publié de b. Maurey." Séminaire Analyse Fonctionnelle (dit), 1-12.

Rolnick, David, and Max Tegmark. 2017. "The Power of Deeper Networks for Expressing Natural Functions."

Safran, Itay, and Ohad Shamir. 2016. "Depth-Width Tradeoffs in Approximating Natural Functions with Neural Networks."

Schapire, Robert E., and Yoav Freund. 2012. Boosting: Foundations and Algorithms. MIT Press.
Schapire, Robert E., Yoav Freund, Peter Bartlett, and Wee Sun Lee. 1997. "Boosting the Margin: A New Explanation for the Effectiveness of Voting Methods." In ICML, 322-30.

Schmidt-Hieber, Johannes. 2017. "Nonparametric Regression Using Deep Neural Networks with ReLU Activation Function."

Shallue, Christopher J., Jaehoon Lee, Joseph Antognini, Jascha Sohl-Dickstein, Roy Frostig, and George E. Dahl. 2018. "Measuring the Effects of Data Parallelism on Neural Network Training."

Shamir, Ohad. 2018. "Exponential Convergence Time of Gradient Descent for One-Dimensional Deep Linear Neural Networks." arXiv:1809.08587 [cs.LG].

Shamir, Ohad, and Tong Zhang. 2013. "Stochastic Gradient Descent for Non-Smooth Optimization: Convergence Results and Optimal Averaging Schemes." In ICML.

Siegelmann, Hava, and Eduardo Sontag. 1994. "Analog Computation via Neural Networks." Theoretical Computer Science 131 (2): 331-60.

Soudry, Daniel, Elad Hoffer, and Nathan Srebro. 2017. "The Implicit Bias of Gradient Descent on Separable Data." arXiv Preprint arXiv:1710.10345.

Steinwart, Ingo, and Andreas Christmann. 2008. Support Vector Machines. 1st ed. Springer.

Suzuki, Taiji, Hiroshi Abe, and Tomoaki Nishimura. 2019. "Compression Based Bound for Non-Compressed Network: Unified Generalization Error Analysis of Large Compressible Deep Neural Network."

Telgarsky, Matus. 2013. "Margins, Shrinkage, and Boosting." In ICML.
-. 2015. "Representation Benefits of Deep Feedforward Networks."
-. 2016. "Benefits of Depth in Neural Networks." In COLT.
-. 2017. "Neural Networks and Rational Functions." In ICML.
Tzen, Belinda, and Maxim Raginsky. 2019. "Neural Stochastic Differential Equations: Deep Latent Gaussian Models in the Diffusion Limit."

Vardi, Gal, and Ohad Shamir. 2020. "Neural Networks with Small Weights and Depth-Separation Barriers." arXiv:2006.00625 [cs.LG].

Wainwright, Martin J. 2015. "UC Berkeley Statistics 210B, Lecture Notes: Basic tail and concentration bounds." January 2015. https://www.stat.berkeley.edu/\%C2\%A0mjwain/stat210b/.
-. 2019. High-Dimensional Statistics: A Non-Asymptotic Viewpoint. 1st ed. Cambridge University Press.

Wei, Colin, and Tengyu Ma. 2019. "Data-Dependent Sample Complexity of Deep Neural Networks via Lipschitz Augmentation."

Weierstrass, Karl. 1885. "Über Die Analytische Darstellbarkeit Sogenannter Willkürlicher Functionen Einer Reellen Veränderlichen." Sitzungsberichte Der Akademie Zu Berlin, 633-39, 789-805.

Yarotsky, Dmitry. 2016. "Error Bounds for Approximations with Deep ReLU Networks."
Yehudai, Gilad, and Ohad Shamir. 2019. "On the Power and Limitations of Random Features for Understanding Neural Networks." arXiv:1904. 00687 [cs.LG].
-. 2020. "Learning a Single Neuron with Gradient Methods." arXiv:2001.05205 [cs.LG].
Zhang, Chiyuan, Samy Bengio, Moritz Hardt, Benjamin Recht, and Oriol Vinyals. 2017. "Understanding Deep Learning Requires Rethinking Generalization." ICLR.

Zhou, Lijia, D. J. Sutherland, and Nathan Srebro. 2020. "On Uniform Convergence and Low-Norm Interpolation Learning."

Zhou, Wenda, Victor Veitch, Morgane Austern, Ryan P. Adams, and Peter Orbanz. 2018. "Non-Vacuous Generalization Bounds at the ImageNet Scale: A PAC-Bayesian Compression Approach."

Zou, Difan, Yuan Cao, Dongruo Zhou, and Quanquan Gu. 2018. "Stochastic Gradient Descent Optimizes over-Parameterized Deep Relu Networks."

Zou, Difan, and Quanquan Gu. 2019. "An Improved Analysis of Training over-Parameterized Deep Neural Networks."