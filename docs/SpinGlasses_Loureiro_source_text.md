\title{
Four lectures on Statistical Physics of Learning
}

\author{
Bruno Loureiro \\ Département d'Informatique, École Normale Supérieure - PSL \& CNRS, France
}

Lecture notes written for the "Statistical physics for machine learning" course taught at the Princeton Machine Learning Theory Summer School, held in August 6-15, 2024.

Get in touch at: brloureiro@gmail.com

\section*{Contents}
I Lecture 1 - Statistical physics 101 ..... 3
1 Introduction and historical context ..... 3
2 The Curie-Weiss model ..... 3
2.1 High-dimensional asymptotics ..... 3
2.2 Phase transitions ..... 5
2.3 Historical note ..... 10
II Lecture 2 - The toolbox ..... 10
3 Gaussian covariate model ..... 10
4 Tool I: The replica method ..... 12
4.1 Sketch of the computation in six steps ..... 12
4.1.1 Step 1: The replica trick ..... 12
4.1.2 Step 2: Computation of moments ..... 13
4.1.3 Step 3: Energy-entropy decomposition ..... 14
4.1.4 Step 4: Saddle-point method ..... 15
4.1.5 Step 5: Replica symmetry ..... 16
4.1.6 Step 6: Taking the limits ..... 18
4.2 Replica symmetric free entropy ..... 19
4.3 Self-consistent equations ..... 20
4.4 Case study 1: Bayes-optimal inference ..... 21
4.5 Case study 2: Empirical risk minimisation ..... 21
5 Tool II: Approximate Message Passing ..... 24
5.1 Sampling from the Curie-Weiss model ..... 25
5.2 Generalised approximate message passing ..... 26
5.2.1 State evolution ..... 27
5.2.2 Relationship with replicas ..... 28
5.3 To go further ..... 28
III Lecture 3 - Lessons from simple models ..... 29
6 Statistical-to-computational gaps ..... 29
6.1 High-dimensional asymptotics ..... 29
6.2 Phase retrieval and the statistical-to-computational gap ..... 30
6.3 Weak recovery for general likelihood ..... 34
6.4 To go further ..... 35
7 Well-specified ridge regression ..... 36
7.1 Asymptotic solution ..... 37
7.2 Interpolator ( $\lambda=0^{+}$) ..... 38
IV Lecture 4 - Shallow networks ..... 39
8 The random features model ..... 39
8.1 Setting \& Assumptions ..... 40
8.2 Fundamental limitations in the high-dimensional regime ..... 41
8.3 Gaussian universality ..... 41
8.4 High-dimensional asymptotics ..... 43
8.5 To go further ..... 45
A Basics of Hermite polynomials ..... 46
A. 1 Scalar Hermite polynomials ..... 46
A. 2 Multi-variate Hermite polynomials ..... 47
B Useful Matrix identities ..... 48
C Random Matrix Theory ..... 49
C. 1 Wishart matrices ..... 51
D Generalised approximate message passing ..... 53
D. 1 Derivation from Belief Propagation ..... 53
D.1.1 Belief Propagation ..... 53
D.1.2 Reduced Belief Propagation ..... 55
D.1.3 From rBP to GAMP ..... 58
D. 2 State Evolution ..... 60
D.2.1 Derivation of the state evolution equations ..... 60
E Massaging the self-consistent equations ..... 62
E. 1 A simplified expression for ridge regression on the GCM ..... 62
E. 2 Well-specified ridge regression ..... 65
E. 3 Random features ridge regression ..... 66

\section*{Part I \\ Lecture 1 - Statistical physics 101}

\section*{1 Introduction and historical context}

Slides.

\section*{2 The Curie-Weiss model}

In the introduction to these lectures we have discussed the core ideas of statistical physics, and motivated why it provides a natural framework to think about high-dimensional problems arising in different fields, and in particular in computer science. Before moving to the core of these lectures, which will be the application of these ideas to machine learning questions, we would like to illustrate some of these concepts in perhaps the simplest statistical physics problem, the Curie-Weiss model, defined by the following Hamiltonian:
$$
\begin{equation*}
\mathcal{H}(s)=-\frac{1}{2 d} \sum_{i, j=1}^{d} s_{i} s_{j}-h \sum_{i=1}^{d} s_{i}, \quad s \in\{-1,+1\}^{d} \tag{2.1}
\end{equation*}
$$
where $h \in \mathbb{R}$ is a constant known as the external field. ${ }^{1}$ Note that despite being quadratic in $\boldsymbol{s}$, the energy function eq. (2.1) is not convex due to the binary constraint in $\boldsymbol{s} \in\{-1,+1\}^{d}$.

Every binary variable $s_{i} \in\{-1,+1\}$, known as a "spin" in the physics jargon, interacts with every other spin. This means the model lacks of geometry, as there is no notion of distance between spin $s_{i}$ and $s_{j} .{ }^{2}$ We say the model is fully-connected, mean-field or defined in a complete graph.

The probability of finding the spins at a given configuration is given by the Gibbs-Boltzmann distribution:
$$
\begin{equation*}
\mathbb{P}(\boldsymbol{S}=\boldsymbol{s})=\frac{e^{-\beta \mathcal{H}(\boldsymbol{s})}}{Z_{d}(\beta, h)} \tag{2.2}
\end{equation*}
$$
where $\beta \geq 0$ is a constant known as the inverse temperature and the normalisation constant $Z_{d}$ is known as the partition function:
$$
\begin{equation*}
Z_{d}(\beta, h)=\sum_{s \in\{-1,+1\}^{d}} e^{-\beta \mathcal{H}(s)} \tag{2.3}
\end{equation*}
$$
The measure in eq. (2.2) weights each configuration $\boldsymbol{s} \in\{-1,+1\}^{d}$ according to their energy $H(\boldsymbol{s})$. When $\beta=0$, eq. (2.2) reduces to the uniform measure over the hypercube ( $S_{i}= \pm 1$ with equal probability $\frac{1}{2}$ ), while in the limit $\beta \rightarrow \infty$ the measure peaks in the configurations that minimise the energy function eq. (2.1), also known as the ground state. Therefore, the interaction term in eq. (2.1) favours the alignment between spins, while the external field term favours configurations which are alined with $\operatorname{sign}(h)$. This suggests also an interpretation as a model for conformist behaviour, where every citizen $i \in[d]$ pick their choice $s_{i} \in\{-1,+1\}$ according to the majority.

\subsection*{2.1 High-dimensional asymptotics}

The central idea in the statistical physics approach to distributions such as eq. (2.2) is to find low-dimensional functions of the configurations which summarise the behaviour of the measure in the limit

\footnotetext{
${ }^{1}$ Note it is sometimes common to introduce a second constant $J$ for the quadratic term. Without loss of generality, we work in units of $J=1$.
${ }^{2}$ In contrast to the Ising model, where the interaction is nearest-neighbours.
}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-04.jpg?height=524&width=743&top_left_y=202&top_left_x=660}
\captionsetup{labelformat=empty}
\caption{Figure 1: Binary entropy $H(m)$ defined in eq. (2.11) as a function of the magnetisation $m$.}
\end{figure}
of large $d$. In statistical physics, these are known as macroscopic variables or order parameters, and in high-dimensional statistics are known as summary statistics.

Often, it might not be obvious what are good order parameters for a given Hamiltonian, and solving the model might require some intuition on the system. However, for the Curie-Weiss model eq. (2.1) it is clear that the Hamiltonian is only a function of the average magnetisation:
$$
\begin{equation*}
\bar{s}=\frac{1}{d} \sum_{i=1}^{d} s_{i} \in[-1,1] \tag{2.4}
\end{equation*}
$$
Indeed, we can re-write:
$$
\begin{equation*}
\mathcal{H}(s)=-\frac{1}{2}\left(\frac{1}{d} \sum_{i=1}^{d} s_{i}\right)^{2}-d h\left(\frac{1}{d} \sum_{i=1}^{d} s_{i}\right)=-d\left(\bar{s}^{2}+h \bar{s}\right) \tag{2.5}
\end{equation*}
$$
Therefore, the probability that the system has an averaged magnetisation $\bar{S}=m$ is given be:
$$
\begin{equation*}
\mathbb{P}(\bar{S}=m)=\frac{\Omega(m, d)}{Z_{d}(\beta, h)} e^{d \beta\left(\frac{1}{2} m^{2}+h m\right)} \tag{2.6}
\end{equation*}
$$
where $\Omega(m, d)$ is the number of different configurations $\boldsymbol{s} \in\{-1,+1\}^{d}$ that correspond to an average magnetisation $\bar{s}=m$ :
$$
\begin{equation*}
\Omega(m, d)=\binom{d}{\frac{d+d m}{2}}=\frac{d!}{\left(\frac{d-d m}{2}\right)!\left(\frac{d+d m}{2}\right)!} \tag{2.7}
\end{equation*}
$$
Recall that $d!\sim(d / e)^{d}$, which means that for large $d$ there are exponentially many configurations with a given averaged magnetisation. We can also write eq. (2.6) as:
$$
\begin{equation*}
\mathbb{P}(\bar{S}=m)=\frac{1}{Z_{d}(\beta, h)} e^{d \beta\left(\frac{1}{2} m^{2}+h m\right)+\log \Omega(m, d)} \tag{2.8}
\end{equation*}
$$

This allow us to show the following result:
Theorem 1 (Large deviation principle). In the high-dimensional limit $d \rightarrow \infty$ (a.k.a. thermodynamic limit in physics), the distribution eq. (2.6) satisfies a large-deviation principle:
$$
\begin{equation*}
\mathbb{P}(\bar{S}=m) \underset{d \rightarrow \infty}{\sim} e^{d\left(\phi(m ; \beta, h)-\phi\left(m_{\star} ; \beta, h\right)\right)} \tag{2.9}
\end{equation*}
$$
with $m_{\star}=\max _{m \in[-1,1]} \phi(m ; \beta, h)$ and:
$$
\begin{align*}
\phi(m ; \beta, h) & =\frac{\beta}{2} m^{2}+\beta h m+H(m)  \tag{2.10}\\
H(m) & =-\frac{1+m}{2} \log \left(\frac{1+m}{2}\right)-\frac{1-m}{2} \log \left(\frac{1-m}{2}\right) \tag{2.11}
\end{align*}
$$
The function $H(m)$ is also known as the binary entropy.
Exercise 1. Prove Theorem 1 by:
\begin{itemize}
\item[1.] Showing that eq. (2.7) can be bounded by:
$$
\begin{equation*}
\frac{e^{d H(m)}}{d+1} \leq \Omega(m, d) \leq e^{d H(m)} \tag{2.12}
\end{equation*}
$$
using Stirling's approximation.
\item[2.] Then showing that eq. (2.6) can be bounded by:
$$
\begin{equation*}
\frac{1}{d+1} \frac{1}{Z_{d}(\beta, h)} e^{d \phi(m ; \beta, h)} \leq \mathbb{P}(\bar{S}=m) \leq \frac{1}{Z_{d}(\beta, h)} e^{d \phi(m ; \beta, h)} \tag{2.13}
\end{equation*}
$$
\item[3.] Then, by bounding the free entropy density $\Phi_{d}(\beta, h)=1 / d \log Z_{d}(\beta, h)$ :
$$
\begin{equation*}
\phi\left(m_{\star}\right)-\frac{\log (d(d+1))}{d} \leq \Phi_{d}(\beta, h) \leq \phi\left(m_{\star}\right)+\frac{\log (d+1)}{d} \tag{2.14}
\end{equation*}
$$
\item[4.] Finally, conclude Theorem 1 by passing to the limit.
\end{itemize}

Large deviation principles such that eq. (2.9) are at the core of statistical physics, and essentially states that the probability that a configuration $\boldsymbol{s} \in\{-1,+1\}^{d}$ has takes an averaged magnetisation $\bar{s}$ different from $m_{\star}$ is exponentially small in $d$.

Note that the key object in this discussion, the potential function $\phi(m ; \beta, h)$, is directly related to the asymptotic value of the free entropy density $\Phi_{d}(\beta, h)=1 / d \log Z_{d}(\beta, h)$. In physics, it is more common to work with the free energy density, a simple rescaling of $\Phi_{d}$ :
$$
\begin{equation*}
f_{d}(\beta, h)=-\frac{1}{\beta} \Phi_{d}(\beta, h)=-\frac{1}{\beta d} \log Z_{d}(\beta, h) \tag{2.15}
\end{equation*}
$$
but this is ultimately a question of taste. In the limit $d \rightarrow \infty$, we have:
$$
\begin{equation*}
\lim _{d \rightarrow \infty}-\beta f_{d}(\beta, h)=\max _{m \in[-1,1]} \phi(m ; \beta, h) \tag{2.16}
\end{equation*}
$$

\subsection*{2.2 Phase transitions}

The large deviation principle in Theorem 1 essentially translates the study of the high-dimensional Boltzmann-Gibbs distribution eq. (2.2) to the study of a low-dimensional potential function $\phi(m)$ of the macroscopic variable $m \in[-1,1]$. We now look in detail at this problem:
$$
\begin{equation*}
\max _{m \in\{-1,+1\}} \phi(m ; \beta, h) \tag{2.17}
\end{equation*}
$$
Note that the maximisation problem above is a competition between a convex $\beta / 2 m^{2}+\beta h m$ and a concave $H(m)$ function. In physics, these are known as the energetic and entropic contributions, respectively.

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-06.jpg?height=519&width=1514&top_left_y=200&top_left_x=275}
\captionsetup{labelformat=empty}
\caption{Figure 2: (Left) Right-hand side of (2.19) as a function of $m$, for fixed $h=0.5$ and different values of the inverse temperature ( $\beta$ solid lines). Solutions of (2.19) (dots) are given by the intersection of $f(m)=\tanh (\beta(h+m))$ with the line $f(m)=m$ (red dashed). (Right) Same picture in terms of the potential $\phi(m)$, where the solutions of (2.19) correspond to the global maximum of $\phi(m)$. Note that for $\beta \gg 1$ an unstable solution corresponding to a minimum of $\phi$ appear.}
\end{figure}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-06.jpg?height=517&width=1513&top_left_y=1038&top_left_x=274}
\captionsetup{labelformat=empty}
\caption{Figure 3: Same setting as Fig. 2, but for zero external field $h=0$. For $\beta<1$, the potential $\phi(m)$ has only one maximum corresponding to a disordered phase $m^{\star}=0$. For $\beta>1$, the system has two ordered ferromagnetic phases corresponding to the emergence of two symmetric global maxima $\pm m^{\star}$.}
\end{figure}

To look for the extremisers, we take the derivative and set to zero:
$$
\begin{equation*}
\partial_{m} \phi(m ; \beta, h) \stackrel{!}{=} 0 \quad \Leftrightarrow \quad \beta(m+h)=\frac{1}{2} \log \frac{1+m}{1-m} \tag{2.18}
\end{equation*}
$$
Recognising $\tanh ^{-1}(x)=1 / 2 \log \frac{1+x}{1-x}$ we can rewrite:
$$
\begin{equation*}
m=\tanh (\beta(m+h)) \tag{2.19}
\end{equation*}
$$
This equation, which is of the form $m=f(m)$, is known as a self-consistent equation, does not admit a closed-form solution. Nevertheless, it is a simple one-dimensional equation that can be easily solved in a computer by finding the intersection between $f(m)=m$ and $f(m)=\tanh (\beta(m+h))$, see fig. 2.

\section*{Zero external field and the second order transition}

Note that at zero external field, the potential is a symmetric function of $m: \phi(m ; \beta, 0)=\phi(-m ; \beta, 0)$. At high-temperatures $\beta \rightarrow 0^{+}$, the entropic term dominates the potential, which has a single global

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-07.jpg?height=519&width=1512&top_left_y=199&top_left_x=277}
\captionsetup{labelformat=empty}
\caption{Figure 4: (Left) Fixed point $m_{\star}$ of the mean-field equation $m=\tanh (\beta m)$ above the critical temperature $(h=0, \beta=1.5)$ as a function of the inverse temperature $\beta$. Depending on the sign of the initialisation $m_{0}$, we reach one of the two global maxima of $\phi(m)$ (right).}
\end{figure}
maxima at $m_{\star}=0$, see fig. 1. Recalling the definition of $m$, Theorem 1 tell us that with highprobability on $d$, a typical sample from the Boltzmann-Gibbs distribution eq. (2.2) will have zero averaged magnetisation (i.e. roughly same number of ±1). In physics, this is known as the paramagnetic or disordered phase.

As the temperature $\beta^{-1}$ is lowered, $\phi(0 ; \beta, 0)$ continuously decrease, and at $\beta=\beta_{c}=1, m=0$ becomes a local minimum of $\phi(m ; \beta, 0)$, with two global minimum ${ }^{3}$ emerging, see fig. 3. This is the onset of second order phase transition towards a ferromagnetic or ordered phase. In the ferromagnetic phase, a typical configuration of the Boltzmann-Gibbs distribution has non-zero averaged magnetisation given by $\left|m_{\star}\right|$, the maximisers of $\phi(m ; \beta, 0)$.

Note that the first derivative of the free energy with respect to $\beta$ (proportional to the entropy) remains a continuous function across the transition. However, we notice that the second derivative of the free energy is discontinuous, indicating this is a second order phase transition. This transition corresponds to a significant change in the statistical behaviour of the system at macroscopic scales: while for $\beta<1$ a typical configuration from the Boltzmann-Gibbs distribution has no net magnetisation $m_{\star}=\langle\bar{S}\rangle_{\beta} \approx 0$ (disordered phase), for $\beta>1$ a typical configuration has a net magnetisation $\left|m_{\star}\right|=\left|\langle\bar{S}\rangle_{\beta}\right|>0$ (ordered phase). This is an example of an important concept in Physics known as spontaneous symmetry breaking: while the Hamiltonian of the system is invariant under the $\mathbb{Z}_{2}$ symmetry $\bar{s} \rightarrow-\bar{s}$, for $\beta>1$ a typical draw of the Gibbs-Boltzmann distribution $\boldsymbol{S} \sim \mathbb{P}_{N, \beta}$ breaks this symmetry at the macroscopic level. Second order transitions carry a rich phenomenology. Since the transition is second order (i.e. continuous first derivative), the critical temperature can be obtained by studying the expansion of the free energy potential around $m=0$ :
$$
\phi(m ; \beta, 0) \underset{m \rightarrow 0}{=} \log 2+\frac{m^{2}}{2}(\beta-1)+O\left(m^{3}\right)
$$
which give us the critical $\beta_{c}=1$ as the point in which the second derivative changes sign ( $m=0$ goes from a minimum to a maximum). It is also useful to have the picture in terms of the saddle-point equation:
$$
m=\tanh (\beta m) .
$$

The fact that $m=0$ is always a fixed point of this equation signals it is always an extremizer of the free energy potential. From this perspective, the critical temperature $\beta_{c}=1$ corresponds to

\footnotetext{
${ }^{3}$ Note that the symmetric $\phi(m ; \beta, 0)=\phi(-m ; \beta, 0)$ implies that except for $m=0$, extremisers must always come in pairs.
}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-08.jpg?height=533&width=1511&top_left_y=200&top_left_x=277}
\captionsetup{labelformat=empty}
\caption{Figure 5: (Left) Entropy as a function of the inverse temperature $\beta$ at zero external field $h=0$. Note that the entropy is a continuous function of the temperature, with a cusp at the critical point $\beta_{c}=1$, indicating that its derivative (proportional to the second derivative of the free energy) has a discontinuity. (Right) Convergence time of the saddle-point equation as a function of the inverse temperature $\beta$ at zero external field $h=0$. Note the critical slowing down close to the second order critical point $\beta_{c}=1$.}
\end{figure}
a change of stability of this fixed point. Seeing the saddle-point equations as a discrete dynamical system $m^{t+1}=f\left(m^{t}\right)$, the stability of a fixed point can be determined by looking at the Jacobian of the update function $f:[-1,1] \rightarrow[-1,1]$ around the fixed point $m=0$ :
$$
\begin{equation*}
f(x)=\tanh (\beta x) \underset{m \rightarrow 0}{=} \beta x+O\left(m^{3}\right) \tag{2.20}
\end{equation*}
$$
For $\beta<1$, the fixed point is stable (attractor/sink of the dynamics), while for $\beta>1$ it becomes an unstable (repeller/source of the dynamics). Note that this implies that close to the transition $\beta \approx 1^{+}$, iterating the saddle point equations starting close to zero $m^{t=0}=\epsilon \ll 1$ (but not exactly at zero) takes long to converge to a non-zero magnetisation $m>0$, with the time diverging as we get closer to the transition. This phenomenon is known is physics as the critical slowing down, and together with the expansion of the free energy and the stability analysis of the equations give yet another way to characterise a second order critical point. See fig. 5 (right) for an illustration.

\section*{Finite external field and the first order transition}

Turning on the external magnetic field $h \neq 0$ can dramatically change the discussion above. First, note that the Hamiltonian loses the $\mathbb{Z}_{2}$ symmetry: this is known in Physics as explicit symmetry breaking. At high temperatures $\beta \rightarrow 0^{+}$, the free energy potential is convex, with a single minimum at $m=h$ aligned with the field. As temperature is lowered and we enter what previously was the ferromagnetic phase $(\beta>1)$, two behaviors are possible. For small $h$, the field simply has the effect of breaking the symmetry between the previous two global minima and making the with opposite sign a local minimum, see fig. 6 (left). In this situation, even though the equilibrium free energy is given by the now unique global minimum of the potential, the presence of a local minimum has an important effect in the dynamics. Indeed, if we initialize the saddle-point equations close to the magnetisation corresponding to the local minimum, it will converge to this local minimum, since it is also a stable fixed point of the corresponding dynamical system, see fig. 7 (left). This phenomenon is known as metastability in Physics. Note that metastability can be a misleading name, since in the thermodynamic limit $N \rightarrow \infty$ metastable states are stable fixed points of the free energy potential. However, at finite system size $N$, the system will dynamically reach equilibrium in a time of order $t=O\left(e^{N}\right)$. Metastability will play a major role in the Statistical Physics analysis of inference problems, since it is closely related to algorithmic hardness.

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-09.jpg?height=534&width=1514&top_left_y=199&top_left_x=275}
\captionsetup{labelformat=empty}
\caption{Figure 6: (Left) Free energy potential $\phi(m)$ as a function of $m$ for fixed inverse temperature $\beta=1.5$ and varying external field $h<0$. Note that the free energy potential has a local maximum for $|h|>h_{s p}$ that disappears at the spinodal transition $h=h_{s p}$. (Right) Free energy as a function of the external field $h$ at different temperatures. Note the non-analytical cusp at $h=0$.}
\end{figure}

As the external field $h$ is increased, the difference in the free energy potential between the two minima increases, and eventually at a critical field $h_{\mathrm{sp}}$, known as the spinodal point, the local minimum disappears, making the potential convex again, see fig. 6 (left).
$$
h_{\mathrm{sp}}(\beta)= \pm \sqrt{\frac{1}{\beta}\left(1-\frac{1}{\beta}\right)} \mp \frac{1}{\beta} \tanh ^{-1}\left(\sqrt{1-\frac{1}{\beta}}\right), \quad \beta>1
$$
From this discussion, it is clear that for $\beta>1$ the magnetisation (which is the derivative of the free entropy with respect to $h$ ) has a discontinuity at $h=0$, since for $h \neq 0$ we have a non-zero magnetisation and for $h=0$ we are in the paramagnetic phase $h=0$. This is a first order phase transition of the system with respect to the external field $h$, see fig. 6 (right). Note that as a consequence of metastability, in the region $|h|<\left|h_{\mathrm{sp}}\right|$ the system magnetisation will depend of the state in which it was initially prepared. This memory of the initial state is known as hysteresis in Physics, see fig. 7 (right).

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-09.jpg?height=518&width=1513&top_left_y=1728&top_left_x=276}
\captionsetup{labelformat=empty}
\caption{Figure 7: (Left) Stable, metastable and unstable branches of the magnetisation as a function of the external field at fixed inverse temperature $\beta=1.5$. (Right) magnetisation obtained by iterating the saddle-point equations from different initial conditions $m^{t=0}$ as a function of the external field $h$ and fixed inverse temperature $\beta=1.5$. Note the hysteresis loop: point at which the magnetisation discontinuously jumps from negative to positive depends on the initial state of the system.}
\end{figure}

\subsection*{2.3 Historical note}
> itJe me propose de montrer ici que l'on peut fonder une théorie du ferromagnétisme sur une hypothèse extrêmement simple concernant ces actions mutuelles. Je suppose que chaque molécule éprouve de la part de l'ensemble des molécules environnantes une action égale à celle d'un champ uniforme proportionnel à l'intensité d'aimantation et de même direction qu'elle.
> Pierre Weiss, itL'hypothèse du champ moléculaire et la propriété ferromagnétique, 1907.

The Curie-Weiss model was first introduced by Pierre Weiss in (Weiss, 1907) to explain the experimental observation from Pierre Curie that magnets lose their magnetic properties when heated above a certain temperature (now known as the Curie temperature) (Curie, 1895) (a.k.a. the ferromagnetic transition): It can be seen as a fully-connected approximation of the Ising model, although it is worth noting the Curie-Weiss model precedes Ernst Ising's work. (Ising, 1925).

\section*{Part II}

\section*{Lecture 2 - The toolbox}

Last lecture have motivated how statistical physics provides a framework to think about probability distributions defined in high-dimensional spaces. We went in detail over one example, the Curie-Weiss model for the ferromagnetism, and saw how a large deviation principle allow us to characterise the high-dimensional properties of the Boltzmann-Gibbs distribution through a set of low-dimensional self-consistent equations for the magnetization, a macroscopic variable able to summarise the phases of the system across different temperatures. Finally, we did a historical tour over how these ideas, initially developed to understand the collective behaviour of matter leaked to other fields where high-dimensionality plays a central role, such as computer science, machine learning and neuroscience.

In this lecture, we turn our attention to the tools that statistical physics can offer. In particular, we will focus on two of the most useful tools: the replica method and approximate message passing. For concreteness, we introduce these two methods in the context of a model which will serve as the starting point for our discussion about neural networks: the Gaussian Covariate model.

\section*{3 Gaussian covariate model}

Let $\boldsymbol{u}_{i} \in \mathbb{R}^{d}$ and $\boldsymbol{v}_{i} \in \mathbb{R}^{p}$ denote $i=1, \cdots, n$ independent jointly Gaussian vectors:
$$
\begin{equation*}
\left(\boldsymbol{u}_{i}, \boldsymbol{v}_{i}\right) \sim \mathcal{N}\left(\mathbf{0}_{p+d},\left[\begin{array}{cc}
1 / d \boldsymbol{\Psi} & 1 / \sqrt{p d} \boldsymbol{\Phi} \\
1 / \sqrt{p d} \boldsymbol{\Phi}^{\top} & 1 / p \boldsymbol{\Omega}
\end{array}\right]\right) . \tag{3.1}
\end{equation*}
$$
with positive semi-definite covariance matrices $\boldsymbol{\Psi} \in \mathbb{R}^{d \times d}, \boldsymbol{\Omega} \in \mathbb{R}^{p \times p}$ and $\boldsymbol{\Phi} \in \mathbb{R}^{p \times d}$ such that:
$$
\begin{equation*}
\operatorname{Tr} \boldsymbol{\Psi}=O(d), \quad \operatorname{Tr} \boldsymbol{\Omega}=O(p), \quad \operatorname{Tr}\left(\Phi^{\top} \Phi\right)=O(\sqrt{d p}) \tag{3.2}
\end{equation*}
$$
We consider the following generalised linear estimation task:
\begin{itemize}
\item[1.] Data: Observations $y_{i} \in \mathbb{R}$ are generated from the covariates $\boldsymbol{u}_{i} \in \mathbb{R}^{d}$ :
$$
\begin{equation*}
y_{i} \sim P_{\star}\left(\cdot \mid\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{u}_{i}\right\rangle\right), \quad i \in[n] \tag{3.3}
\end{equation*}
$$
where $\boldsymbol{\beta}_{\star} \in \mathbb{R}^{d}$ is a signal vector (which might be random or not) of norm $\left\|\boldsymbol{\beta}_{\star}\right\|_{2}^{2}=O(d)$ and $p_{\star}(y \mid z)$ is a given likelihood function.
\end{itemize}
\begin{itemize}
\item[2.] Model: The goal of the statistician is to estimate the signal $\boldsymbol{\beta}_{\star} \in \mathbb{R}^{d}$ from the observation of $\mathcal{D}=\left\{\left(\boldsymbol{v}_{i}, y_{i}\right) \in \mathbb{R}^{p+1}: i \in[n]\right\}$. For that, she follows a Bayesian approach by postulating a likelihood $\psi(y \mid\langle\boldsymbol{\theta}, \boldsymbol{v}\rangle)$ and a prior distribution $\varphi$ over $\mathbb{R}^{p}$, and constructs the following posterior distribution:
$$
\begin{equation*}
P(\boldsymbol{\theta} \mid \mathcal{D})=\frac{1}{Z_{p}(\mathcal{D})} \varphi(\boldsymbol{\theta}) \prod_{i \in[n]} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}, v_{i}\right\rangle\right) \tag{3.4}
\end{equation*}
$$
from which she can choose different estimators, e.g. the maximum-a-posteriori estimator $\hat{\boldsymbol{\theta}}_{\text {map }}=$ $\operatorname{argmax} P(\boldsymbol{\theta} \mid \mathcal{D})$ or the the posterior mean $\hat{\boldsymbol{\theta}}=\mathbb{E}[\boldsymbol{\theta} \mid \mathcal{D}]$.
\end{itemize}

Note that the posterior distribution introduced in eq. (3.4) is itself a random quantity, since it is a function of the data $\mathcal{D}=\left\{\left(\boldsymbol{v}_{i}, y_{i}\right) \in \mathbb{R}^{p+1}: i \in[n]\right\}$.
Remark 1. We assume $P_{\boldsymbol{\beta}}$ and $P_{\star}$ are probability densities. However, we are more flexible and don't necessarily require $\varphi$ and $\psi$ to be normalised, although the Boltzmann-Gibbs distribution is always normalised.

Although the task above is framed in a Bayesian framework, it encompasses several problems of interest in statistics and signal processing, both Bayesian and not. Below, we give a few examples.

Example 1 (Bayes-optimal estimation). In the best case scenario, the statistician knows exactly the process in eq. (3.3) that generated the observed data, such as the covariates $\boldsymbol{u}_{i} \in \mathbb{R}^{d}$, the signal distribution $P_{\boldsymbol{\beta}}$ and the likelihood $P_{\star}$, and the goal is to estimate the specific realisation of the signal $\boldsymbol{\beta}_{\star} \sim P_{\boldsymbol{\beta}}$. Using this information for inference, the statistician aligns its model with the data generating model, by doing inference directly on $\left(\boldsymbol{u}_{i}, y_{i}\right)_{i \in[n]}$ (with $p=d$ in particular) and choosing $\varphi=P_{\boldsymbol{\beta}}$ and $\psi=P_{\star}$, and therefore the Bayesian posterior reads:
$$
\begin{equation*}
P(\boldsymbol{\theta} \mid \mathcal{D})=\frac{1}{Z_{d}} P_{\boldsymbol{\beta}}(\boldsymbol{\theta}) \prod_{i=1}^{n} P_{\star}\left(y_{i} \mid\left\langle\boldsymbol{\theta}, \boldsymbol{u}_{i}\right\rangle\right) \tag{3.5}
\end{equation*}
$$
This setting is known as Bayes-optimal inference, and information theoretically corresponds to the best-case scenario for inference. In particular, in this case the posterior mean is known to achieve the best possible mean-squared error, also known as minimum mean-squared error (MMSE):
$$
\begin{equation*}
\text { mmse }=\min _{\hat{\boldsymbol{\theta}}} \mathbb{E}\left[\|\boldsymbol{\beta}-\boldsymbol{\theta}(\mathcal{D})\|_{2}^{2}\right]=\mathbb{E}\left[\|\boldsymbol{\beta}-\mathbb{E}[\boldsymbol{\theta} \mid \mathcal{D}]\|_{2}^{2}\right] \tag{3.6}
\end{equation*}
$$
Bayes-optimality also implies an important property known as the Nishimori identity (Nishimori, 1980; Iba, 1999). Let $\boldsymbol{\theta}_{1}, \ldots, \boldsymbol{\theta}_{k} \sim P(\boldsymbol{\theta} \mid \mathcal{D})$ denote $k$ samples from the posterior distribution in eq. (3.5), and let $\boldsymbol{\beta}_{\boldsymbol{\star}} \sim P_{\boldsymbol{\beta}}$ denote the signal. The Nishimori identity states that:
$$
\begin{equation*}
\mathbb{E}\left[\mathbb{E}\left[f\left(y, \boldsymbol{\theta}_{1}, \ldots, \boldsymbol{\theta}_{k}\right) \mid \mathcal{D}\right]\right]=\mathbb{E}\left[\mathbb{E}\left[\left(y, \boldsymbol{\theta}_{1}, \ldots, \boldsymbol{\beta}_{\star}\right) \mid \mathcal{D}\right]\right] \tag{3.7}
\end{equation*}
$$
where the inner expectation is over the posterior distribution, and the outer over the data distribution. In words: expectations over the posterior distribution are equivalent to expectation over the signal distribution. As we will see later, this identity has important consequences in the theoretical analysis.

The Nishimori identities only hold in the Bayes-optimal setting. It is false for mismatched estimation.

Example 2 (Empirical risk minimisation). Let $\ell: \mathbb{R}^{2} \rightarrow \mathbb{R}_{+}$denote a loss function (e.g. the square $\ell(y, \hat{y})=1 / 2(y-\hat{y})^{2}$ or logistic loss $\left.\ell(y, \hat{y})=\log \left(1+e^{-y \hat{y}}\right)\right)$ and $r: \mathbb{R}^{d} \rightarrow \mathbb{R}_{+}$denote a regulariser (e.g. the ridge $r(\boldsymbol{\theta})=\lambda / 2\|\boldsymbol{\theta}\|_{2}^{2}$ or lasso $r(\boldsymbol{\theta})=\|\boldsymbol{\theta}\|_{1}$ penalties). Then letting:
$$
\begin{equation*}
\psi(y \mid\langle\boldsymbol{\theta}, \boldsymbol{v}\rangle) \propto e^{\beta \ell(y,\langle\boldsymbol{\theta}, \boldsymbol{v}\rangle)}, \quad \varphi(\boldsymbol{\theta}) \propto e^{\beta r(\boldsymbol{\theta})} \tag{3.8}
\end{equation*}
$$
we see that the posterior distribution in eq. (3.4) gives more weight to configurations $\boldsymbol{\theta} \in \mathbb{R}^{p}$ that have lower empirical risk:
$$
\begin{equation*}
\hat{R}(\boldsymbol{\theta} ; \mathcal{D})=\frac{1}{n} \sum_{i=1}^{n} \ell\left(y_{i},\left\langle\boldsymbol{\theta}, \boldsymbol{v}_{i}\right\rangle\right)+r(\boldsymbol{\theta}) \tag{3.9}
\end{equation*}
$$
In particular, for $\beta \rightarrow \infty$ the MAP estimator will coincide with the empirical risk minimiser:
$$
\begin{equation*}
\hat{\boldsymbol{\theta}} \in \underset{\boldsymbol{\theta} \in \mathbb{R}^{p}}{\operatorname{argmin}} \hat{R}(\boldsymbol{\theta} ; \mathcal{D}) \tag{3.10}
\end{equation*}
$$
Example 3 (Maximum likelihood estimation). Consider a well-specified setting where $p=d$ and $\boldsymbol{u}=\boldsymbol{v}$. Maximum likelihood estimation consists of taking the MAP estimator with $P(y \mid z)=P_{\star}(y \mid z)$ and $\varphi=1$ :
$$
\begin{equation*}
\hat{\boldsymbol{\theta}}=\operatorname{argmin}-\frac{1}{n} \sum_{i=1}^{n} \log P_{\star}\left(y \mid\left\langle\boldsymbol{\theta}, \boldsymbol{v}_{i}\right\rangle\right) \tag{3.11}
\end{equation*}
$$

\section*{4 Tool I: The replica method}

The replica method is a tool originally developed in the context of statistical physics of glasses which aims at deriving a large deviations principle of the type we have seen for the Curie-Weiss model in Equation (2.9) for random high-dimensional probability measures, such as the posterior in eq. (3.4).

Our key goal is to compute the limiting free entropy density of the model:
$$
\begin{equation*}
\Phi=\lim _{p \rightarrow \infty} \frac{1}{p} \mathbb{E}_{\mathcal{D}}\left[\log Z_{d}(\mathcal{D})\right] \tag{4.1}
\end{equation*}
$$
where the expectation is over the data generating process:
$$
\begin{equation*}
P(\mathcal{D})=\prod_{i=1}^{n} P\left(\boldsymbol{v}_{i}, y_{i}\right)=P_{\boldsymbol{\beta}}\left(\boldsymbol{\beta}_{\star}\right) \prod_{i=1}^{n} P_{\star}\left(y_{i} \mid\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{u}_{i}\right\rangle\right) P\left(\boldsymbol{u}_{i}, \boldsymbol{v}_{i}\right) \tag{4.2}
\end{equation*}
$$
and without loss of generality we considered the case where $\boldsymbol{\beta}_{\boldsymbol{\star}} \sim P_{\boldsymbol{\beta}}$ is random, with the deterministic case given by $P_{\boldsymbol{\beta}}(\boldsymbol{\beta})=\delta\left(\boldsymbol{\beta}-\boldsymbol{\beta}_{\star}\right)$.

\subsection*{4.1 Sketch of the computation in six steps}

\subsection*{4.1.1 Step 1: The replica trick}

Except for very particular cases, taking the expectation explicitly in eq. (4.1) is not tractable. The replica trick avoids the explicit computation of the logarithm by using the following identity:
$$
\begin{equation*}
\log Z_{p}=\lim _{s \rightarrow 0^{+}} \partial_{s} Z_{p}^{s} \tag{4.3}
\end{equation*}
$$
Switching the limit and the expectation, this reduces the computation of the free entropy density to the computation of moments of the partition function $Z_{d}$ :
$$
\begin{equation*}
\phi=\lim _{p \rightarrow \infty} \frac{1}{p} \lim _{s \rightarrow 0^{+}} \partial_{s} \mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right] \tag{4.4}
\end{equation*}
$$

\subsection*{4.1.2 Step 2: Computation of moments}

Integer powers of the partition function are given by:
$$
\begin{equation*}
Z_{d}^{s}=\left(\int_{\mathbb{R}^{p}} \mathrm{~d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) \prod_{i=1}^{n} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}, \boldsymbol{v}_{i}\right\rangle\right)\right)^{s}=\prod_{a=1}^{s} \int_{\mathbb{R}^{p}} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right) \prod_{i=1}^{n} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{v}_{i}\right\rangle\right) \tag{4.5}
\end{equation*}
$$
Computing a $s$ moment of $Z_{d}$ is equivalent to computing the expectation over $s$ independent copies or replicas of the system, hence the name of the method. For that reason, we also refer to the index $a$ as the replica index. Now taking the expectation with respect to the data distribution eq. (4.2):
$$
\begin{align*}
\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right] & =\mathbb{E}_{\mathcal{D}}\left[\prod_{a=1}^{s} \int_{\mathbb{R}^{p}} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right) \prod_{i=1}^{n} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{v}_{i}\right\rangle\right)\right] \\
& =\int_{\mathbb{R}^{d}} \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) \int_{\mathbb{R}^{p \times s}}\left(\prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right)\right) \prod_{i=1}^{n} \int_{\mathbb{R}} \mathrm{d} y_{i} \mathbb{E}_{\left(\boldsymbol{u}_{i}, \boldsymbol{v}_{i}\right)}\left[P_{\star}\left(y_{i} \mid\left\langle\boldsymbol{\beta}, \boldsymbol{u}_{i}\right\rangle\right) \prod_{a=1}^{n} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{v}_{i}\right\rangle\right)\right] \\
& =\int_{\mathbb{R}^{d}} \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) \int_{\mathbb{R}^{p \times s}}\left(\prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right)\right)\left\{\int_{\mathbb{R}} \mathrm{d} y \mathbb{E}_{(\boldsymbol{u}, \boldsymbol{v})}\left[P_{\star}(y \mid\langle\boldsymbol{\beta}, \boldsymbol{u}\rangle) \prod_{a=1}^{n} \psi\left(y \mid\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{v}\right\rangle\right)\right]\right\}^{n} \tag{4.6}
\end{align*}
$$
where we used the assumption that the $n$ samples $\left(\boldsymbol{v}_{i}, y_{i}\right) \in \mathcal{D}$ are drawn independently. Note that the likelihoods $P_{\star}$ and $\psi$ only depend on the Gaussian covariates $\left(\boldsymbol{u}_{i}, \boldsymbol{v}_{i}\right)$ through the following inner products, also known in the statistical physics jargon as the local-fields:
$$
\begin{equation*}
\nu=\langle\boldsymbol{\beta}, \boldsymbol{u}\rangle \in \mathbb{R}, \quad \lambda^{a}=\langle\boldsymbol{\theta}, \boldsymbol{v}\rangle \in \mathbb{R}, \quad a \in[s] . \tag{4.7}
\end{equation*}
$$
Conditionally on the weights $\boldsymbol{\beta} \in \mathbb{R}^{d}$ and $\boldsymbol{\theta} \in \mathbb{R}^{p}$, these $s+1$ scalar quantities are jointly Gaussian variables:
$$
\begin{equation*}
P\left(\nu, \lambda^{1}, \ldots, \lambda^{s} \mid \boldsymbol{\theta}, \boldsymbol{\beta}\right)=\mathcal{N}\left(\mathbf{0}_{s+1},\left[\begin{array}{cc}
\rho & \boldsymbol{m} \\
\boldsymbol{m} & \boldsymbol{Q}
\end{array}\right]\right) \tag{4.8}
\end{equation*}
$$
where we have defined the so-called overlaps:
$$
\begin{equation*}
\rho:=\mathbb{E}\left[\nu^{2}\right]=1 / d\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle, \quad m^{a}:=\mathbb{E}\left[\nu \lambda^{a}\right]=1 / \sqrt{d p}\left\langle\boldsymbol{\theta}^{a}, \mathbf{\Phi} \boldsymbol{\beta}\right\rangle, \quad Q^{a b}:=\mathbb{E}\left[\lambda^{a} \lambda^{b}\right]=1 / p\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle \tag{4.9}
\end{equation*}
$$
Note that $\rho, m^{a}, q^{a b}=O(1)$ due to eq. (3.2). This allow us to rewrite the average term in eq. (4.6) as:
$$
\begin{equation*}
\mathbb{E}_{(\boldsymbol{u}, \boldsymbol{v})}\left[P_{\star}(y \mid\langle\boldsymbol{\beta}, \boldsymbol{u}\rangle) \prod_{a=1}^{n} \psi\left(y \mid\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{v}\right\rangle\right)\right]=\mathbb{E}_{\left(\nu, \lambda^{1}, \ldots, \lambda^{s}\right)}\left[P_{\star}(y \mid \nu) \prod_{a=1}^{n} \psi\left(y \mid \lambda^{a}\right) \mid \boldsymbol{\beta}, \boldsymbol{\theta}^{a}\right] \tag{4.10}
\end{equation*}
$$
Putting together, this gives:
$$
\begin{equation*}
\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right]=\int_{\mathbb{R}^{d}} \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) \int_{\mathbb{R}^{p \times s}}\left(\prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right)\right) \Psi_{y}^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})^{n} \tag{4.11}
\end{equation*}
$$
where we introduced:
$$
\begin{equation*}
\Psi_{y}^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})=\int_{\mathbb{R}} \mathrm{d} y \mathbb{E}_{\left(\nu, \lambda^{1}, \ldots, \lambda^{s}\right)}\left[P_{\star}(y \mid \nu) \prod_{a=1}^{n} \psi\left(y \mid \lambda^{a}\right) \mid \boldsymbol{\beta}, \boldsymbol{\theta}^{a}\right] \tag{4.12}
\end{equation*}
$$

Remark 2. It is useful to stop at this point and reflect on what exactly we have achieved with this rewriting. Initially, we had an expectation of independent replicas of the system over the high-dimensional Gaussian covariances $(\boldsymbol{u}, \boldsymbol{v}) \in \mathbb{R}^{d+p}$ given by eq. (4.6). In eq. (4.11), we have traded this high-dimensional Gaussian expectation for a low-dimensional ${ }^{4}$ Gaussian expectation over the Gaussian local-fields $\left(\nu, \lambda^{1}, \ldots, \lambda^{s}\right) \in \mathbb{R}^{s+1}$. However, this low-dimensional expectation now correlates different replicas through the matrix $\boldsymbol{Q} \in \mathbb{R}^{s \times s}$.

This is a general pattern in replica computations: initially independent, replicas become correlated after the disorder average.

\subsection*{4.1.3 Step 3: Energy-entropy decomposition}

A close inspection of eq. (4.11) reveals that the dependency on the weights $\boldsymbol{\beta}, \boldsymbol{\theta}^{a}$ is only through the overlap parameters $\left(\rho, m^{a}, Q^{a b}\right)$. Indeed, this is the only source of correlation between the expression inside the brackets $\{\cdot\}^{n}$ and the expectation over $\boldsymbol{\beta}$ and $\boldsymbol{\theta}^{a}$. The goal of this step is to decouple these two terms.

Recall that $X \sim p$ is a random variable and $Y=f(X)$ for a deterministic function $f$, the density of $Y$ reads:
$$
\begin{equation*}
p(y)=\mathbb{E}_{x}\left[\delta(y-f(x)]=\int \mathrm{d} x p(x) \delta(y-f(x))\right. \tag{4.13}
\end{equation*}
$$
We now apply these identities over the overlaps, which are functions of the weights. This allow us to rewrite eq. (4.11) as:
$$
\begin{equation*}
\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right]=\int \mathrm{d} \rho \int \prod_{a=1}^{s} \mathrm{~d} m^{a} \int \prod_{a, b=1}^{s} \mathrm{~d} Q^{a b} V^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q}) \Psi_{y}^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})^{n} \tag{4.14}
\end{equation*}
$$
where:
$$
\begin{equation*}
V^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})=\mathbb{E}_{\boldsymbol{\beta}, \boldsymbol{\theta}^{1}, \ldots, \boldsymbol{\theta}^{s}}\left[\delta(\rho-1 / d\langle\boldsymbol{\beta}, \mathbf{\Psi} \boldsymbol{\beta}\rangle) \prod_{a=1}^{s} \delta\left(m^{a}-1 / \sqrt{p d}\left\langle\boldsymbol{\theta}^{a}, \mathbf{\Phi} \boldsymbol{\beta}\right\rangle\right) \prod_{a, b=1}^{s} \delta\left(Q^{a b}-1 / p\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle\right)\right] \tag{4.15}
\end{equation*}
$$
Note that $V^{(s)}$ is a volume term which counts how many configurations of $\boldsymbol{\beta}, \boldsymbol{\theta}^{1}, \ldots, \boldsymbol{\theta}^{s}$ there are with a given overlap $\rho, \boldsymbol{m}, \boldsymbol{Q}$, similar to the term $\Omega$ in eq. (2.7) of our analysis of the Curie-Weiss model in Section 2. Similarly, $\Psi_{y}^{(s)}$ can be interpreted as an energetic term, and eq. (4.14) as a decomposition of the free entropy in an energetic and an entropic contribution.

Just as in the Curie-Weiss model, we expect the number of configurations with a given overlap to be exponential in the dimensions $d, p$. Therefore, we seek an exponential representation $V^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q}) \sim$ $e^{p S(\rho, \boldsymbol{m}, \boldsymbol{Q})}$ where $S$ defines the entropy. For that, we use the Fourier representation of the $\delta$-function:
$$
\begin{equation*}
\delta(x-a)=\int \frac{\mathrm{d} k}{2 \pi} e^{-i k(x-a)} . \tag{4.16}
\end{equation*}
$$
To write:
$$
\begin{align*}
\delta(\rho-1 / d\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle) & =d \int \frac{\mathrm{~d} \hat{\rho}}{2 \pi} e^{-i \hat{\rho}(d \rho-\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle)} \\
\prod_{a=1}^{s} \delta\left(m^{a}-1 / \sqrt{p d}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Phi} \boldsymbol{\beta}\right\rangle\right) & =(d p)^{s / 2} \int \prod_{a=1}^{s} \frac{\mathrm{~d} \hat{m}^{a}}{2 \pi} e^{-i \sum_{a=1}^{s} \hat{m}^{a}\left(\sqrt{p d} m^{a}-\left\langle\boldsymbol{\theta}^{a}, \mathbf{\Phi} \boldsymbol{\beta}\right\rangle\right)} \\
\prod_{a, b=1}^{s} \delta\left(Q^{a b}-1 / p\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle\right) & =p^{s^{2}} \int \prod_{a, b=1}^{s} \frac{\mathrm{~d} \hat{Q}^{a b}}{2 \pi} e^{-i \sum_{a, b=1}^{s} \hat{Q}^{a b}\left(p Q^{a b}-\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle\right)} \tag{4.17}
\end{align*}
$$

\footnotetext{
${ }^{4}$ Recall we eventually want to take $s \rightarrow 0^{+}$
}

Therefore, up to multiplicative constants the volume term reads:
$$
\begin{align*}
V^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q}) \propto \int & \mathrm{d} \hat{\rho} e^{-i d \rho \hat{\rho}} \int \prod_{a=1}^{s} \mathrm{~d} \hat{m}^{a} e^{-i \sqrt{d p} \sum_{a=1}^{s} m^{a} \hat{m}^{a}} \int \mathrm{~d} \hat{Q}^{a b} e^{-i p \sum_{a, b=1}^{s} Q^{a b} \hat{Q}^{a b}} \times \\
& \quad \times \mathbb{E}_{\boldsymbol{\beta}, \boldsymbol{\theta}^{1}, \ldots, \boldsymbol{\theta}^{s}}\left[e^{i \hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle+i \sum_{a=1}^{s} \hat{m}^{a}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Phi} \boldsymbol{\beta}\right\rangle+i \sum_{a, b=1}^{s} \hat{Q}^{a b}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle}\right] \tag{4.18}
\end{align*}
$$
Putting together, this allow us to write eq. (4.14) as the integral over an exponential:
$$
\begin{equation*}
\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right] \propto \int \mathrm{d} \rho \mathrm{~d} \hat{\rho} \int \prod_{a=1}^{s} \mathrm{~d} m^{a} \mathrm{~d} \hat{m}^{a} \int \prod_{a, b=1}^{s} \mathrm{~d} Q^{a b} \mathrm{~d} \hat{Q}^{a b} e^{p \Phi^{(s)}(\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}})} \tag{4.19}
\end{equation*}
$$
with:
$$
\begin{equation*}
\Phi^{(s)}(\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}})=-\frac{1}{\gamma} \rho \hat{\rho}-\frac{1}{\sqrt{\gamma}} \sum_{a=1}^{s} m^{a} \hat{m}^{a}-\sum_{a, b=1}^{s} Q^{a b} \hat{Q}^{a b}+\alpha \Psi_{y}^{s}(\rho, \boldsymbol{m}, \boldsymbol{Q})+\Psi_{\theta}(\hat{\rho}, \hat{\boldsymbol{m}}, \hat{\boldsymbol{Q}}) \tag{4.20}
\end{equation*}
$$
where:
$$
\begin{equation*}
\alpha=n / p, \quad \gamma:=p / d \tag{4.21}
\end{equation*}
$$
and we have defined:
$$
\begin{align*}
& \Psi_{\theta}^{(s)}(\hat{\rho}, \hat{\boldsymbol{m}}, \hat{\boldsymbol{Q}})=\frac{1}{p} \int \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) \int \prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right)\left[e^{\hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle+\sum_{a=1}^{s} \hat{m}^{a}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Phi} \boldsymbol{\beta}\right\rangle+\sum_{a, b=1}^{s} \hat{Q}^{a b}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle}\right]  \tag{4.22}\\
& \Psi_{y}^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})=\int_{\mathbb{R}} \mathrm{d} y \int \mathrm{~d} \nu P_{\star}(y \mid \nu) \int \prod_{a=1}^{s} \mathrm{~d} \lambda^{a} \psi\left(y \mid \lambda^{a}\right) \mathcal{N}\left(\nu, \boldsymbol{\lambda} \mid \mathbf{0}_{s+1},\left[\begin{array}{cc}
\rho & \boldsymbol{m} \\
\boldsymbol{m}^{\top} & \boldsymbol{Q}
\end{array}\right]\right) \tag{4.23}
\end{align*}
$$

Note that going from eq. (4.18) to eq. (4.20), we made a change of variables $\hat{\rho} \leftarrow i \hat{\rho}, \hat{m}^{a} \leftarrow i \hat{m}^{a}$, $\hat{Q}^{a b} \leftarrow i \hat{Q}^{a b}$. Therefore, technically speaking the integrals over the conjugate variables $\left(\hat{\rho}, \hat{m}^{a}, \hat{Q}^{a b}\right)$ are over the imaginary axis $i \mathbb{R}$. This will not make a difference in what follows, and could be properly treated at the expense of a longer analysis.

\subsection*{4.1.4 Step 4: Saddle-point method}

Although it might seem at this point that with the rewriting in eq. (4.19) we have only made the problem more complicated by introducing integrals over the variables ( $\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}}$ ), as we will see now the strength of the method is that we will never have to compute these integrals. Indeed, under the assumption that eq. (3.2), all terms involved in eq. (4.20) are order one numbers and the dimensions $n, p, d$ only appear in eq. (4.20) through the ratios $\alpha=n / p$ and $\gamma=p / d$.

Therefore, in the scaling where the limit $p \rightarrow \infty$ in eq. (4.1) is taken with $\alpha, \gamma$ kept fixed (a.k.a. proportional scaling), thanks to the Saddle-point method the integrals in eq. (4.19) will be dominated by the configurations ( $\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}}$ ) that extremise the potential function $\Phi^{(s)}$. In other words, we have:
$$
\begin{equation*}
\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right] \underset{p \rightarrow \infty}{\sim} e^{p \Phi^{(s)}\left(\rho_{\star}, \hat{\rho}_{\star}, \boldsymbol{m}_{\star}, \hat{\boldsymbol{m}}_{\star}, \boldsymbol{Q}_{\star}, \hat{\boldsymbol{Q}}_{\star}\right)} \tag{4.24}
\end{equation*}
$$
where ( $\rho_{\star}, \hat{\rho}_{\star}, \boldsymbol{m}_{\star}, \hat{\boldsymbol{m}}_{\star}, \boldsymbol{Q}_{\star}, \hat{\boldsymbol{Q}}_{\star}$ ) are the solutions of:
$$
\begin{equation*}
\underset{\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}}}{\boldsymbol{\operatorname { e x t r }}}\left\{-\frac{1}{\gamma} \rho \hat{\rho}-\frac{1}{\sqrt{\gamma}} \sum_{a=1}^{s} m^{a} \hat{m}^{a}-\sum_{a, b=1}^{s} Q^{a b} \hat{Q}^{a b}+\alpha \Psi_{y}^{s}(\rho, \boldsymbol{m}, \boldsymbol{Q})+\Psi_{\theta}(\hat{\rho}, \hat{\boldsymbol{m}}, \hat{\boldsymbol{Q}})\right\} \tag{4.25}
\end{equation*}
$$
In other words, the potential function $\Phi^{(s)}$ is exactly the rate function we are after! Note that the overlaps ( $\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}}$ ) play an analogous role to the magnetisation in the Curie-Weiss model. Therefore, in principle this give us a clear path on how to compute the free entropy: we first solve the extremisation problem in eq. (4.25) and then take the limit $s \rightarrow 0^{+}$. However, the problem is that it is not clear how to solve eq. (4.25) in general. This seems to leave us in an impasse: did we just rewrote an initially hard problem in terms of another one?

When applying the saddle-point method with $p \rightarrow \infty$, we need to assume the limit of the entropic potential eq. (4.48) exists. This will be the cases in all particular examples we will look later, and can be justified ad hoc.

\subsection*{4.1.5 Step 5: Replica symmetry}

Since the extremisation problem in eq. (4.25) cannot be solved explicitly, taking the $s \rightarrow 0^{+}$limit requires making assumptions on the shape of the solution. At this point, we follow a standard idea in physics, which consists of searching for particular classes of solution to the problem based on our intuition. The overlaps ( $\rho, \hat{\rho}, \boldsymbol{m}, \hat{\boldsymbol{m}}, \boldsymbol{Q}, \hat{\boldsymbol{Q}}$ ) quantify how independent samples from the posterior distribution are correlated, and therefore their shape encode the geometry of the high-dimensional measure. Therefore, in the physics jargon we need an ansatz that translates how we expect the measure to look like.

The simplest such ansatz is replica symmetry: ${ }^{5}$
$$
\begin{array}{ll}
m^{a}=m & \hat{m}^{a}=\hat{m} \\
Q^{a b}=\left\{\begin{array}{lll}
r & \text { for } a=b \\
q & \text { for } a \neq b
\end{array},\right. & \hat{Q}^{a b}=\left\{\begin{array}{ll}
-\frac{1}{2} \hat{r} & \text { for } a=b \\
\frac{1}{2} \hat{q} & \text { for } a \neq b
\end{array},\right. \tag{4.26}
\end{array}
$$
In words, replica symmetry states that in the limit $d \rightarrow \infty$ the overlap between two independent samples of the posterior distribution $\boldsymbol{\theta}^{1}, \boldsymbol{\theta}^{2} \sim P(\boldsymbol{\theta} \mid \mathcal{D})$ will concentrate at a single value $q$.
- Replica symmetry will not hold in general. In particular, for some problems it can hold in a range of parameters, but not for others. There is a well-defined recipe in statistical physics to check when replica symmetry holds and to deal with cases which are not replica symmetric, known as the replica symmetry breaking scheme (Mézard et al., 1987).

There are two particular sub-classes of the model above for which replica symmetry can be proved to hold:
\begin{itemize}
\item[(a)] In the Bayes-optimal scenario discussed in example 1. This is a consequence of the Nishimori identities eq. (3.7), see (Barbier et al., 2019; Barbier and Panchenko, 2022) for a formal proof.
\item[(b)] In convex optimisation problems, such as empirical risk minimisation example 2 with convex empirical risk and for and maximum likelihood estimation example 3 with log-concave likelihood, replica symmetry holds due to the convexity of the problem (Loureiro et al., 2021).
\end{itemize}
From now on we now assume we are in one of these scenarios.

\footnotetext{
${ }^{5}$ Note the factor $-\frac{1}{2}$ in $\hat{r}$ is just for convenience.
}

Trace terms - We start by looking at the simplest terms, the sums in eq. (4.25). Under the replica symmetric assumption, we have:
$$
\begin{align*}
& \sum_{a=1}^{s} \hat{m}^{a} m^{a}=s \hat{m} h \\
& \sum_{a, b=1}^{s} \hat{Q}^{a b} Q^{a b}=\sum_{a=1}^{s} \hat{Q}^{a a} Q^{a a}+\sum_{a \neq b}^{s} \hat{Q}^{a b} Q^{a b}=-\frac{s}{2} \hat{r} r+\frac{s(s-1)}{2} \hat{q} q \tag{4.27}
\end{align*}
$$
Therefore, these are easy terms to take the limit.

Entropic potential - Consider now the entropic potential eq. (4.48). First, note we can write:
$$
\begin{align*}
\sum_{a, b=1}^{s} \hat{Q}^{a b}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle & =-\frac{\hat{r}}{2} \sum_{a=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{a}\right\rangle+\frac{\hat{q}}{2} \sum_{a \neq b}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle  \tag{4.28}\\
& =-\frac{\hat{r}+\hat{q}}{2} \sum_{a=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{a}\right\rangle+\frac{\hat{q}}{2} \sum_{a, b}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle \tag{4.29}
\end{align*}
$$
where in the second equality we have added and subtracted the diagonal. Therefore:
$$
\begin{align*}
\Psi_{\theta} & =\frac{1}{p} \int \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{\hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle} \int \prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right) e^{\hat{m} \sum_{a=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Phi} \boldsymbol{\beta}\right\rangle-\frac{r+\hat{q}}{2} \sum_{a=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{a}\right\rangle+\frac{\hat{q}}{2} \sum_{a, b=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle}  \tag{4.30}\\
& =\frac{1}{p} \int \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{\hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle} \int\left[\prod_{a=1}^{s} \mathrm{~d} \boldsymbol{\theta}^{a} \varphi\left(\boldsymbol{\theta}^{a}\right) e^{\hat{m}^{s}\left\langle\boldsymbol{\theta}^{a}, \mathbf{\Phi} \boldsymbol{\beta}\right\rangle-\frac{\hat{r}+\hat{q}}{2}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{a}\right\rangle}\right] e^{\frac{\hat{q}}{2} \sum_{a, b=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle} \tag{4.31}
\end{align*}
$$
Note that all terms factorise over the replica indices, except the last. To factorise it, we use a common trick in physics known as the Hubbard-Stratonovich transformation:
$$
\begin{equation*}
e^{\frac{\hat{q}}{2} \sum_{a, b=1}^{s}\left\langle\boldsymbol{\theta}^{a}, \boldsymbol{\Omega} \boldsymbol{\theta}^{b}\right\rangle}=\mathbb{E}_{\boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}_{p}, \boldsymbol{I}_{p}\right)}\left[e^{\sqrt{\hat{q}} \sum_{a=1}^{s}\left\langle\boldsymbol{\xi}, \boldsymbol{\Omega}^{1 / 2}, \boldsymbol{\theta}^{a}\right\rangle}\right] \tag{4.32}
\end{equation*}
$$
where $\boldsymbol{\Omega}^{1 / 2}$ is the matrix square-root of $\boldsymbol{\Omega}$. ${ }^{6}$ Putting together, we have:
$$
\begin{equation*}
\Psi_{\theta}^{(s)}=\frac{1}{p} \int \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{\hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle} \mathbb{E}_{\boldsymbol{\xi}}\left(\int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{\hat{r}+\hat{q}}{2}\langle\boldsymbol{\theta}, \boldsymbol{\Omega} \boldsymbol{\theta}\rangle+\hat{m}\langle\boldsymbol{\theta}, \Phi \boldsymbol{\beta}\rangle+\sqrt{q}\left\langle\boldsymbol{\xi}, \boldsymbol{\Omega}^{1 / 2} \boldsymbol{\theta}\right\rangle}\right)^{s} \tag{4.33}
\end{equation*}
$$

Energetic potential - For the energetic potential in eq. (4.49), we need to decouple a Gaussian distribution with the following block covariance matrix:
$$
\begin{equation*}
\boldsymbol{\Sigma}=\left[\begin{array}{cc}
\rho & \boldsymbol{m} \\
\boldsymbol{m}^{\top} & \boldsymbol{Q}
\end{array}\right]=\left[\begin{array}{cc}
\rho & m \mathbf{1}_{s} \\
m \mathbf{1}_{s}^{\top} & (r-q) \boldsymbol{I}_{s}+q \mathbf{1}_{s} \mathbf{1}_{s}^{\top}
\end{array}\right] \tag{4.34}
\end{equation*}
$$

Exercise 2. (a) Using the block inversion formula eq. (B.4), show that we have:
$$
\begin{equation*}
\boldsymbol{\Sigma}^{-1}=\left[\begin{array}{cc}
\tilde{\rho} & \tilde{m} \mathbf{1}_{s} \\
\tilde{m} \mathbf{1}_{s}^{\top} & (\tilde{r}-\tilde{q}) \boldsymbol{I}_{s}+\tilde{q} \mathbf{1}_{s} \mathbf{1}_{s}^{\top}
\end{array}\right] \tag{4.35}
\end{equation*}
$$
with:
$$
\begin{align*}
\tilde{\rho} & =\left(\rho-\frac{s m^{2}}{r+(s-1) q}\right)^{-1}, & \tilde{r} & =\frac{1}{r-q}\left(1+\frac{m^{2}-\rho q}{\rho(r+(s-1) q)-s m^{2}}\right) \\
\tilde{m} & =-\frac{m}{\rho(r+(s-1) q)-s m^{2}}, & \tilde{q} & =\frac{1}{r-q} \frac{m^{2}-\rho q}{\rho(r+(s-1) q)-s m^{2}} \tag{4.36}
\end{align*}
$$

\footnotetext{
${ }^{6}$ Note this is well defined since $\boldsymbol{\Omega}$ is positive semi-definite.
}
\begin{itemize}
\item[(b)] Show that:
$$
\begin{equation*}
\operatorname{det} \boldsymbol{\Sigma}=(r-q)^{s-1}\left(\rho(r+(s-1) q)-s m^{2}\right) \tag{4.37}
\end{equation*}
$$
\item[(c)] By using a Hubbard-Stratonovich transformation, show that you can write:
$$
\begin{align*}
\Psi_{y}^{(s)}(\rho, \boldsymbol{m}, \boldsymbol{Q})= & \log \int \mathrm{d} y \int \mathrm{~d} \nu P_{\star}(y \mid \nu) e^{-\frac{\tilde{\rho}}{2} \nu^{2}}\left(\int \mathrm{~d} \lambda \psi(y \mid \lambda) e^{-\frac{\tilde{r}-\tilde{q}}{2} \lambda^{2}+(\sqrt{-\tilde{q}} \eta+\tilde{m} \nu) \lambda}\right)^{s} \\
& -\frac{1}{2} \log \operatorname{det}(2 \pi \boldsymbol{\Sigma}) \tag{4.38}
\end{align*}
$$
\end{itemize}

\subsection*{4.1.6 Step 6: Taking the limits}

Now that all the dependency in $s$ is explicit, we can proceed in taking the $s \rightarrow 0^{+}$limit. First, note that at zeroth order we have:
$$
\begin{equation*}
\Phi^{(s)}=-\frac{1}{\gamma} \rho \hat{\rho}+\frac{1}{p} \int \mathrm{~d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{\hat{\rho}\langle\boldsymbol{\beta}, \boldsymbol{\Psi} \boldsymbol{\beta}\rangle}+O(s) \tag{4.39}
\end{equation*}
$$
But $Z_{d}^{0}=1$, and therefore by consistency we must have $\lim _{s \rightarrow 0^{+}} \Phi^{(s)}=0$. This implies that $\hat{\rho}=0$, which due to the extremisation in eq. (4.25) fixes the constraint:
$$
\begin{equation*}
\rho=\lim _{d \rightarrow \infty} \frac{1}{d} \mathbb{E}_{\boldsymbol{\beta}}[\langle\boldsymbol{\beta}, \mathbf{\Psi} \boldsymbol{\beta}\rangle] . \tag{4.40}
\end{equation*}
$$
This is nothing but our original definition of $\rho$. Therefore, consistency implies $\rho$ is not a fluctuating variable but simply a constant. We can now move to the first order terms. First, taking the limit on the entropy term:
$$
\begin{equation*}
\Phi_{\theta}:=\lim _{s \rightarrow 0^{+}} \partial_{s} \Psi_{\theta}^{(s)}=\frac{1}{p} \mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}} \log \int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{\hat{r}+\hat{q}}{2}\langle\boldsymbol{\theta}, \boldsymbol{\Omega} \boldsymbol{\theta}\rangle+\hat{m}\langle\boldsymbol{\theta}, \Phi \boldsymbol{\beta}\rangle+\sqrt{q}\left\langle\boldsymbol{\xi}, \boldsymbol{\Omega}^{1 / 2} \boldsymbol{\theta}\right\rangle} \tag{4.41}
\end{equation*}
$$

Exercise 3. (a) show that:
$$
\begin{align*}
\Phi_{y}:=\lim _{s \rightarrow 0^{+}} \partial_{s} \Psi_{y}^{(s)}=\mathbb{E}_{\eta} & \int \mathrm{d} y \int \frac{\mathrm{~d} \nu}{\sqrt{2 \pi}} e^{-\frac{1}{2} \nu^{2}} P_{\star}(y \mid \rho \nu) \log \int \frac{\mathrm{d} \lambda}{2 \pi} e^{-\frac{1}{2} \frac{\lambda^{2}}{r-q}+\left(m \nu+\sqrt{q-\frac{m^{2}}{\rho}} \eta\right) \frac{\lambda}{r-q}} \psi(y \mid \lambda) \\
& -\frac{1}{2} \frac{q}{r-q} \tag{4.42}
\end{align*}
$$
Be careful since the exponential inside the $(\cdot)^{s}$ is also a function of $s$.
\begin{itemize}
\item[(b)] By making a change of variables, show we can also write the above in the following symmetric form:
$$
\begin{equation*}
\Phi_{y}(m, q, r)=\lim _{s \rightarrow 0^{+}} \partial_{s} \Psi_{y}^{(s)}=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) \log Z_{y}(y, \sqrt{q} \eta, r-q) \tag{4.43}
\end{equation*}
$$
with $\eta \sim \mathcal{N}(0,1)$ and:
$$
\begin{equation*}
Z_{y}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}[\psi(y \mid z)], \quad Z_{\star}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}\left[P_{\star}(y \mid z)\right] \tag{4.44}
\end{equation*}
$$
\item[(c)] Similarly, show that with a change of variables we can also write the entropic potential in the following symmetric form:
$$
\begin{equation*}
\Phi_{\theta}(\hat{m}, \hat{q}, \hat{r})=\frac{1}{p} \mathbb{E}_{\boldsymbol{\xi}}\left[Z_{\boldsymbol{\beta}}\left(\hat{m}(\hat{q} \boldsymbol{\Omega})^{-1 / 2} \boldsymbol{\xi}, \hat{m}^{2}(\hat{q} \boldsymbol{\Omega})^{-1}\right) \log Z_{\boldsymbol{\theta}}\left((\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi},(\hat{r}+\hat{q}) \boldsymbol{\Omega}\right)\right] \tag{4.45}
\end{equation*}
$$
with $\boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{p}\right)$ and:
$$
\begin{equation*}
\mathcal{Z}_{\boldsymbol{\beta}}(\boldsymbol{b}, \boldsymbol{A})=\int \mathrm{d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{-\frac{1}{2}\langle\boldsymbol{\beta}, \boldsymbol{A} \boldsymbol{\beta}\rangle+\langle\boldsymbol{b}, \boldsymbol{\beta}\rangle}, \quad \mathcal{Z}_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A})=\int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{1}{2}\langle\boldsymbol{\theta}, \boldsymbol{A} \boldsymbol{\theta}\rangle+\langle\boldsymbol{b}, \boldsymbol{\theta}\rangle} \tag{4.46}
\end{equation*}
$$
\end{itemize}

\subsection*{4.2 Replica symmetric free entropy}

Putting together the different pieces from the previous sessions, we can conclude that in the high-dimensional limit $p \rightarrow \infty$, the replica symmetric free entropy density can be written as:
$$
\begin{equation*}
\phi=\lim _{p \rightarrow \infty} \frac{1}{p} \mathbb{E} \log Z_{d}=\underset{\substack{m, q, r \\ \hat{m}, \hat{q}, \hat{r}}}{\operatorname{extr}} \Phi:=\left\{-\frac{1}{\sqrt{\gamma}} m \hat{m}+\frac{1}{2} q \hat{q}+\frac{1}{2} r \hat{r}+\alpha \Phi_{y}(m, q, r)+\Phi_{\theta}(\hat{m}, \hat{q}, \hat{r})\right\} \tag{4.47}
\end{equation*}
$$
with:
$$
\begin{align*}
& \Phi_{\theta}(\hat{m}, \hat{q}, \hat{r})=\lim _{p \rightarrow \infty} \frac{1}{p} \mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}} \log \int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{\hat{r}+\hat{q}}{2}\langle\boldsymbol{\theta}, \boldsymbol{\Omega} \boldsymbol{\theta}\rangle+\hat{m}\langle\boldsymbol{\theta}, \Phi \boldsymbol{\beta}\rangle+\sqrt{\hat{q}}\left\langle\boldsymbol{\xi}, \boldsymbol{\Omega}^{1 / 2} \boldsymbol{\theta}\right\rangle}  \tag{4.48}\\
& \Phi_{y}(m, q, r)=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) \log Z_{y}(y, \sqrt{q} \eta, r-q) \tag{4.44}
\end{align*}
$$
where $\eta \sim \mathcal{N}(0,1), \boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{p}\right)$ and $\boldsymbol{\beta} \sim P_{\boldsymbol{\beta}}$, all independent and the effective partition functions $Z_{y / \star}$ are defined in eq. (4.44).
Remark 3. The variables $r, \hat{r}$ only appear in eq. (4.47) through the combinations $r-q$ and $\hat{r}+\hat{q}$. Therefore, it is common to define $v=r-q$ and $\hat{v}=\hat{r}+\hat{q}$ and rewrite:
$$
\begin{equation*}
\phi=\underset{\substack{m, q, v \\ \hat{m}, \hat{q}, \hat{v}}}{\operatorname{ext}}\left\{-\frac{1}{\sqrt{\gamma}} m \hat{m}+\frac{1}{2} v \hat{v}+\frac{1}{2}(q \hat{v}-v \hat{q})+\alpha \Phi_{y}(m, q, v)+\Phi_{\theta}(\hat{m}, \hat{q}, \hat{v})\right\} \tag{4.50}
\end{equation*}
$$
The variable $v$ has also a more natural interpretation as the normalised variance of the posterior distribution. Indeed, letting $\boldsymbol{\theta} \sim P(\boldsymbol{\theta} \mid \mathcal{D})$, and denoting the average with respect to the posterior $P(\boldsymbol{\theta} \mid \mathcal{D})$ with brackets $\langle\cdot\rangle$ :
$$
\begin{equation*}
\lim _{p \rightarrow \infty} \frac{1}{p} \operatorname{Var}(\boldsymbol{\theta})=\lim _{p \rightarrow \infty} \frac{1}{p}\left[\left\langle\|\boldsymbol{\theta}\|_{2}^{2}\right\rangle-\|\langle\boldsymbol{\theta}\rangle\|_{2}^{2}\right]=r-q:=v \tag{4.51}
\end{equation*}
$$

Let's stop to contemplate what we have achieved. We have reduced the computation of the logarithm of a high-dimensional integral to a low-dimensional extremisation problem over 6 variables $(m, q, r, \hat{m}, \hat{q}, \hat{r})$, under (almost) arbitrary prior $P_{\boldsymbol{\beta}}, \varphi$ and likelihood $P_{\star}, \psi$ functions, covering problems that go from empirical risk minimisation to Bayesian inference. Deriving a formula with such a scope is a quite remarkable achievement. Indeed, none of the rigorous constructive methods available in the literature - such as interpolation or CGMT - cover all these different settings under the same method.
Remark 4. The replica method involve a series of manipulations which might leave a mathematician uncomfortable. Most of them can be made properly justified with some additional work, except for two of them:
\begin{itemize}
\item[-] The exchange of the $p \rightarrow \infty$ and the $s \rightarrow 0^{+}$limit when we applied the saddle-point method in eq. (4.24)
\item[-] The fact that we computed the moments $\mathbb{E}_{\mathcal{D}}\left[Z_{d}^{s}\right]$ only for integers values of $s \in \mathbb{N}$, and then (carelessly) analytically continued to $s \in \mathbb{R}_{+}$to take the $s \rightarrow 0^{+}$limit.
\end{itemize}
These are the main reasons why it remains a heuristic tool and not a rigorous method.
Remark 5. The saddle-point method only give us an extremiser, and does not specify whether they are minima or maxima of the potential function. In particular problems where replica symmetry holds and a rigorous proof for this formula are available, such as Bayes-optimal estimation with isotropic covariates (Barbier et al., 2019) or convex empirical risk minimisation with convex risk (Loureiro et al., 2021), it can be shown that the extremisation problem take the form of sup inf problem:
$$
\begin{equation*}
\phi=\sup _{q, m, r \in \mathbb{R}_{+}} \inf _{\hat{m}, \hat{q}, \hat{v} \in \mathbb{R}_{+}} \Phi(m, q, v, \hat{m}, \hat{q}, \hat{v}) \tag{4.55}
\end{equation*}
$$

\subsection*{4.3 Self-consistent equations}

By definition, extremisers $\left(m_{\star}, q_{\star}, r_{\star}, \hat{m}_{\star}, \hat{q}_{\star}, \hat{r}_{\star}\right) \in \mathbb{R}_{+}^{6}$ of the potential in equation eq. (4.50) are zerogradient points:
$$
\begin{equation*}
\nabla_{(m, q, v, \hat{m}, \hat{q}, \hat{v})} \Phi \stackrel{!}{=} 0 \tag{4.53}
\end{equation*}
$$
This leads to the following equations:
$$
\begin{equation*}
\left\{\begin{array}{l}
v=2 \partial_{\hat{q}} \Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v}) \\
q=-2\left(\partial_{\hat{q}} \Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v})+\partial_{\hat{v}} \Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v})\right) \\
m=\sqrt{\gamma} \partial_{\hat{m}} \Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v})
\end{array}, \quad\left\{\begin{array}{l}
\hat{v}=-2 \alpha \partial_{q} \Phi_{y}(m, q, v) \\
\hat{q}=2 \alpha\left(\partial_{v} \Phi_{y}(m, q, v)-\partial_{q} \Phi_{y}(m, q, v)\right) \\
\hat{m}=\sqrt{\gamma} \partial_{m} \Phi_{y}(m, q, v)
\end{array}\right.\right. \tag{4.54}
\end{equation*}
$$
Although more cumbersome, the self-consistent equations above are of similar spirit to the self-consistent equation $m=\tanh (\beta(m+h))$ we found for the magnetisation in the Curie-Weiss model in Section 2.

Exercise 4. 1. From the symmetric form in eq. (4.43), show that the self-consistent equations for the conjugate variables can be explicitly written as:
$$
\begin{align*}
& \hat{v}=-\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) \partial_{\omega} f_{y}(y, \sqrt{q} \eta, v)  \tag{4.55}\\
& \hat{q}=\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v)^{2}  \tag{4.56}\\
& \hat{m}=\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v) \tag{4.57}
\end{align*}
$$
where:
$$
\begin{equation*}
f_{y}(y, \omega, v)=\partial_{\omega} \log Z_{y}(y, \omega, v) \tag{4.58}
\end{equation*}
$$
with $Z_{\star / y}(y, \omega, v)$ defined in eq. (4.44).
\begin{itemize}
\item[2.] Similarly, show that the self-consistent equations for the overlaps can be written as:
$$
\begin{align*}
v & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\boldsymbol{\nabla}_{\boldsymbol{b}} \cdot \boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{v} \boldsymbol{\Omega}\right)\right]  \tag{4.59}\\
q & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\left\|\boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{v} \boldsymbol{\Omega}\right)\right\|_{2}^{2}\right]  \tag{4.60}\\
m & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\left\langle\boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{v} \boldsymbol{\Omega}\right), \boldsymbol{\beta}\right\rangle\right] \tag{4.61}
\end{align*}
$$
where:
$$
\begin{equation*}
\boldsymbol{f}_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A})=\nabla_{\boldsymbol{b}} \log Z_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A}) \tag{4.62}
\end{equation*}
$$
with $Z_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A})$ defined in eq. (4.46).
\end{itemize}

Solving self-consistent equations numerically - Except for very particular cases the self-consistent equations eq. (4.54) do not admit an explicit closed-form solution, and most of the times we look for solutions numerically. The most common approach to solve these equations numerically consists of iteratively applying them $x^{t+1}=f\left(x^{t}\right)$ from an initial condition $x^{0}$.
- When the map $f(x)$ is contractive $f\left(x^{t}\right)<f\left(x^{t+1}\right)$, we are guaranteed to find a unique solution to the equation $x^{t+1}=f\left(x^{t}\right)$, independently from $x^{0}$. Note this is intimately connected to
the convexity of the free entropy potential $\Phi$ in the extremisation problem in eq. (4.47). However, in general the potential will not be a convex function of the overlaps parameters, and therefore the solution is not guaranteed to be unique. In fact, since the equations eq. (4.47) are derived from gradient descent on $\Phi$, in case $\Phi$ is not convex the iterative solution will converge to the closest extremal point. As we discussed in the context of the Curie-Weiss model in Section 2, the existence of different extremal points of $\Phi$ is closely related to the existence of phase transitions in the problem.

\subsection*{4.4 Case study 1: Bayes-optimal inference}

We now turn our attention to particular cases where the free entropy potential and the self-consistent equations can be further simplified. The first example if Bayes-optimal inference, which we introduced in Example 1. Recall that in this case we have $p=d, \boldsymbol{v}=\boldsymbol{u} \in \mathbb{R}^{d}$ and matched likelihood and priors:
$$
\begin{equation*}
\varphi=P_{\boldsymbol{\beta}}, \quad \psi=P_{\star} . \tag{4.63}
\end{equation*}
$$
In this case, applying the Nishimori identity eq. (3.7) to the overlaps imply:
$$
\begin{equation*}
q=m, \quad \hat{q}=\hat{m}, \quad v=\rho-m, \quad \hat{v}=\hat{q} . \tag{4.64}
\end{equation*}
$$
such that the only two independent variables $m, \hat{m}$. The free entropy extremisation problem simplifies to:
$$
\begin{equation*}
\phi=\underset{m, \hat{m}}{\operatorname{extr}}\left\{-m \hat{m}+\alpha \Phi_{y}(m)+\Phi_{\boldsymbol{\theta}}(m)\right\} \tag{4.65}
\end{equation*}
$$
with:
$$
\begin{align*}
& \Phi_{y}(m)=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}(y, \sqrt{q} \eta, \rho-m) \log Z_{\star}(y, \sqrt{q} \eta, \rho-m)  \tag{4.66}\\
& \Phi_{\boldsymbol{\theta}}(\hat{m})=\mathbb{E}_{\eta, \boldsymbol{\beta}} \log Z_{\boldsymbol{\beta}}\left(\hat{m} \boldsymbol{\Omega} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{m} \boldsymbol{\Omega}\right) \tag{4.67}
\end{align*}
$$
where $\eta \sim \mathcal{N}(0,1), \boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{d}\right)$ and:
$$
\begin{equation*}
Z_{\star}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}\left[P_{\star}(y \mid z)\right], \quad Z_{\boldsymbol{\beta}}(\boldsymbol{b}, \boldsymbol{A})=\int \mathrm{d} \boldsymbol{\beta} P_{\boldsymbol{\beta}}(\boldsymbol{\beta}) e^{-\frac{1}{2}\langle\boldsymbol{\beta}, \boldsymbol{A} \boldsymbol{\beta}\rangle+\langle\boldsymbol{b}, \boldsymbol{\beta}\rangle} \tag{4.68}
\end{equation*}
$$
Therefore, the self-consistent equations eq. (4.54) also reduce to:
$$
\begin{align*}
& \hat{m}=\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}(y, \sqrt{m} \eta, \rho-m) f_{\star}(y, \sqrt{m} \eta, \rho-m)  \tag{4.69}\\
& m=\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\left\langle\boldsymbol{f}_{\boldsymbol{\beta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{m} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{m} \boldsymbol{\Omega}\right), \boldsymbol{\beta}\right\rangle\right] \tag{4.70}
\end{align*}
$$
The free entropy and self-consistent equations for Bayes-optimal estimation were first derived in the isotropic case $\boldsymbol{\Omega}=\boldsymbol{I}_{p}$ for the linear likelihood $P_{\star}(y \mid z)=\mathcal{N}\left(y \mid z, \sigma^{2}\right)$ in (Krzakala et al., 2012a,b), and later generalised and rigorously proven by (Barbier et al., 2019). This was extended in (Clarté et al., 2023) to the non-isotropic case.

\subsection*{4.5 Case study 2: Empirical risk minimisation}

Consider now the empirical risk minimisation case with convex loss function $\ell$ and penalty $r$, introduced in Example 2. In this case, we have:
$$
\begin{equation*}
\varphi(\boldsymbol{\theta})=e^{\beta r(\boldsymbol{\theta})}, \quad \psi(y \mid z)=e^{\beta \ell(y, z)} . \tag{4.71}
\end{equation*}
$$
and our interest is in the case where $\beta \rightarrow \infty$, where the posterior shrinks to the (unique) empirical risk minimiser. Focusing on the energetic terms, note that we have:
$$
\begin{equation*}
Z_{y}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}\left[P_{y}(y \mid z)\right]=\int \frac{\mathrm{d} z}{\sqrt{2 \pi v}} e^{-\frac{(z-\omega)^{2}}{2 v}-\beta \ell(y, z)} \tag{4.72}
\end{equation*}
$$
To take the limit $\beta \rightarrow \infty$, we need to know how the parameters $(m, q, v, \hat{m}, \hat{q}, \hat{v}) \in \mathbb{R}_{+}^{6}$ scale with $\beta$. We posit the following scaling:
$$
\begin{align*}
& v=\frac{v_{0}}{\beta}, \quad q=q_{0}, \quad m=m_{0}  \tag{4.73}\\
& \hat{v}=\beta \hat{v}_{0}, \quad \hat{q}=\beta^{2} \hat{q}_{0}, \quad \hat{m}=\beta \hat{m}_{0} \tag{4.74}
\end{align*}
$$
where $\left(m_{0}, q_{0}, v_{0}, \hat{m}_{0}, \hat{q}_{0}, \hat{v}_{0}\right)$ are do not scale with $\beta$. Note that the scaling of the overlaps are intuitive: since $v$ is the asymptotic value of the variance of the posterior (see Remark 3) and the posterior shrinks as $\beta \rightarrow \infty$, it is reasonable that it vanishes with $\beta$. On the same note, we expect $q, m$ to not scale with $\beta$, since they parametrise the norm and correlation of a typical sample of the posterior with the signal. The scalings for the conjugate variables can then be found by inspection of the self-consistent equations eq. (4.55). With these in hand, we note that:
$$
\begin{equation*}
Z_{y}(y, \sqrt{q} \eta, v)=\int \frac{\mathrm{d} z}{\sqrt{2 \pi v_{0} / \beta}} e^{-\beta\left(\frac{\left(z-\sqrt{q_{0}} \eta\right)^{2}}{2 v_{0}}+\ell(y, z)\right)} \tag{4.75}
\end{equation*}
$$
Applying Laplace's method, we have:
$$
\begin{equation*}
Z_{y}(y, \sqrt{q} \eta, v) \underset{\beta \rightarrow \infty}{\sim} e^{-\beta \mathcal{M}_{v_{0} \ell(y, j}\left(\sqrt{q_{0}} \eta\right)} \tag{4.76}
\end{equation*}
$$
where $\mathcal{M}_{\tau f}(x)$ is the Moreau envelope:
$$
\begin{equation*}
\mathcal{M}_{\tau f}(x)=\min _{z \in \mathbb{R}}\left\{\frac{(z-x)^{2}}{2 \tau}+\ell(y, z)\right\} \tag{4.77}
\end{equation*}
$$
Inserting this in the energetic potential eq. (4.49):
$$
\begin{equation*}
\Phi_{y}(m, q, r) \underset{\beta \rightarrow \infty}{\sim}-\beta \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m_{0}}{\sqrt{q_{0}}} \eta, \rho-\frac{m_{0}^{2}}{q_{0}}\right) \mathcal{M}_{v_{0} \ell(y,)}\left(\sqrt{q_{0}} \eta\right) \tag{4.78}
\end{equation*}
$$
The entropic term requires a bit more work. First, we complete the squares and write:
$$
\begin{equation*}
Z_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A})=e^{-\frac{1}{2}\left\langle\boldsymbol{b}, \boldsymbol{A}^{-1} \boldsymbol{b}\right\rangle} \int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{1}{2}\left\|\boldsymbol{A}^{1 / 2} \boldsymbol{\theta}-\boldsymbol{A}^{-1 / 2} \boldsymbol{b}\right\|_{2}^{2}} \tag{4.79}
\end{equation*}
$$
Since in eq. (4.49) we need to evaluate:
$$
\begin{align*}
\boldsymbol{b} & =\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}=\beta\left(\hat{m}_{0} \boldsymbol{\beta}+\left(\hat{q}_{0} \boldsymbol{\Omega}\right)^{1 / 2} \boldsymbol{\xi}\right):=\beta \boldsymbol{b}_{0} \\
\boldsymbol{A} & =\hat{v} \boldsymbol{\Omega}=\beta\left(\hat{v}_{0} \boldsymbol{\Omega}\right):=\beta \boldsymbol{A}_{0} \tag{4.80}
\end{align*}
$$
therefore:
$$
\begin{align*}
Z_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{\beta / 2} \boldsymbol{\xi}, \hat{q} \boldsymbol{\Omega}\right) & =e^{-\frac{1}{2}\left\langle\boldsymbol{b}_{0}, \boldsymbol{A}_{0}^{-1} \boldsymbol{b}_{0}\right\rangle} \int \mathrm{d} \boldsymbol{\theta} e^{-\beta\left(r(\boldsymbol{\theta})+\frac{1}{2}\left\|\boldsymbol{A}_{0}^{1 / 2} \boldsymbol{\theta}-\boldsymbol{A}_{0}^{-1 / 2} \boldsymbol{b}\right\|_{2}^{2}\right)}  \tag{4.81}\\
& \underset{\beta \rightarrow \infty}{\sim} e^{-\frac{\beta}{2}\left\langle\boldsymbol{b}_{0}, \boldsymbol{A}_{0}^{-1} \boldsymbol{b}_{0}\right\rangle} e^{-\beta \mathcal{M}_{r\left(\boldsymbol{A}_{0}^{-1 / 2} \cdot\right)}\left(\boldsymbol{A}_{0}^{-1 / 2} \boldsymbol{b}_{0}\right)} \tag{4.82}
\end{align*}
$$
where $\mathcal{M}_{\tau f}(\boldsymbol{x})$ is the vector valued Moreau envelope:
$$
\begin{equation*}
\mathcal{M}_{\tau f}(\boldsymbol{x})=\min _{\boldsymbol{z} \in \mathbb{R}^{p}}\left\{-\frac{1}{2 \tau}\|\boldsymbol{z}-\boldsymbol{x}\|_{2}^{2}+f(\boldsymbol{z})\right\} \tag{4.83}
\end{equation*}
$$
Inserting this in the entropic potential eq. (4.48):
$$
\begin{align*}
\Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v}) \underset{\beta \rightarrow \infty}{\sim} & -\frac{\beta}{p} \mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\mathcal{M}_{r\left(\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1 / 2} \cdot\right)}\left(\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1 / 2}\left(\left(\hat{q}_{0} \boldsymbol{\Omega}\right)^{1 / 2} \boldsymbol{\xi}+\hat{m}_{0} \boldsymbol{\beta}\right)\right)\right] \\
& -\frac{\beta}{2 p} \mathbb{E}_{\boldsymbol{\beta}, \boldsymbol{\xi}}\left[\left\langle\left(\hat{q}_{0} \boldsymbol{\Omega}\right)^{1 / 2} \boldsymbol{\xi}+\hat{m}_{0} \boldsymbol{\beta},\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1}\left(\left(\hat{q}_{0} \boldsymbol{\Omega}\right)^{1 / 2} \boldsymbol{\xi}+\hat{m}_{0} \boldsymbol{\beta}\right)\right]\right.  \tag{4.84}\\
= & -\frac{\beta}{p} \mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\mathcal{M}_{r\left(\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1 / 2} \cdot\right)}\left(\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1 / 2}\left(\left(\hat{q}_{0} \boldsymbol{\Omega}\right)^{1 / 2} \boldsymbol{\xi}+\hat{m}_{0} \boldsymbol{\beta}\right)\right)\right] \\
& -\frac{\beta}{2}\left(\frac{\hat{q}_{0}}{\hat{v}_{0}}+\frac{\hat{m}_{0}^{2}}{\hat{v}_{0}} \mathbb{E}_{\boldsymbol{\beta}}\left[\frac{\left\langle\boldsymbol{\beta}, \boldsymbol{\Omega}^{-1} \boldsymbol{\beta}\right\rangle}{p}\right]\right) \tag{4.85}
\end{align*}
$$
Putting together, we see that the free entropy scales as $\beta$ as $\beta \rightarrow \infty$. For this reason, it is more convenient to look at the free energy instead:
$$
\begin{equation*}
f_{\beta}=-\frac{\phi}{\beta} \tag{4.86}
\end{equation*}
$$
Which at zero temperature is given by:
$$
\begin{equation*}
\lim _{\beta \rightarrow \infty} f_{\beta}=\underset{\substack{\hat{m}, q, \hat{q}, \hat{v} \\ \operatorname{extr}}}{\operatorname{ext}}\left\{\frac{1}{\sqrt{\gamma}} m \hat{m}-\frac{1}{2}(q \hat{v}-v \hat{q})+\alpha \Phi_{y}(m, q, v)+\Phi_{\theta}(\hat{m}, \hat{q}, \hat{v})\right\} \tag{4.87}
\end{equation*}
$$
where we have dropped the ${ }_{0}$ subscript to alleviate the notation and have:
$$
\begin{align*}
& \Phi_{y}(m, q, v)=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) \mathcal{M}_{v_{0} \ell(y, \cdot)}(\sqrt{q} \eta) \\
& \Phi_{\boldsymbol{\theta}}(\hat{m}, \hat{q}, \hat{v})=\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\mathcal{M}_{r\left(\left(\hat{v}_{0} \boldsymbol{\Omega}\right)^{-1 / 2 \cdot}\right)}\left(\sqrt{\frac{\hat{q}}{\hat{v}}} \boldsymbol{\xi}+\frac{\hat{m}}{\sqrt{\hat{v}}} \boldsymbol{\Omega}^{-1 / 2} \boldsymbol{\beta}\right)\right]+\frac{\hat{q}}{2 \hat{v}}+\frac{\hat{m}^{2}}{2 \hat{q}} \mathbb{E}_{\boldsymbol{\beta}}\left[\frac{\left\langle\boldsymbol{\beta}, \boldsymbol{\Omega}^{-1} \boldsymbol{\beta}\right\rangle}{p}\right] \tag{4.88}
\end{align*}
$$
Note that for notational convenience we have absorbed the sign in the energetic and entropic potentials in the extremisation problem.

The term $v \hat{v}$ does not scale with $\beta$, and therefore is subleading in the free energy density eq. (4.87).

Exercise 5. Show, either by taking the $\beta \rightarrow \infty$ limit of the self-consistent equations eq. (4.54) or by using the following identities:
$$
\begin{equation*}
\nabla_{\boldsymbol{x}} \mathcal{M}_{\tau f}(\boldsymbol{x})=\frac{1}{\tau}\left(\boldsymbol{x}-\operatorname{prox}_{\tau f}(\boldsymbol{x})\right), \quad \partial_{\tau} \mathcal{M}_{\tau f}(\boldsymbol{x})=-\frac{1}{2 \tau^{2}}\left\|\boldsymbol{x}-\operatorname{prox}_{\tau f}(\boldsymbol{x})\right\|_{2}^{2} \tag{4.89}
\end{equation*}
$$
with $\operatorname{prox}_{\tau f}(\boldsymbol{x})$ the proximal operator:
$$
\begin{equation*}
\operatorname{prox}_{\tau f}(\boldsymbol{x})=\underset{\boldsymbol{z} \in \mathbb{R}^{p}}{\operatorname{argmin}}\left(\frac{1}{2 \tau}\|\boldsymbol{z}-\boldsymbol{x}\|_{2}^{2}+f(\boldsymbol{z})\right) \tag{4.90}
\end{equation*}
$$

That the self-consistent equations for (convex) empirical risk minimisation can be written as:
$$
\begin{align*}
& \left\{\begin{array}{l}
\hat{v} \\
\hat{q} \\
\hat{m} \\
=\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v)^{2} \\
=\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v)
\end{array}\right.  \tag{4.91}\\
& \left\{\begin{array}{l}
v \\
q \\
=\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\boldsymbol{\nabla}_{\boldsymbol{b}} \cdot \boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{v} \boldsymbol{\Omega}\right)\right] \\
m \\
=\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}}\left[\left\|\boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m} \boldsymbol{\beta}+(\hat{q} \boldsymbol{\Omega})^{1 / 2} \boldsymbol{\xi}, \hat{v} \boldsymbol{\Omega}\right)\right\|_{2}^{2}\right]
\end{array}\right. \tag{4.92}
\end{align*}
$$
with:
$$
\begin{align*}
f_{y}(y, \omega, v) & =\frac{1}{v}\left(\omega-\operatorname{prox}_{v \ell(y, \cdot)}(\omega)\right)  \tag{4.93}\\
f_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A}) & =\operatorname{prox}_{r\left(\boldsymbol{A}^{-1 / 2} \cdot\right)}\left(\boldsymbol{A}^{-1 / 2} \boldsymbol{b}\right) \tag{4.94}
\end{align*}
$$
The asymptotic free energy density and self-consistent equations for convex (empirical) risk minimisation on the Gaussian covariate model were derived and proven by Loureiro et al. (2021).
Remark 6. The Moreau envelope and the proximal operator are standard objects in the field of convex optimisation, where they are related to an optimisation algorithm known as the proximal method, see e.g. (Boyd and Vandenberghe, 2004). Although this might sound like a curiosity at this point, their appearance in the context of the replica method will become clear when we discuss Approximate Message Passing.

Bibliographical notes
It is unclear when exactly the replica trick was first used. In the context of spin glasses, it was introduced by Edwards and Anderson (1975). The first replica computation for the teacher-student generalised linear models is due to Gardner and Derrida (1989). The computation discussed here for a general Gaussian Covariate model appeared in (Loureiro et al., 2021).

\section*{5 Tool II: Approximate Message Passing}

So far our discussion focused on the mathematical study of high-dimensional probability distributions, be it the Curie-Weiss Boltzmann-Gibbs distribution eq. (2.2) or the posterior distribution eq. (3.4) of the Gaussian covariate model. In the statistical physics jargon, we were interest in the equilibrium properties of the distribution. The key idea was to identify a set of summary statistics of the problem which can be asymptotically determined in a self-consistent way, without ever having to sample from the high-dimensional measure itself.

However, in many cases we might want to sample a configuration from the Boltzmann-Gibbs or posterior distribution. In other words, an algorithm that given the likelihood and priors (or Hamiltonian) of the problem, returns a sample $\boldsymbol{\theta} \sim P(\boldsymbol{\theta} \mid \mathcal{D})$.

Sampling from a high-dimensional probability measure is in general a hard problem, which in the worst case requires exponential computational cost in the dimension of the problem. And indeed, developing efficient algorithms for sampling is an active research field. However, can we leverage the asymptotic equilibrium properties we have learned from our analysis to help sampling? The answer is yes, and this is the key idea behind the Approximate Message Passing (AMP) algorithm.

But before delving into AMP, it will be instructive to go look back at the Curie-Weiss model.

\subsection*{5.1 Sampling from the Curie-Weiss model}

Of course, not all measures are amenable to such a treatment. Indeed, the problems we have looked so far are mean-field: the interactions between different variables in the problem is both homogeneous and weak. As a concrete example, consider the Curie-Weiss Hamiltonian eq. (2.1):
$$
\begin{align*}
\mathcal{H}(s) & =-\frac{1}{2 d}-\left(\frac{1}{d} \sum_{j=2}^{d} s_{j}+h\right) s_{1}-\frac{1}{2 d} \sum_{i, j=2}^{d} s_{i} s_{j}-h \sum_{i=2}^{d} s_{i} \\
& =-\left(\frac{1}{d} \sum_{j=2}^{d} s_{j}+h\right) s_{1}+\mathcal{H}_{-1}(s)-\frac{1}{2 d} \tag{5.1}
\end{align*}
$$
where we decomposed in the terms interacting with spin $i=1$ and the rest. Fist, note that spin $s_{1}$ interacts with all the other spins only through the averaged magnetisation $\frac{1}{d} \sum_{j=2}^{d} s_{j}=\bar{s}+O(1 / d)$, which plays a similar role to the external field $h$. Moreover, each spin contributes to the sum with a $O(1 / d)$ - but their sum that creates a $O(1)$ effect. Hence the name mean-field. The weak correlation between variables imply that the Boltzmann-Gibbs distribution almost factorises. To see this, apply a Hubbard-Stratonovich transformation:
$$
\begin{equation*}
\mathbb{P}(\boldsymbol{S}=\boldsymbol{s})=\frac{1}{Z_{d}} e^{\frac{\beta}{2 d}\left(\sum_{i=1}^{d} s_{i}\right)^{2}+\beta h \sum_{i=1}^{d} s_{i}}=\frac{1}{Z_{d}} \int \frac{\mathrm{~d} \xi}{\sqrt{2 \pi / \beta d}} e^{-\frac{\beta d}{2} \xi^{2}} \prod_{i=1}^{d} e^{\beta(\xi+h) s_{i}} \tag{5.2}
\end{equation*}
$$
Defining the following conditional distribution:
$$
\begin{equation*}
\mathbb{P}(S=s \mid \xi)=\frac{e^{\beta(\xi+h) s}}{\sum_{s \in\{-1,+1\}} e^{\beta(\xi+h) s}}=\frac{e^{\beta(\xi+h) s}}{2 \cosh (\beta(\xi+h))} \tag{5.3}
\end{equation*}
$$
we can exactly rewrite the above as:
$$
\begin{equation*}
\mathbb{P}(\boldsymbol{S}=\boldsymbol{s})=\int \mathrm{d} \xi \pi(\xi) \prod_{i=1}^{d} \mathbb{P}\left(S_{i}=s_{i} \mid \xi\right) \tag{5.4}
\end{equation*}
$$
with:
$$
\begin{equation*}
\pi(\xi)=\frac{1}{Z_{d}} \sqrt{\frac{\beta d}{2 \pi}} e^{-\frac{\beta d}{2} \xi^{2}+d \log 2 \cosh (\beta(\xi+h))} \tag{5.5}
\end{equation*}
$$

Therefore, conditionally on the field Hubbard-Stratonovich field $\xi \sim \pi$, the Boltzmann-Gibbs distribution factorises $\mathbb{P}(\boldsymbol{S}=\boldsymbol{s} \mid \xi)=\prod_{i=1}^{d} \mathbb{P}\left(\boldsymbol{S}_{i}=\boldsymbol{s}_{i} \mid \xi\right)$. This means that the correlation between the spins are parametrised by a single Gaussian variable. Moreover, note that the variance of $\xi$ is of order $O(1 / d)$, and therefore in the high-dimensional limit $d \rightarrow \infty, \xi$ concentrates:
$$
\begin{equation*}
\xi_{\star} \in \underset{\xi \in \mathbb{R}}{\operatorname{argmin}}\left\{\frac{\beta}{2} \xi^{2}-\log 2 \cosh (\beta(\xi+h))\right\} \tag{5.6}
\end{equation*}
$$
Looking for zero gradient points recovers the self-consistent equation $\xi=\tanh (\beta(\xi+h))$ that we had found for the magnatisation in Section 2.1. This show us explicitly that the magnetisation is enough to fully characterise the correlations between spins in the high-dimensional limit. Moreover, it give us a very efficient algorithm to sample from the high-dimensional Boltzmann-Gibbs distribution:
\begin{itemize}
\item[1.] Solve eq. (5.6) and find $\xi_{\star}$.
\item[2.] Sample every spin $S_{i} \sim \operatorname{Rad}(p)$ i.i.d. with probability:
$$
\begin{equation*}
\mathbb{P}\left(S=+1 \mid \xi_{\star}\right)=\frac{e^{\beta}\left(\xi_{\star}+h\right)}{2 \cosh \left(\beta\left(\xi_{\star}+h\right)\right)} \tag{5.7}
\end{equation*}
$$
\end{itemize}
\begin{lstlisting}[mathescape=true]
Algorithm 1: GAMP
    Input: Data $\boldsymbol{V} \in \mathbb{R}^{n \times p}, \boldsymbol{y} \in \mathbb{R}^{n}$, denoisers $f_{y}, f_{\boldsymbol{\theta}}$, initial condition $\hat{\boldsymbol{\theta}}^{0}$.
    Define $\boldsymbol{V}^{2}=\boldsymbol{V} \odot \boldsymbol{V} \in \mathbb{R}^{n \times p}$ and Initialize $\hat{\boldsymbol{\theta}}^{t=0}=\hat{\boldsymbol{\theta}}^{0}, \hat{\boldsymbol{c}}^{t=0}=\mathbf{1}_{d}, \boldsymbol{g}^{t=0}=\mathbf{0}_{n}$.
    for $t \leq T$ do
        $\boldsymbol{v}^{t}=\boldsymbol{V}^{2} \hat{\boldsymbol{c}}^{t} ; \boldsymbol{\omega}^{t}=\boldsymbol{V} \hat{\boldsymbol{\theta}}^{t}-\boldsymbol{v}^{t} \odot \boldsymbol{g}^{t-1} ; \quad / *$ Update likelihood mean and variance */
        $\boldsymbol{g}^{t}=f_{y}\left(\boldsymbol{y}, \boldsymbol{\omega}^{t}, \boldsymbol{v}^{t}\right) ; \partial \boldsymbol{g}^{t}=\partial_{\omega} f_{y}\left(\boldsymbol{y}, \boldsymbol{\omega}^{t}, \boldsymbol{v}^{t}\right) ; \quad / *$ Update likelihood */
        $\boldsymbol{A}^{t}=-\boldsymbol{V}^{2^{\top}} \partial \boldsymbol{g}^{t} ; \boldsymbol{b}^{t}=\boldsymbol{V}^{\top} \boldsymbol{g}^{t}+\boldsymbol{A}^{t} \odot \hat{\boldsymbol{\theta}}^{t} ; \quad / *$ Update prior mean and variance
        /* Update marginals */
        $\hat{\boldsymbol{\theta}}^{t+1}=f_{\boldsymbol{\theta}}\left(\boldsymbol{b}^{t}, \boldsymbol{A}^{t}\right) ; \quad \hat{\boldsymbol{c}}^{t+1}=\operatorname{diag}\left(\nabla_{\boldsymbol{b}} \boldsymbol{f}_{\boldsymbol{\theta}}\left(\boldsymbol{b}^{t}, \boldsymbol{A}^{t}\right)\right)$
    end for
    Return: Estimators $\left(\hat{\boldsymbol{\theta}}_{\text {amp }}, \hat{\boldsymbol{c}}_{\text {amp }}\right):=\left(\hat{\boldsymbol{\theta}}^{T}, \hat{\boldsymbol{c}}^{T}\right)$.
\end{lstlisting}


\subsection*{5.2 Generalised approximate message passing}

The Generalised Approximate Message Passing (GAMP) algorithm 1 is an iterative algorithm specially tailored for the GLM posterior distribution eq. (3.4). It takes as an input the training data $(\boldsymbol{V}, \boldsymbol{y}) \in$ $\mathbb{R}^{n \times p} \times \mathbb{R}^{n}$ and returns $\left(\hat{\boldsymbol{\theta}}_{\text {amp }}, \hat{\boldsymbol{c}}_{\text {amp }}\right)$, which corresponds to an estimation of the posterior mean $\mathbb{E}[\boldsymbol{\theta} \mid \mathcal{D}]$ and variance $\operatorname{Var}(\boldsymbol{\theta} \mid \mathcal{D})$. It belongs to the class of first-order methods, a class of algorithms that involve only matrix multiplication and entry-wise operations. Therefore, its a very efficient algorithm with running time complexity is $O(n p)$, linear in the size of the matrix. The functions $f_{\boldsymbol{\theta}}, f_{y}$, also refereed to as denoisers, are connected to the likelihood and prior:
$$
\begin{equation*}
f_{y}(y, \omega, v)=\frac{\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}\left[\frac{(z-\omega)}{v} \psi(y \mid z)\right]}{\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}[\psi(y \mid z)]}, \quad f_{\boldsymbol{\theta}}(\boldsymbol{b}, \boldsymbol{A})=\frac{\int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) \boldsymbol{\theta} e^{-\frac{1}{2}\langle\boldsymbol{\theta}, \boldsymbol{A} \boldsymbol{\theta}\rangle+\langle\boldsymbol{b}, \boldsymbol{\theta}\rangle}}{\int \mathrm{d} \boldsymbol{\theta} \varphi(\boldsymbol{\theta}) e^{-\frac{1}{2}\langle\boldsymbol{\theta}, \boldsymbol{A} \boldsymbol{\theta}\rangle+\langle\boldsymbol{b}, \boldsymbol{\theta}\rangle}} \tag{5.8}
\end{equation*}
$$
Remark 7. One of the central properties of AMP we will discuss below, the state evolution equations, will follow under minimal assumptions on the denoisers. Therefore, one can in principle consider AMP iterations with other denoiser functions, in which case the estimators $\hat{\boldsymbol{\theta}}_{\text {amp }}, \hat{c}_{\text {amp }}$ will not necessarily correspond to an estimate of the posterior mean and variance.

Although the GAMP algorithm 1 might look mysterious at a first sight, it can be derived from first principles from a reduction of Belief Propagation, a well-known algorithm for inference on graphical models. We refer the interested reader to Appendix D for a detailed discussion of this derivation. Instead, we dedicate this section to building intuition on GAMP.

GAMP approaches the generalised linear estimation problem, i.e. the problem of estimating a signal $\boldsymbol{\beta}_{\boldsymbol{\star}} \sim P_{\boldsymbol{\beta}}$ from observations $y_{i} \sim P\left(y \mid\left\langle\boldsymbol{\beta}_{\boldsymbol{\star}}, \boldsymbol{u}_{i}\right\rangle\right)$, by decomposing it in two parts:
\begin{itemize}
\item[(a)] Estimating the pre-activations $\nu_{i}=\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{u}_{i}\right\rangle$ from the observations $y_{i} \sim P\left(\cdot \mid \nu_{i}\right)$. Note this is a one-dimensional denoising problem.
\item[(b)] The estimation of signal $\boldsymbol{\beta}_{\star} \in \mathbb{R}^{d}$ from the pre-activations $\boldsymbol{\nu}=\boldsymbol{U} \boldsymbol{\beta}_{\star} \in \mathbb{R}^{n}$. Note this is a high-dimensional but linear inverse problem.
\end{itemize}
A forward pass of GAMP corresponds precisely that. Given a current estimate $\left(\hat{\boldsymbol{\theta}}^{t}, \hat{\boldsymbol{c}}^{t}\right)$ of the posterior mean and variances, it starts by computing an estimate for the mean and variance of the pre-activations:
$$
\begin{equation*}
\boldsymbol{\omega}^{t}=\boldsymbol{V} \hat{\boldsymbol{\theta}}^{t}-\boldsymbol{v}^{t} \odot \boldsymbol{g}^{t-1}, \quad \boldsymbol{v}^{t}=\boldsymbol{V}^{2} \hat{\boldsymbol{c}}^{t} . \tag{5.9}
\end{equation*}
$$
The term $\boldsymbol{v}^{t} \odot \boldsymbol{g}^{t-1}$ is known as the Onsager term, and plays a fundamental role in the algorithm. Indeed, a key property of GAMP is that at every step $t<T$, the pre-activations $\boldsymbol{\omega}^{t}$ are jointly Gaussian
variables with the ground truth pre-activations $\boldsymbol{\nu}=\boldsymbol{V} \boldsymbol{\beta}_{\star}$. This non-trivial property holds thanks to the presence of the Onsager term. To see this, consider the naive estimator for the pre-activation $\tilde{\boldsymbol{\omega}}^{t}=\boldsymbol{V} \hat{\boldsymbol{\theta}}^{t}$. At step $t=0$, assuming that $\hat{\boldsymbol{\theta}}^{0}$ is initialised independently from $\boldsymbol{V}, \boldsymbol{\omega}^{0}$ is a sum of independent random variables with variance $O\left(\frac{1}{p}\right)$, and therefore it is asymptotically Gaussian by the central limit theorem. However, at step $t=1$ we have:
$$
\begin{equation*}
\tilde{\boldsymbol{\omega}}^{1}=\boldsymbol{V} \hat{\boldsymbol{\theta}}^{1} \tag{5.10}
\end{equation*}
$$
Following the steps of the algorithm, we see that $\hat{\boldsymbol{\theta}}^{1}=\hat{\boldsymbol{\theta}}^{1}(\boldsymbol{V})$ and hence $\hat{\boldsymbol{\theta}}^{1}$ is not independent from $\boldsymbol{V}$, hence we cannot iterate the CLT argument. The fact that the algorithm "sees" the same covariates $\boldsymbol{V}$ at every step builds correlations over the time. As it can be shown by carefully tracking the correlations through the updates, the role of the Onsager term is precisely to remove them at every step.

\subsection*{5.2.1 State evolution}

The joint Gaussianity of the pre-activations $\left(\boldsymbol{\nu}, \boldsymbol{\omega}^{t}\right)$ at every step can be propagated through the algorithm, implying that we can also characterise the distribution of the AMP estimation of the marginals mean $\hat{\boldsymbol{\theta}}^{t}$ and variance $\hat{\boldsymbol{c}}^{t}$. Remarkably, it can be shown that in the proportional high-dimensional limit the AMP iterations can be consistently closed on a set of 6 statistics that fully characterise the distribution of the AMP variables:
$$
\begin{equation*}
\left\{\begin{array}{l}
\hat{v}^{t}=-\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[\partial_{\omega} f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)\right] \\
\hat{q}^{t}=\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)^{2}\right] \\
\hat{m}^{t}=\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[\partial_{\nu} f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)\right]
\end{array}, \quad \begin{cases}v^{t+1} & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}_{\star}}\left[\nabla_{b} \cdot \boldsymbol{f}_{\theta}\left(\sqrt{\boldsymbol{\Omega} \hat{q}^{t}} \boldsymbol{\xi}+\hat{m}^{t} \boldsymbol{\beta}_{\star}, \boldsymbol{\Omega} \hat{v}^{t}\right)\right] \\
q^{t+1} & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}_{\star}}\left[\left\|\boldsymbol{f}_{\theta}\left(\sqrt{\boldsymbol{\Omega} \hat{q}^{t}} \boldsymbol{\xi}+\hat{m}^{t} \boldsymbol{\beta}_{\star}, \boldsymbol{\Omega} \hat{v}^{t}\right)\right\|^{2}\right], \\
m^{t+1} & =\mathbb{E}_{\boldsymbol{\xi}, \boldsymbol{\beta}_{\star}}\left[\left\langle\boldsymbol{f}_{\theta}\left(\sqrt{\boldsymbol{\Omega} \hat{q}^{t}} \boldsymbol{\xi}+\hat{m}^{t} \boldsymbol{\beta}_{\star}, \boldsymbol{\Omega} \hat{v}^{t}\right), \boldsymbol{\beta}_{\star}\right\rangle\right]\end{cases}\right. \tag{5.11}
\end{equation*}
$$
where $\boldsymbol{\beta}_{\star} \sim P_{\boldsymbol{\beta}}, \boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}_{p}, \boldsymbol{I}_{p}\right)$ and the likelihood $P_{\star}$ is parametrised by $y=f_{\star}(\nu)$ with:
$$
\begin{equation*}
\left(\nu, \omega^{t}\right) \sim \mathcal{N}\left(\mathbf{0}_{2},\left[\begin{array}{cc}
\rho & m^{t} \\
m^{t} & q^{t}
\end{array}\right]\right) \tag{5.12}
\end{equation*}
$$
These equations are known as the state evolution equations. The quantities $\left(m^{t}, q^{t}, v^{t}, \hat{m}^{t}, \hat{q}^{t}, \hat{v}^{t}\right)$ are directly related to the statistics of the GAMP iterates:
\begin{itemize}
\item[-] The quantities $\left(m^{t}, q^{t}, v^{t}\right)$ track the following statistics:
$$
\begin{align*}
m^{t} & =\lim _{p \rightarrow \infty} \mathbb{E}\left[\nu_{i} \omega_{i}^{t}\right]=\lim _{p \rightarrow \infty} \mathbb{E}\left[\frac{\left\langle\hat{\boldsymbol{\theta}}^{t}, \boldsymbol{\beta}_{\star}\right\rangle}{p}\right],  \tag{5.13}\\
q^{t} & =\lim _{p \rightarrow \infty} \mathbb{E}\left[\left(\omega_{i}^{t}\right)^{2}\right]=\lim _{p \rightarrow \infty} \mathbb{E}\left[\frac{\left\|\hat{\boldsymbol{\theta}}^{t}\right\|_{2}^{2}}{p}\right],  \tag{5.14}\\
v^{t} & =\lim _{p \rightarrow \infty} \mathbb{E}\left[\frac{\left\langle\mathbf{1}_{p}, \hat{\boldsymbol{c}}^{t}\right\rangle}{p}\right] \tag{5.15}
\end{align*}
$$
\item[-] The quantities $\left(\hat{m}^{t}, \hat{q}^{t}, \hat{v}^{t}\right)$ are related to the statistics of the GAMP messages $\boldsymbol{b}_{k}^{t}, \boldsymbol{A}_{k}^{t}$. More specifically, we can show that asymptotically in $p \rightarrow \infty$ :
$$
\begin{equation*}
\boldsymbol{b}_{k}^{t} \sim \hat{m}^{t} \boldsymbol{\beta}_{\star}+\sqrt{\boldsymbol{\Omega} \hat{q}} \boldsymbol{\xi}, \quad \boldsymbol{A}^{t} \sim \hat{v}^{t} \boldsymbol{\Omega} \tag{5.16}
\end{equation*}
$$
with $\boldsymbol{\xi} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{p}\right)$ and $\boldsymbol{\beta}_{\star} \sim P_{\boldsymbol{\beta}}$ independently.
\end{itemize}
\begin{itemize}
\item[-] Together, this implies that we asymptotically have the following characterisation of the AMP estimation of the posterior mean and variance:
$$
\begin{align*}
\hat{\boldsymbol{\theta}}_{\mathrm{amp}} & =\boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m}^{t} \boldsymbol{\beta}_{\star}+\sqrt{\boldsymbol{\Omega} \hat{q}} \boldsymbol{\xi}, \hat{v}^{t} \boldsymbol{\Omega}\right) \in \mathbb{R}^{p}  \tag{5.17}\\
\hat{\boldsymbol{c}}_{\mathrm{amp}} & =\operatorname{diag}\left(\nabla_{\boldsymbol{b}} \boldsymbol{f}_{\boldsymbol{\theta}}\left(\hat{m}^{t} \boldsymbol{\beta}_{\star}+\sqrt{\boldsymbol{\Omega} \hat{q}} \boldsymbol{\xi}, \hat{v}^{t} \boldsymbol{\Omega}\right)\right) \in \mathbb{R}^{p} \tag{5.18}
\end{align*}
$$
where $\operatorname{diag}(\cdot)$ is the diagonal operator taking a matrix $\boldsymbol{A} \in \mathbb{R}^{p \times p}$ to its diagonal $\operatorname{diag}(\boldsymbol{A}) \in \mathbb{R}^{p}$
\end{itemize}

One should stop and appreciate that the fact that the statistics of GAMP can be asymptotically tracked by a low-dimensional, deterministic dynamical system without ever having to run it is quite remarkable. Indeed, most algorithms in machine learning, such as gradient descent or Langevin dynamics, don't admit such a simple descriptions, even for simple mean-field models.

\subsection*{5.2.2 Relationship with replicas}

The attentive reader probably already realised that the state evolution eq. (5.11) are very similar to the replica self-consistent equations in eq. (4.91). Indeed, a simple change of variable reveals that these equations are identical up to the presence of time indices.

This simple observation has an important consequence: the trajectory of the AMP statistics $\left(m^{t}, q^{t}, v^{t}, \hat{m}^{t}, \hat{q}^{t}, \hat{v}^{t}\right)$ is performing gradient descent on the replica symmetric free energy potential eq. (4.50). In other words, on the space of the overlaps the AMP minimisation landscape the replica symmetric free energy landscape. This connection between AMP and the Bethe-Peierls approximation for the free energy (Bethe, 1935).

As we will discuss in Section 6, this relationship will have important consequences to Bayes-optimal inference, where the posterior mean is the minimum mean-squared error (MMSE). This will imply that, whenever AMP is initialised in the basin of the global minima of the free energy, it will achieve the information theoretical best performance (in terms of squared error).

\subsection*{5.3 To go further}

Both the replica equations and the GAMP algorithm can be readily generalised to multi-index models of the type:
$$
\begin{equation*}
y \sim P_{\star}\left(\cdot \mid \boldsymbol{W}_{\star} \boldsymbol{x}_{i}\right) \tag{5.19}
\end{equation*}
$$
for $\boldsymbol{W}_{\star} \in \mathbb{R}^{k \times d}$ with $k=\Theta_{d}(1)$ from a prior $P_{\boldsymbol{W}}$ in $\mathbb{R}^{k \times d}$. In particular, this includes narrow two-layer neural networks:
$$
\begin{equation*}
f_{\theta}(\boldsymbol{x})=\sum_{j=1}^{k} a_{k} \sigma\left(\left\langle\boldsymbol{w}_{j}, \boldsymbol{x}\right\rangle\right) \tag{5.20}
\end{equation*}
$$
where $k=\Theta_{d}(1)$. These class of models are also known as committee machines in the statistical physics literature. The storage capacity of committee machines were studied using the replica method in (Schwarze and Hertz, 1992; Monasson and Zecchina, 1995; Xiong et al., 1997). The Bayes-optimal replica symmetric formula was derived and rigorously proven by Aubin et al. (2018), who also extended the GAMP algorithm for this problem.

\section*{Bibliographical notes}
\begin{itemize}
\item[-] The approximate message passing algorithm has its roots in investigation of the so-called Thouless-Anderson-Palmer (TAP) equations for the Sherrington-Kirkpatrick (SK) model. These are iterative equations introduced by Thouless et al. (1977) to compute marginals (a.k.a. local magnetisation) of the SK model at high-temperatures. The main feature of these equations is the
\end{itemize}
\begin{itemize}
\item[] presence of an Onsager term introduced to mitigate self-interactions from a naive mean-field approximation. Despite having the correct fixed points at high-temperatures, the original schedule to update the TAP equations was unstable and suffered from convergence issues (Kabashima, 2003a,b). A solution to this problem was given by Bolthausen (2014), who introduced a delayed update for the Onsager term, similar to the update of $\omega^{t}$ in algorithm 1.
\item[-] The relationship between the TAP equations and Pearl's Belief Propagation Pearl (1982) algorithm for Bayesian inference on graphical models was first drawn by Kabashima and Saad (1998a,b) in the context of error correcting codes. However, it gained in popularity with the introduction of the survey propagation algorithm for the random K-SAT problem by Mézard et al. (2002).
\item[-] The idea of deriving a message passing scheme for compressive sensing from BP appeared in Sarvotham et al. (2006). The Gaussian approximation was proposed by (Donoho et al., 2009), who also coined the name approximate message passing. The analysis of the Bayes-optimal case was done in Krzakala et al. (2012b,a).
\item[-] The state evolution equations were proved by Bayati and Montanari (2011) for the linear case, and generalised to GLMs by Rangan (2011). The non-separable case was proven by (Berthier et al., 2020) and extended by Gerbelot and Berthier (2023) to message passing schemes defined in more general graphs.
\item[-] Optimality of AMP among first order methods was proven in (Celentano et al., 2020).
\end{itemize}

\section*{Part III \\ Lecture 3 - Lessons from simple models}

\section*{6 Statistical-to-computational gaps}

Consider the problem of Bayes-optimal inference for an isotropic generalised linear model, discussed in example 1. Given $\mathcal{D}=\left\{\left(\boldsymbol{x}_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ independent observations from the model:
$$
\begin{equation*}
y_{i} \sim P_{\star}\left(\cdot \mid\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}_{i}\right\rangle\right) \tag{6.1}
\end{equation*}
$$
with $\boldsymbol{\beta}_{\star} \sim P_{\boldsymbol{\beta}}$ and $\boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0}_{p}, \frac{1}{d} \boldsymbol{I}_{d}\right)$, the goal is to estimate $\boldsymbol{\beta}_{\star}$ under the assumption that $P_{\star}, P_{\boldsymbol{\beta}}$ are known. In this case, the minimum mean-squared error is given by the posterior mean:
$$
\begin{equation*}
\hat{\boldsymbol{\theta}}_{\mathrm{mmse}}(\mathcal{D})=\mathbb{E}[\boldsymbol{\theta} \mid \mathcal{D}] \tag{6.2}
\end{equation*}
$$
where the expectation is over the posterior distribution:
$$
\begin{equation*}
P(\boldsymbol{\theta} \mid \mathcal{D})=\frac{1}{Z_{d}(\mathcal{D})} \prod_{i=1}^{k} P_{\beta}\left(\theta_{k}\right) \prod_{i=1}^{n} P_{\star}\left(y_{i} \mid\left\langle\boldsymbol{\theta}, \boldsymbol{x}_{i}\right\rangle\right) \tag{6.3}
\end{equation*}
$$
where for simplicity we assumed the prior distribution $P_{\boldsymbol{\beta}}(\boldsymbol{\beta})=\prod_{k=1} P_{\beta}\left(\beta_{k}\right)$ factorises.

\subsection*{6.1 High-dimensional asymptotics}

The asymptotic (normalised) mmse is given by:
$$
\begin{equation*}
\lim _{d \rightarrow \infty} \frac{1}{d} \mathbb{E}\left[\left\|\boldsymbol{\theta}_{\mathrm{mmse}}(\mathcal{D})-\boldsymbol{\beta}_{\star}\right\|\right]=\rho-m_{\star} \tag{6.4}
\end{equation*}
$$
where we used the Nishimori identity eq. (3.7) and defined:
$$
\begin{equation*}
\rho=\lim _{d \rightarrow \infty} \mathbb{E}\left[\frac{\left\|\boldsymbol{\beta}_{\star}\right\|_{2}^{2}}{d}\right], \quad m_{\star}=\lim _{d \rightarrow \infty} \mathbb{E}\left[\frac{\left\langle\hat{\boldsymbol{\theta}}_{\mathrm{mmse}}, \boldsymbol{\beta}_{\star}\right\rangle}{d}\right] \tag{6.5}
\end{equation*}
$$
As discussed in section 4.4, the asymptotic overlap $m_{\star}$ is the extremiser of the following problem:
$$
\begin{equation*}
\phi(\rho, \alpha)=\underset{m, \hat{m}}{\operatorname{extr}}\left\{-m \hat{m}+\alpha \Phi_{y}(m)+\Phi_{\boldsymbol{\theta}}(m)\right\} \tag{6.6}
\end{equation*}
$$
with:
$$
\begin{align*}
& \Phi_{y}(m)=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}(y, \sqrt{q} \eta, \rho-m) \log Z_{\star}(y, \sqrt{q} \eta, \rho-m)  \tag{6.7}\\
& \Phi_{\boldsymbol{\theta}}(\hat{m})=\mathbb{E}_{\eta, \beta} \log Z_{\beta}(\hat{m} \beta+\sqrt{\hat{q}} \xi, \hat{m}) \tag{6.8}
\end{align*}
$$
where $\eta \sim \mathcal{N}(0,1), \xi \sim \mathcal{N}(0,1)$ and:
$$
\begin{equation*}
Z_{\star}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}\left[P_{\star}(y \mid z)\right], \quad Z_{\beta}(b, A)=\int \mathrm{d} \boldsymbol{\beta} P_{\beta}(\beta) e^{-\frac{1}{2} A \beta^{2}+b \beta} \tag{6.9}
\end{equation*}
$$
associated with the following self-consistent equations:
$$
\begin{align*}
\hat{m}^{t} & =\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \sqrt{m^{t}} \eta, \rho-m^{t}\right) f_{\star}\left(y, \sqrt{m^{t}} \eta, \rho-m^{t}\right)  \tag{6.10}\\
m^{t+1} & =\mathbb{E}_{\xi, \beta}\left[f_{\beta}\left(\hat{m}^{t} \beta+\sqrt{\hat{m}^{t}} \xi, \hat{m}^{t} \beta\right) \beta\right] \tag{6.11}
\end{align*}
$$
where $f_{\beta}(b, A)=\partial_{b} \log Z_{\beta}, f_{y}(y, \omega, v)=\partial_{\omega} \log Z_{y}(y, \omega, v)$ and we the time indices to stress the relationship with the GAMP state evolution. In this case, replica symmetry holds and therefore this result is exact. Nevertheless, the potential function in eq. (6.6) might not be convex. As we will see in the following, this will have important algorithmic consequences.
Remark 8. Before moving to the discussion of an example, two remarks:
\begin{itemize}
\item[-] Note that when no data is observed $\alpha=0$, we have $\hat{m}=0$ and:
$$
\begin{equation*}
m=\mathbb{E}_{\beta}\left[f_{\beta}(0,0) \beta\right]=\left(\mathbb{E}_{\beta}[\beta]\right)^{2} \tag{6.12}
\end{equation*}
$$
Therefore, even if we have observed no data we can still have a meaningful overlap with the signal if the prior has a non-zero mean. This makes sense, since in the Bayes-optimal we have access to the prior distribution $P_{\beta}$, which can be informative if its mean is non-zero.
\item[-] When running an algorithm such as GAMP, the initial condition $\boldsymbol{\theta}^{0}$ is typically independent of the signal $\boldsymbol{\beta}_{\star}$. In the Bayes-optimal setting, the best initialisation which is agnostic to $\boldsymbol{\beta}_{\star}$ but still leverages the information available is an independent draw from the prior $\boldsymbol{\theta}^{0} \sim P_{\boldsymbol{\beta}}$. When the prior has zero-mean (uninformative), this implies $m^{0}=0$, i.e. zero asymptotic correlation with the signal. This corresponds to maximal mean-squared error mse $=\rho$.
\end{itemize}

\subsection*{6.2 Phase retrieval and the statistical-to-computational gap}

In this section we study the phase retrieval problem with Gaussian signal, a particular example that illustrates a phenomenology shared by most of generalised linear estimation problems. It is defined by:
$$
\begin{equation*}
P_{y}(y \mid z)=\delta(y-|z|), \quad P_{\beta}=\mathcal{N}(0,1) \tag{6.13}
\end{equation*}
$$

In this case, we the effective partition functions eq. (6.9) are given by:
$$
\begin{align*}
Z_{\beta}(b, A) & =\int \mathrm{d} \theta \mathcal{N}(\theta \mid 0,1) e^{-\frac{1}{2} A^{2} \theta^{2+b \theta}}=\frac{e^{\frac{1}{2} \frac{b^{2}}{1+A}}}{\sqrt{1+A}}  \tag{6.14}\\
Z_{y}(y, \omega, v) & =\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}[\delta(y-|z|)]=\theta(y)[\mathcal{N}(y \mid \omega, v)+\mathcal{N}(y,-\omega, v)] \tag{6.15}
\end{align*}
$$
where $\theta(t)=\max (0, t)$ is the Heavyside step function. Computing the denoisers, inserting at the self-consistent eq. (6.10) and doing some massage give us:
$$
\begin{equation*}
q^{t+1}=\frac{\hat{q}^{t}}{1+\hat{q}^{t}}, \quad \hat{q}^{t}=\frac{\alpha}{\left(1-q^{t}\right)^{2}} \mathbb{E}_{\xi, \eta}\left[\left(\sqrt{1-q^{t}} \eta+\sqrt{q^{t}} \xi\right)^{2} \tanh \left(\sqrt{\frac{q^{t}}{1-q^{t}}} \xi \eta+\frac{q^{t}}{1-q^{t}} \xi^{2}\right)^{2}-q^{t}\right] \tag{6.16}
\end{equation*}
$$
with $\xi, \eta \sim \mathcal{N}(0,1)$ independent. Despite being more cumbersome than the Curie-Weiss self-consistent eq. (2.19), it shares two features with the Curie-Weiss model at zero external field $h=0$ :
\begin{itemize}
\item[-] Since $y_{i}=\left|\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}_{i}\right\rangle\right|$ is symmetric under $\boldsymbol{\beta}_{\star} \rightarrow-\boldsymbol{\beta}_{\star}$, it is information theoretically impossible to distinguish between the $\boldsymbol{\beta}_{\star}$ and $-\boldsymbol{\beta}_{\star}$ only from the labels $y_{i}$. This implies that if $q_{\star}$ is a solution, $-q_{\star}$ should also be a solution, and without loss of generality we have restricted to $q \geq 0$ in eq. (6.16).
\item[-] The $\left(\hat{q}_{\star}, q_{\star}\right)=(0,0)$ is always a fixed point of eq. (6.16).
\end{itemize}

The second observation has important computational consequences. As we discussed in remark 8, an uninformative initialisation will have asymptotic vanishing overlap, meaning that GAMP is initialised close to the fixed point $(\hat{m}, m)=(0,0)$. If this fixed point is stable, GAMP will get stuck at initialisation. Intuitively, we expect this fixed point to become unstable as a certain quantity of data is observed, since more data means more information about the signal. In other words, we expect there is a critical sample complexity threshold $\alpha_{c}$ above which $(\hat{m}, m)=(0,0)$ is unstable, such that GAMP initialised from a random initial condition will flow away from $(\hat{m}, m)=(0,0)$ and develop a non-zero overlap $m>0$ with the signal. This transition is known as the computational weak recovery transition.

The weak recovery transition is computational since even if $(\hat{m}, m)=(0,0)$ is stable, there could be a lower free energy minima $m_{\star}>0$ which would correspond to the mmse. Nevertheless, with high-probability in the dimension $d$, an uninformed initialisation for GAMP will not land in the basin of attraction of this minima. As we will see, this is not the case for phase retrieval, for which $(\hat{m}, m)=(0,0)$ is the only minima of eq. (6.6) - but this is specific to this problem.

To determine the location of the computational weak recovery transition, we look at the stability of this fixed point $\left(\hat{q}_{\star}, q_{\star}\right)=(0,0) .{ }^{7}$ Recall the following result from dynamical systems:

Lemma 1. Consider a discrete dynamical system $x^{t+1}=f\left(x^{t}\right)$ and let $x_{\star}$ be a fixed point $x_{\star}=f\left(x_{\star}\right)$ Then, $x_{\star}$ is stable if $f^{\prime}\left(x_{\star}\right)<1$ and unstable if $f^{\prime}\left(x_{\star}\right)>1$.

To apply this, we consider the expansion of eq. (6.16) to leading order in $\left(\hat{q}_{\star}, q_{\star}\right)=(0,0)$ :
$$
\begin{align*}
q^{t+1} & =\hat{q}^{t}+O\left(q^{2}\right)  \tag{6.17}\\
\hat{q}^{t} & =\alpha \mathbb{E}_{\xi, \eta}\left[\left(\eta^{4} \xi^{2}-1\right) q^{t}+O\left(q^{2}\right)\right]=2 q^{t}+O\left(q^{2}\right) \tag{6.18}
\end{align*}
$$
Therefore, at leading order:
$$
\begin{equation*}
q^{t+1}=2 \alpha q^{t}+O\left(q^{2}\right) \tag{6.19}
\end{equation*}
$$

\footnotetext{
${ }^{7}$ Which is equivalent to looking at the second derivative of the potential $\Phi$.
}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-32.jpg?height=538&width=1513&top_left_y=200&top_left_x=278}
\captionsetup{labelformat=empty}
\caption{Figure 8: (Left) Mean squared error as a function of the sample complexity $\alpha=n / d$. The solid curves are obtained from solving the phase retrieval self-consistent equations eq. (6.16) from informed ( $m^{0} \approx 1$ ) and uninformed $m^{0} \approx 0$ initialisation. Crosses denote finite-size runs of the GAMP algorithm 1 with $d=1000$. (Right) Update function $\hat{q}^{t}=f\left(q^{t}\right)$ in eq. (6.16) with $\alpha=1$.}
\end{figure}
which implies that $\left(\hat{q}_{\star}, q_{\star}\right)=(0,0)$ is stable for $\alpha<\alpha_{c}=\frac{1}{2}$. This is the weak recovery sample complexity threshold.

On the opposite side, we can look what happens when a lot of data is available: $\alpha \rightarrow \infty$. In this case, $\hat{q} \rightarrow \infty$, which implies $q=1$. This corresponds to a perfect alignment with the signal, also known as the full-recovery fixed point. When it exists, we expect this fixed point to be the global minimum of the free energy potential since by definition there cannot be better recovery than full recovery of the signal. For $\alpha=0$, this is not a fixed point of the self-consistent equations. Indeed, for this to be a fixed point we need $\hat{q}$ to diverge, and since the update function of $\hat{q}$ is a continuous, increasing function of $q^{t}$ which only diverges at $q=1$ (see fig. 8 (right)), it is not clear for which $\alpha$ this is the case.

At this point we turn to numerically solving eq. (6.16). As discussed in Section 4.3, this is done by initialising $m^{t=0}$ and numerically iterating. Recall that eq. (6.16) is doing gradient descent on the free energy potential, and therefore when more than one minima is present the iterations will converge to the minima closest to the initial condition $m^{t=0}$. There are two initial conditions which are particularly relevant:
\begin{itemize}
\item[-] Uninformed initial condition: This corresponds to a random initialisation, independent from the signal $m^{t=0}=\varepsilon \ll 1$. As discussed above, this would be the typical initialisation of an algorithm which is agnostic to the data generating process. Note that we need to initialise away from $m=0$ when this is a fixed point, otherwise the iterations won't move. The exact size of $\varepsilon$ is problem dependent, but heuristically we want it to be small enough such that $m^{t=0}=\varepsilon$ is on the basin of attraction of 0 when this is a fixed point.
Technically, a random vector $\boldsymbol{v} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{d}\right)$ will have $\frac{1}{d}\left\langle\boldsymbol{v}, \boldsymbol{\beta}_{\star}\right\rangle=O(1 / \sqrt{d})$, so in the high-dimensional limit this corresponds exactly to $m^{t=0}=0$. But in practice $d$ is always finite, and $m^{t=0}=\varepsilon$ is a heuristic to mimic the initial $O(1 / \sqrt{d})$ correlation with the signal. However, this heuristic is not rigorous since eq. (6.16) are only valid asymptotically. Proving when this heuristic is correct is a tour de force and subject research, see e.g. (Rush and Venkataramanan, 2018; Li et al., 2023; Li and Wei, 2024).
\item[-] Informed initial condition: This corresponds to an initialisation which is has strong correlation with the signal $m^{t=0}=1-\varepsilon$ for $\varepsilon \ll 1$. Since by definition the Bayes-optimal posterior mean achieves the mmse, it should correspond to the fixed point with lowest energy and highest
\end{itemize}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-33.jpg?height=243&width=1395&top_left_y=190&top_left_x=329}
\captionsetup{labelformat=empty}
\caption{Figure 9: Illustration of the free energy landscape as a function of the overlap with the ground truth solution, when one increases $\alpha$. For small $\alpha<\alpha_{\mathrm{sp}}$, there exists a unique global minimum, whose overlap with the solution is small (high MSE). At $\alpha=\alpha_{\mathrm{sp}}$, a local minimum (orange dot) with higher overlap (small MSE) appears. By definition, the global minimum corresponds to the MMSE of the problem, which is the MSE attained by the Bayes-optimal estimator (green dot). For $\alpha<\alpha_{\mathrm{IT}}$ the accessible solution, i.e the global minimum (green dot) has a high MSE while a better solution exists but has a higher free energy (weak recovery phase). At $\alpha=\alpha_{\mathrm{IT}}$ the two minima are global and have the same free energy. Between $\alpha_{\mathrm{IT}}<\alpha<\alpha_{\mathrm{alg}}$ (hard phase), the local minimum with higher MSE corresponds to the performance of the AMP estimator (red dot). Above $\alpha_{\text {alg }}$ only the small MSE minima survive and the AMP estimator is able to achieve the Bayes-optimal performance (easy phase).}
\end{figure}
\begin{itemize}
\item[] overlap. This initialisation therefore probes what is the fixed point closest to the perfect recovery of the signal.
\end{itemize}

With these in mind, in Figure 8 (left) we show the numerical solution of the self-consistent eq. (6.16) from both uninformed and informed initialisations, comparing them with a finite-size run of the GAMP algorithm 1 from a random initial condition. This plot has three important points. From this this
\begin{itemize}
\item[-] Computational weak recovery: This is the sample complexity threshold below which $\alpha<\alpha_{c}$ the uninformed fixed point is stable.
\item[-] Information theoretical full recovery: This is the sample complexity threshold $\alpha>\alpha_{\mathrm{it}}$ above which the Bayes-optimal estimator fully aligns with the signal, i.e. the minimum meansquared error is exactly zero. In other words, this is the minimum amount of data that needs to be observed to information theoretically being able to fully reconstruct the signal. From the self-consistent eq. (6.16) perspective, this is the sample complexity threshold above which iterating from the informed initialisation $m^{t=0}=1-\varepsilon$ converges to $m=1$ for $\varepsilon$ small enough.
\item[-] Computational threshold $\left(\alpha_{\text {amp }}\right)$ : This is the sample complexity threshold $\alpha>\alpha_{\text {amp }}$ above which the Bayes-optimal estimator fully aligns with the signal, i.e. the mean square error achieved by GAMP is exactly zero. In other words, this is the minimum amount of data that needs to be observed for GAMP to fully reconstruct the signal. From the self-consistent eq. (6.16) perspective, this is the sample complexity threshold above which iterating from the uninformed initialisation $m^{t=0}=\varepsilon$ converges to $m=1$ for $\varepsilon$ small enough. Note that by definition we have $\alpha_{c}<\alpha_{\text {amp }}$ and $\alpha_{\text {it }}<\alpha_{\text {amp }}$.
\end{itemize}

In Figure 8 (left), we have $\alpha_{c}=1 / 2, \alpha_{\mathrm{it}}=1$ and $\alpha_{\mathrm{amp}} \approx 1.18$. The region $\alpha \in\left[\alpha_{\mathrm{it}}, \alpha_{\mathrm{amp}}\right]$ is known as the hard phase. In this region, it is information theoretically possible to fully reconstruct the signal, but GAMP fails to do so.

It is useful to have also a mental picture of these thresholds in terms of the free energy potential $\Phi(m)=\Phi\left(m, \hat{m}_{\star}\right)$, which is summarised in fig. 9:
\begin{itemize}
\item[-] The spinodal threshold $\alpha_{\mathrm{sp}}$ is defined as the threshold below which the free energy potential has only a single minima. We will denote it by $m_{1, \star}$.
\item[-] For $\alpha<\alpha_{c}<\alpha_{\mathrm{sp}}$, this minimum corresponds to zero overlap with the signal $m_{\star, 1}=0$ and therefore maximal mmse $=1$.
\end{itemize}
\begin{itemize}
\item[-] The $m=0$ minimum turns into a maximum at $\alpha=\alpha_{c}$, with a $m_{\star, 1}>0$ minimum developing nearby. This is the point in which AMP from random initialisation is able to develop small but non-zero correlation with the signal. Note that for the phase retrieval problem, this is also the point in which the Bayes-optimal posterior mean is able to develop correlation with the signal.
\item[-] At $\alpha=\alpha_{\mathrm{sp}}$, a second minimum $m_{\star, 2}>m_{\star, 1}$ discontinuously appear, corresponding to higher overlap but higher energy $\Phi\left(m_{\star, 2}\right)>\Phi\left(m_{\star, 2}\right)$.
\item[-] As $\alpha$ is increased, $m_{\star, 2}$ continuously lower in energy. At $\alpha_{\mathrm{it}}$, the two minima cross $\Phi\left(m_{\star, 1}\right)=$ $\Phi\left(m_{\star, 2}\right)$, and for $\alpha>\alpha_{\text {it }}$ we have $\Phi\left(m_{1, \star}\right)<\Phi\left(m_{\star, 2}\right)$. Therefore, up to $\alpha<\alpha_{\text {it }}$, the mmse is given by mmse $=1-m_{\star, 1}$, while above $\alpha>\alpha_{\text {it }}$ it is given by mmse $=1-m_{\star, 2}$. In the region $\alpha \in\left[\alpha_{\mathrm{it}}, \alpha_{\mathrm{amp}}\right]$ GAMP initialised from a random initial condition is not sub-optimal, and does not achieve the mmse. This region is the hard phase. Note that for the phase retrieval problem, we have $m_{\star, 2}=1$.
\item[-] As $\alpha$ is further increased, the first minimum $m_{1, \star}$ (which is now local), continuously rise in energy, until disappearing at $\alpha=\alpha_{\text {amp }}$. Above $\alpha>\alpha_{\text {amp }}, m_{\star, 2}$ is the only minimum, and GAMP initialised from a random initial condition is able to achieve the mmse.
\end{itemize}

The picture above arises in many different random estimation problems. However, some parts of it are specific to the phase retrieval problem. For instance, in the phase retrieval problem the weak recovery threshold is both the point in which the mmse and mse $_{\text {amp }}$ becomes non-zero. More generally, $\alpha_{c}$ is a computational threshold, and nothing prevents $\alpha_{c}$ to be above $\alpha_{\mathrm{it}}$ - in other words, there are problems in which the information theoretical transition occurs earlier than the computational weak recovery transition. This is the case for instance in the sparse subspace clustering problem (Pesce et al., 2022).

\subsection*{6.3 Weak recovery for general likelihood}

The derivation of the computational weak recovery threshold $\alpha_{c}$ for the phase retrieval problem in Section 6.2 can actually be carried over for generic likelihood. For simplicity, we focus on the Gaussian prior $\beta \sim \mathcal{N}(0,1)$

Existence of the uninformative fixed point - The first step is to find when $(\hat{m}, m)=(0,0)$ is a fixed point. Defining the update functions from eq. (6.10):
$$
\begin{equation*}
\Lambda_{y}(t)=\mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}(y, \sqrt{t} \eta, \rho-t) f_{\star}(y, \sqrt{t} \eta, \rho-t), \quad \Lambda_{\theta}(t)=\frac{\hat{m}}{1+\hat{m}} \tag{6.20}
\end{equation*}
$$
Note that $\hat{m}=0$ always imply $\hat{m}=0$. Therefore, it is sufficient to check when $\hat{m}=0$ is a fixed point. We have:
$$
f_{\star}(y, 0, \rho)=\frac{1}{\rho} \frac{\mathbb{E}_{z \sim \mathcal{N}(0, \rho)}\left[z P_{\star}(y \mid z)\right]}{\mathbb{E}_{z \sim \mathcal{N}(0, \rho)}\left[P_{\star}(y \mid z)\right]}
$$

(6.21)

(6.22)
Therefore, a sufficient condition for $\Lambda_{\theta}(0) \stackrel{!}{=} 0$ is for $P_{\star}(y \mid z)$ to be a symmetric function of $z: P_{\star}(y \mid-$ $z)=P_{\star}(y \mid z)$. Note both this condition is satisfied for the phase retrieval likelihood.

Stability of the uninformative fixed point - Now, we assume $(\hat{m}, m)=(0,0)$ is a fixed point. When is it stable? Lemma 1 says we should look for the Jacobian of $\left(\Lambda_{\theta}(t), \Lambda_{y}(t)\right)$. Starting by the $\Lambda_{\theta}$, it is easy to see that:
$$
\begin{equation*}
\Lambda_{\theta}^{\prime}(0)=1 . \tag{6.23}
\end{equation*}
$$

Turning now to $\Lambda_{y}$ :
$$
\begin{equation*}
\Lambda_{y}^{\prime}(0)=\int \mathrm{d} y \frac{\mathbb{E}\left[\left(\left(z^{2}-1\right) P_{\star}(y \mid \sqrt{\rho} z)\right)^{2}\right]}{\mathbb{E}\left[P_{\star}(y \mid \sqrt{\rho} z)\right]} \tag{6.24}
\end{equation*}
$$
Therefore, using lemma 1, the computational weak recovery threshold is given by:
$$
\begin{equation*}
\frac{1}{\alpha_{c}}=\int \mathrm{d} y \frac{\mathbb{E}\left[\left(\left(z^{2}-1\right) P_{\star}(y \mid \sqrt{\rho} z)\right)^{2}\right]}{\mathbb{E}\left[P_{\star}(y \mid \sqrt{\rho} z)\right]} \tag{6.25}
\end{equation*}
$$

\subsection*{6.4 To go further}

Optimality of AMP - As we discussed in Section 5.2.2, state evolution shows that GAMP is effectively performing gradient descent on the same free energy potential than the mmse estimator: the Bayes-optimal posterior mean. This highly non-trivial fact led to a conjecture that GAMP is the optimal polynomial time algorithm for a large class of random estimation problems, implying that the hard phase discussed above is a fundamental computational barrier.

This conjecture was partially proven by Celentano et al. (2020) for the more restrictive computational class of first order methods, algorithms that only perform matrix multiplication and apply entry-wise non-linear functions.

However, for general polynomial time algorithms the conjecture is known to be false. For instance, in the noiseless phase retrieval problem we discussed in section 6.2, Zadik et al. (2022) has shown that a Lenstra-Lenstra-Lovasz lattice basis reduction method is able to achieve perfect reconstruction at the information theoretical threshold $\alpha_{\mathrm{it}}=1$ with complexity $O\left(d^{6}\right)$. This algorithm exploits the specific geometry of the noiseless phase retrieval problem, and is not robust to noise.

Nevertheless, GAMP remains the best polynomial time algorithm which is robust to noise for most random estimation problems, and it is believed that the computational barriers described in this lectures do capture some fundamental notion of computational hardness. But this is the subject of ongoing research. See (Bandeira et al., 2022; Gamarnik, 2021) that go in this direction.

Relationship to the low-degree method - Interestingly, the computational weak recovery threshold derived in eq. (6.25) coincides exactly with the threshold derived from the low-degree method lower bound for functions with so-called generative exponent $k^{\star}=2$ (Damian et al., 2024).

Multi-index model - The computational weak recovery phase transition was studied in the context of Gaussian multi-index models by Troiani et al. (2024), who provided a full classification of which subspaces of the target $\operatorname{span}\left(\boldsymbol{W}_{\star}\right)$ are trivial, easy or hard to learn in the proportional high-dimensional limit.

Multi-layer networks - A multi-layer extension of GAMP was introduced and studied by (Manoel et al., 2017; Gabrié et al., 2018; Aubin et al., 2019, 2020).

\section*{Bibliographical notes}

For a review of computational-to-statistical gaps in the context of inference problems, see Zdeborová and Krzakala (2016).

The weak recovery threshold for generalised linear estimation with Gaussian design was derived by Mondelli and Montanari (2018), both in the real and complex cases. The GAMP full-recovery threshold was computed by Barbier et al. (2019) for different real channels, including phase retrieval. The complex case was studied by Maillard et al. (2020), who also generalised this discussion to right-invariant orthogonal matrices.

\section*{7 Well-specified ridge regression}

Let $\mathcal{D}=\left\{\left(\boldsymbol{x}_{i}, y_{i}\right)_{i} \in \mathbb{R}^{d+1}: i \in[n]\right\}$ denote training data. In this section, we consider well-specified ridge regression under a Gaussian design. This consists of the following problem empirical risk minimisation problem:
$$
\begin{equation*}
\min _{\boldsymbol{\theta} \in \mathbb{R}^{d}} \frac{1}{2} \sum_{i=1}^{n}\left(y_{i}-\left\langle\boldsymbol{\theta}, \boldsymbol{x}_{i}\right\rangle\right)^{2}+\frac{\lambda}{2}\|\boldsymbol{\theta}\|_{2}^{2} \tag{7.1}
\end{equation*}
$$
under the assumption that the data was generated from a linear model with Gaussian covariates:
$$
\begin{equation*}
y_{i}=\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}_{i}\right\rangle+z_{i}, \quad \boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0}_{d}, 1 / d \boldsymbol{\Omega}\right), \quad z_{i} \sim \mathcal{N}\left(0, \sigma^{2}\right) \tag{7.2}
\end{equation*}
$$
This is a particular case of the Gaussian covariate model introduced in Section 3 with $\boldsymbol{u}=\boldsymbol{v}(p=d)$, squared loss $\ell(y, z)=1 / 2(y-z)^{2}$ and $\ell_{2}$ penalty $r(\boldsymbol{\theta})=\lambda / 2\|\boldsymbol{\theta}\|_{2}^{2}$.

Before looking at the asymptotic solution, note that since this is a quadratic problem it admits a closed-form solution for the estimator:
$$
\begin{equation*}
\hat{\boldsymbol{\theta}}_{\lambda}(\mathcal{D})=\left(\boldsymbol{X}^{\top} \boldsymbol{X}+\lambda \boldsymbol{I}_{d}\right)^{-1} \boldsymbol{X}^{\top} \boldsymbol{y} \tag{7.3}
\end{equation*}
$$
where $\boldsymbol{X} \in \mathbb{R}^{n \times d}$ is the matrix obtained by stacking $\boldsymbol{x}_{i} \in \mathbb{R}^{d}$ row-wise and $\boldsymbol{y} \in \mathbb{R}^{n}$ is the vector of labels. Our goal is to get a high-dimensional characterisation of the empirical and population risks:
$$
\begin{equation*}
R\left(\hat{\boldsymbol{\theta}}_{\lambda}\right)=\mathbb{E}_{(\boldsymbol{x}, y)}\left[(y-\langle\hat{\boldsymbol{\theta}}, \boldsymbol{x}\rangle)^{2}\right], \quad \hat{R}_{n}\left(\hat{\boldsymbol{\theta}}_{\lambda}\right)=\frac{1}{n} \sum_{i=1}^{n}\left(y_{i}-\left\langle\hat{\boldsymbol{\theta}}_{\lambda}, \boldsymbol{x}_{i}\right\rangle\right)^{2} \tag{7.4}
\end{equation*}
$$
In the limit $n, d \rightarrow \infty$ with fixed $\alpha=n / d$. As the exercise below illustrates, this problem naturally leads to a random matrix theory problem, and could be naturally approached using results from this field.

Exercise 6. Show that the excess risk:
$$
\begin{equation*}
r\left(\hat{\boldsymbol{\theta}}_{\lambda}\right)=\mathbb{E}_{\boldsymbol{z}} \mathbb{E}_{(\boldsymbol{x}, y)}\left[\left(y-\left\langle\hat{\boldsymbol{\theta}}_{\lambda}, \boldsymbol{x}\right\rangle\right)^{2}\right]-\sigma^{2} \tag{7.5}
\end{equation*}
$$
can be decomposed in terms of a bias and variance term:
$$
\begin{equation*}
r\left(\hat{\boldsymbol{\theta}}_{\lambda}\right)=B+V \tag{7.6}
\end{equation*}
$$
with:
$$
\begin{align*}
& B=\lambda^{2}\left\langle\boldsymbol{\beta}_{\star},\left(\boldsymbol{X}^{\top} \boldsymbol{X}+\lambda \boldsymbol{I}_{d}\right)^{-1} \boldsymbol{\Omega}\left(\boldsymbol{X}^{\top} \boldsymbol{X}+\lambda \boldsymbol{I}_{d}\right)^{-1} \boldsymbol{\beta}_{\star}\right\rangle  \tag{7.7}\\
& V=\frac{\sigma^{2}}{d} \operatorname{Tr}\left\{\boldsymbol{\Omega}\left(\boldsymbol{X}^{\top} \boldsymbol{X}+\lambda \boldsymbol{I}_{d}\right)^{-2} \boldsymbol{X}^{\top} \boldsymbol{X}\right\} \tag{7.8}
\end{align*}
$$
Therefore, show that in the classical statistical limit $n \rightarrow \infty$ at fixed $d=O(1)$, we have:
$$
\begin{align*}
& \lim _{n \rightarrow \infty} B=\frac{(\lambda / \alpha)^{2}}{d}\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\lambda / \alpha \boldsymbol{I}_{d}\right)^{-2} \boldsymbol{\beta}_{\star}\right\rangle  \tag{7.9}\\
& \lim _{n \rightarrow \infty} V=\frac{\sigma^{2} \alpha}{d} \operatorname{Tr}\left\{\boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\lambda / \alpha \boldsymbol{I}_{d}\right)^{-2}\right\} \tag{7.10}
\end{align*}
$$

However, to illustrate our results from Section 4 we approach this problem the statistical physics way.

\subsection*{7.1 Asymptotic solution}

Well-specified ridge regression is perhaps the simplest empirical risk minimisation problem, and in this case all the integrals in the self-consistent equations eq. (4.91) can be done analytically:
$$
\begin{equation*}
\left\{\begin{array} { l }
{ \hat { v } = \frac { \alpha } { 1 + v } } \\
{ \hat { q } = \alpha ^ { \frac { \rho + \sigma ^ { 2 } + q - 2 m } { ( 1 + v ) ^ { 2 } } } } \\
{ \hat { m } = \frac { \alpha } { 1 + v } }
\end{array} \quad \left\{\begin{array}{l}
v=\frac{1}{d} \operatorname{Tr} \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{d}+\hat{v} \boldsymbol{\Omega}\right)^{-1} \\
q=\frac{1}{d} \operatorname{Tr}\left(\hat{q} \boldsymbol{\Omega}+\hat{m}^{2} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{d}+\hat{v} \boldsymbol{\Omega}\right)^{-2} \\
m=\frac{\hat{m}}{d} \operatorname{Tr} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\left(\lambda \boldsymbol{I}_{d}+\hat{v} \boldsymbol{\Omega}\right)^{-1}
\end{array}\right.\right. \tag{7.11}
\end{equation*}
$$
with the asymptotic population and empirical risks given by:
$$
\begin{align*}
\lim _{d \rightarrow \infty} & \mathbb{E}_{\mathcal{D}}\left[R\left(\hat{\boldsymbol{\theta}}_{\lambda}(\mathcal{D})\right)\right]=\rho+q_{\star}-2 m_{\star}  \tag{7.12}\\
\lim _{d \rightarrow \infty} & \mathbb{E}_{\mathcal{D}}\left[\hat{R}_{n}\left(\hat{\boldsymbol{\theta}}_{\lambda}(\mathcal{D})\right)\right]=\hat{q}_{\star}=\frac{\rho+q_{\star}-2 m_{\star}}{\left(1+\hat{v}_{\star}\right)^{2}} \tag{7.13}
\end{align*}
$$
with $q_{\star}, m_{\star}, v_{\star}$ solutions of the self-consistent equations eq. (7.11). Massaging these 6 equations, we can obtain a compact characterisation of the excess risk in terms of a single equation, see Appendix Appendix E. 1 for the details. Indeed, letting:
$$
\begin{equation*}
\nu=\frac{\lambda}{\hat{v}} \tag{7.14}
\end{equation*}
$$
we can show that the bias and variance decomposition of the excess risk can asymptotically written as:
$$
\begin{align*}
& B\left(\hat{\boldsymbol{\theta}}_{\lambda}\right) \underset{d \rightarrow \infty}{\sim} \mathcal{B}(\alpha, \lambda)=\frac{\alpha \nu_{\star}^{2} 1 / d\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}\left(\nu_{\star} \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-2} \boldsymbol{\beta}_{\star}\right\rangle}{\left.\alpha-1 / d \operatorname{Tr} \boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\nu_{\star} \boldsymbol{I}_{d}\right)^{-2}\right)}  \tag{7.15}\\
& V\left(\hat{\boldsymbol{\theta}}_{\lambda}\right) \underset{d \rightarrow \infty}{\sim} \mathcal{V}(\alpha, \lambda)=\sigma^{2} \frac{1 / d \operatorname{Tr} \boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\nu_{\star} \boldsymbol{I}_{d}\right)^{-2}}{\left.\alpha-1 / d \operatorname{Tr} \boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\nu_{\star} \boldsymbol{I}_{d}\right)^{-2}\right)} \tag{7.16}
\end{align*}
$$
where $\nu_{\star}(\alpha, \lambda)$ is the solution of the following self-consistent equation:
$$
\begin{equation*}
\alpha \nu-\lambda=\frac{\nu}{d} \operatorname{Tr} \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{d}\right)^{-1} . \tag{7.17}
\end{equation*}
$$
This result agrees with the random matrix theory derivations in the literature, e.g. (Hastie et al., 2022; Bach, 2024) - see bibliographical note below.

Note that in our replica derivation in Section 4, we worked with the unormalised empirical risk eq. (7.1), which differs from the convention adopted in other works such as (Bach, 2024), where the risk is normalised. These are related by constant factors of the sample complexity $\alpha$ and scaling of the regularisation magnitude $\lambda$.

Remark 9. The following traces appearing in the asymptotic expressions:
$$
\begin{equation*}
\mathrm{df}_{a}(\nu)=\operatorname{Tr} \boldsymbol{\Omega}^{a}\left(\boldsymbol{\Omega}+\lambda \boldsymbol{I}_{d}\right)^{-a}, \quad a=1,2 \tag{7.18}
\end{equation*}
$$
are known as degrees-of-freedom, and are classical quantities in the statistical learning analysis of ridge regression and kernel methods (Zhang, 2005; Caponnetto and De Vito, 2007). They are decreasing functions of $\lambda$, and quantify the effective dimensionality of the matrix $\boldsymbol{\Omega}$, and satisfy:
$$
\begin{equation*}
0 \leq \mathrm{df}_{2}(\lambda) \leq \mathrm{df}_{1}(\lambda) \leq \operatorname{rank}\left(\boldsymbol{\Omega}_{n}\right) \tag{7.19}
\end{equation*}
$$
with equality on the right at $\lambda=0^{+}$. The interpretation of the asymptotic results eq. (7.15) and (7.16) in terms of degrees-of-freedom was drawn by Bach (2024).

Comparing the classical statistical limit of the bias and variance eq. (7.9) and eq. (7.10) with the proportional asymptotic expression eq. (7.15) and (7.16), we remark that:
\begin{itemize}
\item[-] In the proportional asymptotics, we have a self-induced ridge regularisation $\lambda / \alpha \rightarrow \nu_{\star}(\alpha, \lambda)$ given by the solution of the self-consistent equation eq. (7.17). In particular, since $\lambda \mapsto \nu_{\star}(\alpha, \lambda)$ is an increasing function, the self-induced regularisation $\nu_{\star}(\alpha, \lambda) \geq \lambda$ is larger than the original regularisation (with equality when $\alpha \rightarrow \infty$ ).
\item[-] We have an additional multiplicative factor in both the bias and variance proportional to:
$$
\begin{equation*}
\frac{1}{\alpha} \leq \frac{1}{\alpha-1 / d \operatorname{Tr} \boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{d}\right)^{2}} \leq \frac{1}{\alpha-1} \tag{7.20}
\end{equation*}
$$
In particular, note that this term diverges if:
$$
\begin{equation*}
\mathrm{df}_{2}(\nu)=\operatorname{Tr} \boldsymbol{\Omega}^{2}\left(\boldsymbol{\Omega}+\nu_{\star} \boldsymbol{I}_{d}\right)^{2}=n \tag{7.21}
\end{equation*}
$$
\end{itemize}

\subsection*{7.2 Interpolator $\left(\lambda=0^{+}\right)$}

We now assume that $\boldsymbol{\Omega}$ is full-rank ${ }^{8}$, and consider the ridgeless or least-squares limit $\lambda \rightarrow 0^{+}$. In this case, the self-consistent equation reads:
$$
\begin{equation*}
\alpha \nu=\frac{\nu}{d} \operatorname{Tr} \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{d}\right)^{-1} \tag{7.22}
\end{equation*}
$$
Since $\operatorname{Tr} \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{p}\right) \leq d$, for $\alpha>1(n>d)$ this equation can only be satisfied by $\nu_{\star}(\alpha)=0$ - i.e. no self-induced regularisation. Inserting this in eq. (7.15) and (7.16):
$$
\begin{equation*}
\mathcal{B}(\alpha)=0, \quad \mathcal{V}(\alpha)=\frac{\sigma^{2}}{\alpha-1}, \quad \alpha>1 \tag{7.23}
\end{equation*}
$$
In the $\alpha<1$ regime, eq. (7.22) has a single solution non-zero solution $\nu_{\star}(\alpha)>0$ and such that:
$$
\begin{equation*}
\frac{1}{d} \operatorname{Tr} \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\nu_{\star}(\alpha) \boldsymbol{I}_{d}\right)^{-1}=\alpha . \tag{7.24}
\end{equation*}
$$
The exact solution depends on the details of $\boldsymbol{\Omega} \in \mathbb{R}^{d \times d}$. Note that in this case, since:
$$
\begin{equation*}
0 \leq \mathrm{df}_{2}\left(\nu_{\star}(\alpha)\right) \leq \mathrm{df}_{1}\left(\nu_{\star}(\alpha)\right)=n \tag{7.25}
\end{equation*}
$$
we will have a divergence of the excess risk only if the two degrees of freedom coincide: $\operatorname{df}_{2}\left(\nu_{\star}(\alpha)\right)=n$. For example, for an isotropic covariance $\boldsymbol{\Omega}=\boldsymbol{I}_{d}$, we have:
$$
\begin{equation*}
\nu_{\star}(\alpha)=\frac{1}{\alpha}-1, \quad \alpha>1 \tag{7.26}
\end{equation*}
$$
ad therefore the bias and variables are given by:
$$
\begin{equation*}
\mathcal{B}(\alpha)=\frac{\alpha^{2} \rho}{1-\alpha}, \quad \mathcal{V}(\alpha)=\frac{\alpha \sigma^{2}}{1-\alpha} . \tag{7.27}
\end{equation*}
$$
where $\rho=1 / d\left\|\boldsymbol{\beta}_{\star}\right\|_{2}^{2}$. Therefore, we have a divergence of both the bias and variance at $\alpha=1$.

\footnotetext{
${ }^{8} \operatorname{rank}(\boldsymbol{\Omega})=d$
}

\section*{Bibliographical note}

There is a vast literature on ridge regression under Gaussian design. On the physics side, one of the earliest derivations we are aware for the exact asymptotic risk appeared in (Hertz, 1991; Krogh and Hertz, 1991, 1992), under isotropic covariates and isotropic random signal. This same case was rigorously studied by (Karoui, 2013; Dicker, 2016), and later generalised to anisotropic covariance by Dobriban and Wager (2018) and anisotropic random signal by Wu and Xu (2020). The case of deterministic signal was recently treated in Hastie et al. (2022). Non-asymptotic multiplicative bounds for the risk were proven by Cheng and Montanari (2022). All the aforementioned results are based on a RMT treatment of the problem. An analogous result for the isotropic case was proven with Convex Gaussian min-max theorem (CFMT) in Thrampoulidis et al. (2015).

\section*{Part IV \\ Lecture 4 - Shallow networks}

\section*{8 The random features model}

In this lecture we turn our attention to perhaps the simplest of the neural network models: two-layer neural networks at initialisation, also known as the random features (RF) model. This consists of parametric functions of the type:
$$
\begin{equation*}
f(\boldsymbol{x})=\frac{1}{\sqrt{p}} \sum_{j=1}^{p} a_{j} \sigma\left(\left\langle\boldsymbol{w}_{j}^{0}, \boldsymbol{x}\right\rangle\right) \tag{8.1}
\end{equation*}
$$
where the first-layer weights $\boldsymbol{w}_{j}^{0}$ are randomly drawn and fixed at their initial value, and the first layer weights $a_{j}$ are trained via empirical risk minimisation with training data $\mathcal{D}=\left\{\left(\boldsymbol{x}_{i}, y_{i}\right): i \in[n]\right\}$ :
$$
\begin{equation*}
\min _{\boldsymbol{a} \in \mathbb{R}^{p}} \frac{1}{2 n} \sum_{i=1}^{n}\left(y_{i}-\frac{1}{\sqrt{p}}\left\langle\boldsymbol{a}, \sigma\left(\boldsymbol{W}_{0}, \boldsymbol{x}_{i}\right\rangle\right)\right)^{2}+\frac{\lambda}{2}\|\boldsymbol{a}\|_{2}^{2} . \tag{8.2}
\end{equation*}
$$
where we have defined the first-layer weight matrix $\boldsymbol{W}_{0} \in \mathbb{R}^{p \times d}$ with rows $\boldsymbol{w}_{0, j} \in \mathbb{R}^{p}$ and the second layer vector $\boldsymbol{a} \in \mathbb{R}^{p}$.

The RF model was first introduced by Balcan et al. (2006); Rahimi and Recht $(2007,2008)$ as a computationally efficient approximation scheme to kernel methods ${ }^{9}$. Indeed, assuming the rows of $\boldsymbol{W}_{0} \in \mathbb{R}^{p \times d}$ to be independently drawn $\boldsymbol{w}_{0, j} \sim p_{\boldsymbol{w}}$ from some distribution, the (random) features map can be seen as an empirical approximation of a kernel:
$$
\begin{equation*}
K\left(\boldsymbol{x}, \boldsymbol{x}^{\prime}\right)=\mathbb{E}_{\boldsymbol{w}}\left[\sigma(\langle\boldsymbol{w}, \boldsymbol{x}\rangle) \sigma\left(\left\langle\boldsymbol{w}, \boldsymbol{x}^{\prime}\right\rangle\right)\right] \approx \frac{1}{p} \sum_{j=1}^{p} \sigma\left(\left\langle\boldsymbol{w}_{j}, \boldsymbol{x}\right\rangle\right) \sigma\left(\left\langle\boldsymbol{w}_{j}, \boldsymbol{x}^{\prime}\right\rangle\right) \tag{8.3}
\end{equation*}
$$
The simplest example are translationally-invariant kernel $K\left(\boldsymbol{x}, \boldsymbol{x}^{\prime}\right)=\kappa\left(\left\|\boldsymbol{x}-\boldsymbol{x}^{\prime}\right\|_{2}\right)$, which can be explicitly constructed with random Fourier features (Rahimi and Recht, 2007) by choosing $p_{\boldsymbol{w}}$ accordingly. Defining the feature matrix $\Phi \in \mathbb{R}^{n \times p}$ obtained by stacking $\boldsymbol{\varphi}\left(\boldsymbol{x}_{i}\right)$ row-wise and the response vector $\boldsymbol{y} \in \mathbb{R}^{n}$, eq. (8.2) admits an unique closed-form solution given by:
$$
\begin{align*}
\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{\Phi}, \boldsymbol{y}) & =\frac{1}{n}\left(\frac{1}{n} \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}+\lambda \boldsymbol{I}_{p}\right)^{-1} \boldsymbol{\Phi}^{\top} \boldsymbol{y} \\
& =\frac{1}{n} \boldsymbol{\Phi}^{\top}\left(\frac{1}{n} \boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}+\lambda \boldsymbol{I}_{n}\right)^{-1} \boldsymbol{y} . \tag{8.4}
\end{align*}
$$

\footnotetext{
${ }^{9}$ Using the kernel trick, a kernel predictor $f(\boldsymbol{x})=\sum_{i=1}^{n} c_{i} K\left(\boldsymbol{x}, \boldsymbol{x}_{i}\right)$ involves $O(n d)$ operations, while a RF approximation $f(\boldsymbol{x})=\left\langle\boldsymbol{a}, \sigma\left(\boldsymbol{W}_{0} \boldsymbol{x}\right)\right\rangle$ involves $O(p+d)$ operations.
}

Note the two expressions are related by a simple matrix identity. This is a direct consequence of the fact the (regularised) empirical risk is a quadratic, strongly convex problem for all $\lambda>0$. In particular, in the limit $\lambda \rightarrow 0^{+}$, we have:
$$
\begin{equation*}
\hat{a}_{0}(\boldsymbol{\Phi}, \boldsymbol{y})=\boldsymbol{\Phi}^{\dagger} \boldsymbol{y} \tag{8.5}
\end{equation*}
$$
where $(\cdot)^{\dagger}$ is the Moore-Penrose pseudo-inverse ${ }^{10}$. Note this is equivalent to the least-squares predictor when $n \geq p$.

\subsection*{8.1 Setting \& Assumptions}

Our main working assumption concerning the data distribution are the following:
Assumption 1 (Gaussian covariates). We assume the covariates are i.i.d. Gaussian variables with zero mean and unit variance, in other words: $\boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0}, 1 / d \boldsymbol{I}_{d}\right)$ independently for all $i \in[n]$.

Assumption 2 (Target function). Given the covariates $\boldsymbol{x}_{i} \in \mathbb{R}^{d}$, we assume the responses are given by:
$$
\begin{equation*}
y_{i}=f_{\star}\left(\boldsymbol{x}_{i}\right)+\varepsilon_{i}, \tag{8.6}
\end{equation*}
$$
with $f_{\star} \in L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$ and $\varepsilon \sim \mathcal{N}\left(0, \sigma^{2}\right)$. For simplicity, we will also assume $\mathbb{E}[f(\boldsymbol{x})]=0$ so that the responses are centered $\mathbb{E}[y]=0$.

As in our previous discussion on high-dimensional asymptotics, in the following we will mostly focus on a proportional scaling.

Assumption 3 (Proportional asymptotics). We assume $p, d, n \rightarrow \infty$ at fixed rates $\alpha:=n / p, \gamma:=p / d$.
A few comments about these assumptions are in place:
\begin{itemize}
\item[-] The function $f_{\star}: \mathbb{R}^{d} \rightarrow \mathbb{R}$ is often refereed as the target function in the learning theory literature and as teacher function in the Statistical Physics of learning literature. Indeed, the idea of studying the typical properties of a predictor $f \in \mathcal{H}$ in learning a random target $f_{\star}$ function dates back to (Gardner and Derrida, 1989) in the Statistical Physics literature, where it is known as the teacher-student framework.
\item[-] Assumption 1 implies that the covariates are isotropic, and therefore the structure in the training data lies entirely in the target function $f_{\star}$. Of course, real data is structured, with important directions in the covariates typically correlating with the responses $y_{i}$. For instance, a simple principal component analysis (PCA) on MNIST is enough to reveal some information about the clustered structure of the digits. Therefore, we intuitively expect the results derived under the Gaussian assumption on the covariates 1 to represent an upper bound on the generalisation properties of networks trained on real data.
\item[-] Note that the assumption on the existence of a target function $f_{\star}$ in Assumption 2 is not really restrictive, since we can always take $f_{\star}$ to be the Bayes predictor. The restrictive aspect of Assumption 2 is to assume that $f_{\star} \in L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$ and the noise is additive Gaussian.
\item[-] Note that in practice it is hard to distinguish what is a natural scaling assumption for $n, p, d$. For instance, say we want to fit MNIST, a data set with $n=70000$ samples of dimension $d=784$, do we have $n=\Theta(d), n=\Theta\left(d^{1.5}\right)$ or $n=\Theta\left(d^{2}\right)$ ? As we will see later, in many different problems this distinction is not important, as the asymptotic results derived under a tractable scaling are close to their non-asymptotic counterpart.
\end{itemize}

\footnotetext{
${ }^{10}$ A simple characterisation of the Moore-Penrose pseudo-inverse of retangular matrix $\boldsymbol{A} \in \mathbb{R}^{m \times n}$ is given in terms its SVD. Letting $\boldsymbol{A}=\sum_{j=1}^{r} \lambda_{j} \boldsymbol{u}_{j} \boldsymbol{v}_{j}^{\top}$ with $r=\operatorname{rank}(A)$, we have $\boldsymbol{A}^{\dagger}=\sum_{j=1}^{r} \lambda_{j}^{-1} \boldsymbol{v}_{j} \boldsymbol{u}_{j}^{\top} \in \mathbb{R}^{n \times m}$.
}

\subsection*{8.2 Fundamental limitations in the high-dimensional regime}

The ridge operator in eq. (8.4):
$$
\begin{equation*}
\boldsymbol{y} \in \mathbb{R}^{n} \mapsto \frac{1}{n}\left(\frac{1}{n} \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}+\lambda \boldsymbol{I}_{p}\right)^{-1} \boldsymbol{\Phi}^{\top} \boldsymbol{y} \tag{8.7}
\end{equation*}
$$
projects the response onto the column-space of $\operatorname{Image}\left(\Phi^{\top}\right) \subset \mathbb{R}^{p}$, which is a linear subspace of the feature space. To see this mathematically, denote by $\boldsymbol{\Phi}=\sum_{j=1}^{r} \lambda_{j} \boldsymbol{u}_{j} \boldsymbol{v}_{j}^{\top}$ the singular-value decomposition of the features $\boldsymbol{\Phi}$ with $r:=\operatorname{rank}(\boldsymbol{\Phi}) \leq \min (n, p)$. Then, we can re-write eq. (8.5) as:
$$
\begin{equation*}
\hat{\boldsymbol{a}}_{\lambda}(\Phi, \boldsymbol{y})=\sum_{j=1}^{r} \frac{\lambda_{j}}{\lambda_{j}^{2}+n \lambda}\left\langle\boldsymbol{u}_{j}, \boldsymbol{y}\right\rangle \boldsymbol{v}_{j} \tag{8.8}
\end{equation*}
$$
Therefore, the predictor $f\left(\boldsymbol{x} ; \hat{\boldsymbol{a}}_{\lambda}\right)=\left\langle\hat{\boldsymbol{a}}_{\lambda}, \boldsymbol{\varphi}(\boldsymbol{x})\right\rangle$ can learn at best a linear component of the target function $f_{\star}$ in the space spanned by the features $\boldsymbol{\varphi}(\boldsymbol{x})$. For instance, in the vanilla ridge case $\boldsymbol{\varphi}(\boldsymbol{x})=\boldsymbol{x}$ this would imply that only a linear component of the target can be learned: $f_{\star}(\boldsymbol{x})=\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}\right\rangle+f_{\star}^{>1}(\boldsymbol{x})$, with the non-linear component $f_{\star}^{>1}$ effectively behaving as part of the label noise when projected on $\hat{\boldsymbol{a}}_{\lambda}$. A non-linear feature map $\boldsymbol{\varphi}(\boldsymbol{x})$ therefore allows, in principle, to learn higher order, non-linear components.

To make this discussion more concrete, it is useful to decompose the target function in an orthonormal basis with respect to the distribution of the covariates. Since we assume $\boldsymbol{x}_{i} \sim \mathcal{N}\left(0,1 / d \boldsymbol{I}_{d}\right)$, this is given by the Hermite polynomials:
$$
\begin{equation*}
f_{\star}(\boldsymbol{x})=\sum_{\boldsymbol{\alpha} \in \mathbb{N}^{d}} c_{\boldsymbol{\alpha}} h_{\boldsymbol{\alpha}}(\boldsymbol{x}) \tag{8.9}
\end{equation*}
$$
where $h_{\boldsymbol{\alpha}}(\boldsymbol{x})$ are the Hermite tensors, which form an orthonormal basis of $L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$. See Appendix A for a detailed introduction. This basis induces an orthogonal decomposition of $L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)=\bigoplus_{\ell \geq 1} V_{\kappa}$, where $V_{\kappa}$ is the linear space spanned by polynomials of degree $\ell=|\boldsymbol{\alpha}|$. The coefficients $c_{\boldsymbol{\alpha}}$ quantify how much of the total energy of the target $\left\|f_{\star}\right\|_{\gamma_{d}}^{2}=\sum_{\boldsymbol{\alpha}} c_{\boldsymbol{\alpha}}^{2}$ lies in each subspace.

Assuming the features $\boldsymbol{\Phi}$ are full-rank $r=\min (n, p)^{11}$, since the ridge predictor in eq. (8.8) spans a linear subspace of dimension $r$, a naive power counting suggests that to learn the component of the target in subspace $V_{\ell}$ requires $r=O\left(d^{\ell}\right)$, with the minimum between the number of samples $n$ and the width $p$ being the bottleneck for approximating $V_{\ell}$. Therefore, in a polynomial scaling regime $n, p=\Theta\left(d^{\ell}\right)$, we can learn at best a degree $\ell$ polynomial approximation of the target function $f_{\star}$. In particular, under the proportional asymptotics Assumption 3 which will be our focus in the following, it is enough to consider a linear target function $f_{\star}(\boldsymbol{x})=\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}\right\rangle$.

It is important to keep in mind the discussion in this section is specific to ridge regression.

\subsection*{8.3 Gaussian universality}

An important consequence of the discussion in Section 8.2 is that in the high-dimensional limit a random features map sees the target function at a limited resolution. This discussion can be made more quantitative, and is at the heart of the exact asymptotic characterisation of the generalisation error that will be discussed in Section 8.4. Considering the expansion of the feature map in the Hermite basis:
$$
\begin{equation*}
\varphi_{j}(\boldsymbol{x})=\sigma\left(\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{x}\right\rangle\right)=\sum_{\ell \geq 0} b_{\ell} h_{\ell}\left(\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{x}\right\rangle\right) \tag{8.10}
\end{equation*}
$$

\footnotetext{
${ }^{11}$ For instance, for $\boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0},{ }^{1} / d \boldsymbol{I}_{d}\right)$ and $\boldsymbol{w}_{0, j} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{d}\right), \boldsymbol{\Phi}=\frac{1}{\sqrt{p}} \sigma\left(\boldsymbol{X} \boldsymbol{W}_{0}^{\top}\right)$ will be a full-rank matrix with high-probability with respect to $\boldsymbol{X}, \boldsymbol{W}$.
}

Its first and second moments are given by:
$$
\begin{align*}
& \mathbb{E}_{\boldsymbol{x}}\left[\sigma\left(\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{x}\right\rangle\right)\right]=b_{0}  \tag{8.11}\\
& \mathbb{E}_{\boldsymbol{x}}\left[\sigma\left(\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{x}\right\rangle\right) \sigma\left(\left\langle\boldsymbol{w}_{0, k}, \boldsymbol{x}\right\rangle\right)\right]=\sum_{\ell \geq 0} b_{\ell}^{2}\left(\frac{\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{w}_{0, k}\right\rangle}{d}\right)^{\ell} \tag{8.12}
\end{align*}
$$
In particular, note that if $\boldsymbol{w}_{0, j} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{d}\right)$, with high-probability $1 / d\left\langle\boldsymbol{w}_{0, j}, \boldsymbol{w}_{0, k}\right\rangle=O\left(d^{-1 / 2}\right)$ for $j \neq k$ and $1 / d\left\|\boldsymbol{w}_{0, j}\right\|^{2}=1$, meaning that to leading order in $d$, the features population covariance $\boldsymbol{\Omega}=$ $\mathbb{E}_{\boldsymbol{x}}\left[\boldsymbol{\varphi}(\boldsymbol{x}) \boldsymbol{\varphi}(\boldsymbol{x})^{\top}\right]$ is given by ${ }^{12}$ :
$$
\begin{equation*}
\boldsymbol{\Omega}=b_{0}^{2} \mathbf{1}_{p} \mathbf{1}_{p}^{\top}+b_{1}^{2} \frac{\boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}}{d}+b_{\star}^{2} \boldsymbol{I}_{p}+o_{\mathbb{P}, d}(1) \tag{8.13}
\end{equation*}
$$
where we have defined:
$$
\begin{equation*}
b_{\star}^{2}=\sum_{\ell \geq 2} b_{\ell}^{2}=\mathbb{E}_{z \sim \mathcal{N}(0,1)}\left[\sigma(z)^{2}\right]-b_{0}^{2}-b_{1}^{2} \tag{8.14}
\end{equation*}
$$
This implies that under the proportional high-dimensional limit in Assumption 3, the features $\boldsymbol{\varphi}(\boldsymbol{x})=$ $\sigma\left(\boldsymbol{W}_{0} \boldsymbol{x}\right)$ have the same first and second moments as the following Gaussian covariates:
$$
\begin{equation*}
\boldsymbol{g}=b_{0} \mathbf{1}_{p}+b_{1} \boldsymbol{W}_{0} \boldsymbol{x}+b_{\star} \boldsymbol{z}, \quad \boldsymbol{z} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{p}\right) \tag{8.15}
\end{equation*}
$$
It is not hard to show this equivalence also holds for higher moments. This suggests that in the proportional high-dimensional limit, we can trade the study of the original non-linear random features model in eq. (8.2) for the study of an equivalent Gaussian covariate model. This is an instance of a more general universality phenomenon, known as a Gaussian equivalence.

Definition 1 (Gaussian equivalence principle). Let $\mathcal{D}=\left\{\left(\boldsymbol{x}_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ denote training data generated as follows:
$$
\begin{equation*}
y_{i}=f_{\star}\left(\boldsymbol{x}_{i}\right)+\varepsilon_{i}, \quad \boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0}, 1 / d \boldsymbol{I}_{d}\right) \quad \text { independently } \tag{8.16}
\end{equation*}
$$
And consider the following empirical risk minimisation problem:
$$
\begin{equation*}
\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{y}, \boldsymbol{\Phi})=\underset{\boldsymbol{a} \in \mathbb{R}^{p}}{\operatorname{argmin}} \frac{1}{n} \sum_{i=1}^{n} \ell\left(y_{i},\left\langle\boldsymbol{a}, \boldsymbol{\varphi}\left(\boldsymbol{x}_{i}\right)\right\rangle\right)+\lambda r(\boldsymbol{a}) . \tag{8.17}
\end{equation*}
$$
where $\boldsymbol{\varphi}: \mathbb{R}^{d} \rightarrow \mathbb{R}^{p}$ is a feature map, $\ell$ and $r$ convex loss and regularisation functions, respectively. Define the equivalent Gaussian covariate model:
$$
\begin{equation*}
\boldsymbol{g}_{i} \sim \mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Omega}), \quad \text { with } \quad \boldsymbol{\mu}=\mathbb{E}_{\boldsymbol{x}}[\boldsymbol{\varphi}(\boldsymbol{x})], \quad \boldsymbol{\Omega}=\operatorname{Cov}_{\boldsymbol{x}}(\boldsymbol{\varphi}(\boldsymbol{x})) \tag{8.18}
\end{equation*}
$$
Then, we say a Gaussian equivalence principle (GEP) holds if under a high-dimensional asymptotics $d \rightarrow \infty$ the following hold:
$$
\begin{align*}
& \mathbb{E}_{\boldsymbol{X}}\left|R\left(\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{\Phi}, \boldsymbol{y})\right)-R\left(\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{G}, \boldsymbol{y})\right)\right| \rightarrow 0  \tag{8.19}\\
& \mathbb{E}_{\boldsymbol{X}}\left|\hat{R}\left(\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{\Phi}, \boldsymbol{y}) ; \mathcal{D}\right)-\hat{R}\left(\hat{\boldsymbol{a}}_{\lambda}(\boldsymbol{G}, \boldsymbol{y}) ; \mathcal{D}\right)\right| \rightarrow 0 \tag{8.20}
\end{align*}
$$
A few remarks about in place.

\footnotetext{
${ }^{12}$ Note this is normalised such that $\operatorname{Tr} \boldsymbol{\Omega}=\Theta(p)$
}
\begin{itemize}
\item[-] As the name suggests, we view Gaussian equivalence as a principle rather than a theorem. The reason is that different Gaussian equivalence results holding for different hypotheses, loss functions, regularisations and scaling limits co-exist in the literature. Each has its particular assumptions and rather than discussing a problem-specific theorem, we take the broader viewpoint of Gaussian universality as a principle.
\item[-] Note that the GEP stated above goes beyond the equivalence of the population covariances discussed above. Indeed, the equivalence on the level of the errors is stronger than equivalence on the level of the population covariance. In particular, for ridge regression this also requires an equivalence on the level of the resolvent of the empirical covariance matrix.
\item[-] Note that the GEP implies that the empirical feature matrix decomposes in two pieces:
$$
\begin{equation*}
\Phi=b_{0} \mathbf{1}_{n} \mathbf{1}_{p}^{\top}+b_{1} \boldsymbol{X} \boldsymbol{W}_{0}^{\top}+b_{\star} \boldsymbol{Z} \tag{8.21}
\end{equation*}
$$
The first term is a just a rank-one spike due to the mean of the features. Assuming $n, p \geq d$, the second term consists of a rank $d$ matrix, and comes from the low-frequency components of the feature map. Finally, the last term is a random Gaussian matrix of rank $\min (n, p)$ and variance given by the remaining, high-frequency components of the feature map. Note this decomposition generalises to a polynomial scaling $n, d=\Theta\left(d^{\ell}\right)$, see Section 4.4 in (Misiakiewicz and Montanari, 2023) for a discussion.
\end{itemize}

\subsection*{8.4 High-dimensional asymptotics}

To simplify the discussion, in this section we will make the following additional assumptions on the top of Assumption 1 and 2:

Assumption 4. Assume that:
\begin{itemize}
\item[-] The activation function $\sigma$ has zero mean $b_{0}=0$. Note this holds for odd activation functions such as tanh.
\item[-] The target coefficients are i.i.d. Gaussian $\boldsymbol{\beta}_{\star} \sim \mathcal{N}\left(\mathbf{0}_{d}, \boldsymbol{I}_{d}\right)$.
\end{itemize}

The discussion in Section 8.2 and 8.3 suggests that in the proportional limit, the random features ridge regression defined in eq. (8.2) is equivalent to ridge regression on the following Gaussian covariate model:
$$
\begin{equation*}
\min _{\boldsymbol{a} \in \mathbb{R}^{p}} \frac{1}{2 n} \sum_{i=1}^{n}\left(\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}_{i}\right\rangle+\varepsilon_{i}-\left\langle\boldsymbol{a}, \boldsymbol{g}_{i}\right\rangle\right)^{2}+\frac{\lambda}{2}\|\boldsymbol{a}\|_{2}^{2} . \tag{8.22}
\end{equation*}
$$
where $(\boldsymbol{x}, \boldsymbol{g}) \in \mathbb{R}^{d+p}$ are jointly Gaussian vectors:
$$
\begin{equation*}
(\boldsymbol{x}, \boldsymbol{g}) \sim \mathcal{N}\left(\mathbf{0}_{d+p},\left[\begin{array}{cc}
1 / d \boldsymbol{I}_{d} & 1 / \sqrt{d p} \boldsymbol{\Phi}^{\top} \\
1 / \sqrt{d p} \boldsymbol{\Phi} & 1 / p \boldsymbol{\Omega}
\end{array}\right]\right) \tag{8.23}
\end{equation*}
$$
with covariances given by:
$$
\begin{equation*}
\boldsymbol{\Phi}=b_{0} \boldsymbol{W}_{0} \in \mathbb{R}^{p \times d}, \quad \boldsymbol{\Omega}=b_{1}^{2} \frac{\boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}}{d}+b_{\star}^{2} \boldsymbol{I}_{p} \in \mathbb{R}^{p \times p} \tag{8.24}
\end{equation*}
$$
This is a particular case of the model introduced in Section 3! Therefore, we can readily apply the equations we have derived for the Gaussian covariate model to derive the asymptotic excess risk for the random features model. This is given by:

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-44.jpg?height=595&width=822&top_left_y=203&top_left_x=621}
\captionsetup{labelformat=empty}
\caption{Figure 10: Test error of the random features ridge regressor as function the the number of the normalised width $p / n$ at fixed $n / d=1.5$ and $\lambda=0^{+}$. The solid line denote the theoretical result obtained from iterating the self-consistent eq. (8.29), and points denote finite-size simulations with $d=500$.}
\end{figure}

Result 1 (Asymptotic error for RFRR). Consider the random features ridge regression problem in eq. (8.22) under Gaussian design (1). Then, under Assumption 4, the asymptotic excess risk in the limit $n, p, d \rightarrow \infty$ at fixed rates $\alpha=n / d$ and $\gamma=p / d$ is given by:
$$
\begin{equation*}
\lim _{d \rightarrow \infty} R\left(\hat{\boldsymbol{a}}_{\lambda}\right)-\sigma^{2}=\mathcal{B}(\alpha, \gamma, \lambda)+\mathcal{V}(\alpha, \gamma, \lambda) \tag{8.25}
\end{equation*}
$$
where the limiting bias $\mathcal{B}$ and variance $\mathcal{V}$ are given by:
$$
\begin{align*}
& \mathcal{B}(\alpha, \gamma, \lambda)=\frac{n / d \operatorname{Tr}\left\{\left(b_{\star}^{2}+\nu\left(\nu+b_{\star}^{2}\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0}^{\top} \boldsymbol{W}_{0}\right)\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0}^{\top} \boldsymbol{W}_{0}\right)\right\}}{n-\mathrm{df}_{2}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}\right)} \\
& \mathcal{V}(\alpha, \gamma, \lambda)=\sigma^{2} \frac{\mathrm{df}_{2}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}\right)}{n-\mathrm{df}_{2}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}\right)} \tag{8.26}
\end{align*}
$$
where $\boldsymbol{R}$ is the resolvent matrix:
$$
\begin{equation*}
\boldsymbol{R}(\nu ; \boldsymbol{A})=(\nu+\boldsymbol{A})^{-1} \tag{8.27}
\end{equation*}
$$
$\mathrm{df}_{\alpha}$ are the degrees of freedom, also known as effective dimensions:
$$
\begin{equation*}
\mathrm{df}_{\alpha}(\nu ; \boldsymbol{A})=\operatorname{Tr} \boldsymbol{A}^{\alpha}(\nu+\boldsymbol{A})^{-\alpha}, \quad \alpha \in\{1,2\} \tag{8.28}
\end{equation*}
$$
and $\nu$ is the solution of the following self-consistent equation:
$$
\begin{equation*}
n-\frac{p \lambda}{\nu}=\mathrm{df}_{1}\left(\nu+b_{\star}^{2} ; b_{1}^{2} / d \boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}\right) \tag{8.29}
\end{equation*}
$$

See appendix E. 3 for the derivation from the GCM. This result allow us to fully characterise the risk as a function of the random features activation function $\sigma$ (which define $b_{1}, b_{\star}$ ) and the first-layer weights $\boldsymbol{W}_{0} \in \mathbb{R}^{p \times d}$. In particular, if $\frac{1}{d} \boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}$ admits an asymptotic spectral distribution $\mu$, all the traces above can be written as one-dimensional integrals with respect to $\mu$. Figure 10 illustrates the test error of the random features interpolator as a function of the number of the network width, obtained from eq. (8.26). For $p / n<1$, we observe the U-shapped curved from the classical bias-variance tradeoff. Note the interpolating peak at $n=p$. Differently from the well-specified ridge regression case discussed in section 7, the error keeps decreasing beyond the interpolation point $p / n>1$. This is known as the double descent behaviour (Belkin et al., 2019).

\subsection*{8.5 To go further}

Beyond proportional regime - A GEP for the spectrum of kernel matrices in the power-law scaling was proven in (Dubova et al., 2023; Lu and Yau, 2022). Similarly, universality results for the performance of kernel ridge regression in the polynomial scaling appeared (Canatar et al., 2021; Xiao et al., 2023; Misiakiewicz and Saeed, 2024), for support vector machines in Opper and Urbanczik (2001); Dietrich et al. (1999) and for random features ridge regression in (Hu et al., 2024; Aguirre-López et al., 2024)

Deep random features - Fan and Wang (2020) provided a characterisation of the resolvent of deep random feature maps with i.i.d. Gaussian weights in the proportional regime. A GEP for the error was proven by (Schröder et al., 2023; Bosch et al., 2023a), and extended to correlated weights by Schröder et al. (2024).

Mixture distributions - Refinetti et al. (2021) derived a GEP for random features on Gaussian mixture distribution. Dandi et al. (2024) proved a GEP for mixture models.

Limitations of universality - Finally, several authors have discussed the limitations of GEP in different contexts, see (Gerace et al., 2024; Pesce et al., 2023; Tomasini et al., 2022; Cheng et al., 2024)

\section*{Bibliographical notes}
\begin{itemize}
\item[-] Universality is a rich topic that crosses different disciplines, such as Statistical Physics (Marinari et al., 1994; Parisi and Potters, 1995; Parisi and Rizzo, 2010; Franz et al., 2017), Random Matrix Theory (Johansson, 2001; Ben Arous and Péché, 2005; Tao and Vu, 2011; Erdős et al., 2012), Signal Processing (Donoho and Tanner, 2009; Korada and Montanari, 2011) and Statistics (Panahi and Hassibi, 2017; Montanari and Nguyen, 2017; Abbasi et al., 2019).
\item[-] A precursor of Gaussian equivalence for the random features model is (Karoui, 2010), who showed that in the proportional asymptotics the spectrum of a random kernel matrix is equivalent to the spectrum of a shifted linear kernel. Other hints also appeared in (Pennington and Worah, 2017; Louart et al., 2018), where the resolvent of the empirical random features covariance was characterised, also under the proportional limit.
\item[-] The GEP for the RF model, as formulated in Definition 1, appeared around the same time in (Mei and Montanari, 2022; Goldt et al., 2020). Mei and Montanari (2022) provided a rigorous random matrix proof for random features ridge regression in the proportional asymptotics. This discussion was generalised by Gerace et al. (2020) to general convex loss functions. A central limit for one-dimensional projections of RF was proven in (Goldt et al., 2022; Hu and Lu, 2022). Hu and Lu (2022) combined this result with a Lindeberg argument to establish the universality of the test and training errors under general convex losses. This was extended to general convex regularisers by Bosch et al. (2023b). A GEP for general feature maps was formulated by Loureiro et al. (2021), who also studied its validity in real data. Montanari and Saeed (2022) proposed a refined interpolation scheme and proved universality for sub-Gaussian and NTK features.
\end{itemize}

\section*{Appendix}

\section*{A Basics of Hermite polynomials}

\section*{A. 1 Scalar Hermite polynomials}

Let $\gamma: \mathbb{R} \rightarrow \mathbb{R}$ denote the standard normal probability density function (pdf):
$$
\begin{equation*}
\gamma(z)=\frac{1}{\sqrt{2 \pi}} e^{-\frac{1}{2} z^{2}} \tag{A.1}
\end{equation*}
$$
We denote by $L^{2}(\mathbb{R}, \gamma)$ the space of functions which are square-integrable with respect to $\gamma$ :
$$
\begin{equation*}
L^{2}(\mathbb{R}, \gamma):=\left\{f: \mathbb{R} \rightarrow \mathbb{R}: \mathbb{E}_{Z \sim \gamma}\left[|f(Z)|^{2}\right]=\int_{\mathbb{R}} \gamma(\mathrm{d} z)|f(z)|^{2}<\infty\right\} \tag{A.2}
\end{equation*}
$$
Note that this coincides with the space of real functions which have finite-second moment with respect to the Gaussian distribution. Recall that $L^{2}(\mathbb{R}, \gamma)$ defines a separable ${ }^{13}$ Hilbert space with innerproduct given by:
$$
\begin{equation*}
\langle f, g\rangle_{\gamma}=\mathbb{E}_{Z \sim \gamma}[f(Z) g(Z)]=\int_{\mathbb{R}} \gamma(\mathrm{d} z) f(z) g(z) \tag{A.3}
\end{equation*}
$$
As a separable Hilbert space, $L^{2}(\mathbb{R}, \gamma)$ admits a countable basis. There are many possible choices of bases, and the motivation behind the construction of Hermite polynomials is precisely to build a "convenient" basis for $L^{2}(\mathbb{R}, \gamma)$, given by polynomials which are orthogonal with respect to the inner-product $\langle\cdot, \cdot\rangle_{\gamma}$.

Definition 2 (Hermite polynomials). The Hermite polynomials $\operatorname{He}_{j}(z), j \geq 0$ are a real-valued family of polynomials defined by:
$$
\begin{equation*}
\operatorname{He}_{j}(z):=\frac{(-1)^{j}}{\gamma(z)} \frac{\mathrm{d}^{j}}{\mathrm{~d} z^{j}} \gamma(z) . \tag{A.4}
\end{equation*}
$$
Moreover, the family $\left(\mathrm{He}_{j}\right)_{j \geq 0}$ satisfy the following useful properties:
\begin{itemize}
\item[(a)] Degree: $\operatorname{He}_{j}(z)$ is a polynomial of degree $j$.
\item[(b)] Orthogonality: For any $j, k \geq 0$, we have:
$$
\begin{equation*}
\left\langle\mathrm{He}_{j}, \mathrm{He}_{k}\right\rangle_{\gamma}=\mathbb{E}_{Z \sim \gamma}\left[\mathrm{He}_{j}(Z) \mathrm{He}_{k}(Z)\right]=j!\delta_{j k} \tag{A.5}
\end{equation*}
$$
\item[(c)] Correlations: Let $Z, Z^{\prime} \sim \mathcal{N}(0,1)$ with $\mathbb{E}\left[Z Z^{\prime}\right]=\rho \in[-1,1]$. Then:
$$
\begin{equation*}
\mathbb{E}\left[\mathrm{He}_{j}(Z) \mathrm{He}_{k}\left(Z^{\prime}\right)\right]=j!\delta_{j k} \rho^{j} \tag{A.6}
\end{equation*}
$$
\item[(d)] Derivatives:
$$
\begin{equation*}
\frac{\mathrm{d}}{\mathrm{~d} z} \mathrm{He}_{j}(z)=j \mathrm{He}_{j-1}(z) \tag{A.7}
\end{equation*}
$$
\item[(e)] Completeness: Any $f \in L^{2}(\mathbb{R}, \gamma)$ can be decomposed as a sum of Hermite polynomials:
$$
\begin{equation*}
f(z)=\sum_{j \geq 0} \frac{\hat{f}_{j}}{j!} \operatorname{He}_{j}(z), \quad \hat{f}_{j}:=\left\langle f, \operatorname{He}_{j}\right\rangle_{\gamma} \tag{A.8}
\end{equation*}
$$
\end{itemize}

\footnotetext{
${ }^{13}$ A separable Hilbert space is a Hilbert space that has a countable basis.
}

The Hermite polynomials can be constructed explicitly from the monomials $\left(z^{j}\right)_{j \geq 0}$ by GramSchmidt orthogonalisation, see Section 11.2 of O'Donnell (2014) for a detailed discussion. 1 Different conventions for the Hermite polynomials co-exist in the literature. The one we adopt in Definition 2, which is the most commonly employed in the machine learning literature, is known as the probabilist's Hermite polynomial, in contrast to the physicist's Hermite polynomials commonly found in the Physics literature.

Note that $\left(\mathrm{He}_{j}\right)_{j \geq 0}$ are not normalised. Indeed, as a particular case of property (b) we have:
$$
\left\|\mathrm{He}_{j}\right\|_{\gamma}^{2}=\mathbb{E}_{Z \sim \gamma}\left[\left|\mathrm{He}_{j}(Z)\right|^{2}\right]=j!
$$
It is therefore convenient to define the normalised Hermite polynomials $\left(h_{j}\right)_{j \geq 0}$ :
$$
\begin{equation*}
h_{j}(z):=\frac{\operatorname{He}_{j}(z)}{\sqrt{j!}} \tag{A.9}
\end{equation*}
$$
such that $\left\langle h_{j}, h_{k}\right\rangle_{\gamma}=\delta_{j k}$.
Note that the decomposition of $f \in L^{2}(\mathbb{R}, \gamma)$ in the orthonormal basis $\left(h_{j}\right)_{j \geq 0}$ reads $f(z)=$ $\sum_{j \geq 0} \mu_{j} h_{j}(z)$. It is important to keep in mind that $\hat{f}_{j}=\left\langle f, \mathrm{He}_{j}\right\rangle_{\gamma}=\sqrt{j!}\left\langle f, h_{j}\right\rangle_{\gamma}$. This is often a source of confusion. From the completeness relation in eq. (A.8), it is easy to show that:
Lemma 2 (Plancharel Formula). Let $f, g \in L^{2}(\mathbb{R}, \gamma)$. Then:
$$
\begin{equation*}
\langle f, g\rangle_{\gamma}=\sum_{j=1}^{d} \hat{f}_{j} \hat{g}_{j} \tag{A.10}
\end{equation*}
$$

\section*{A. 2 Multi-variate Hermite polynomials}

The discussion above can be generalised to higher dimensions. Let $\gamma_{d}$ denote the multi-variate Gaussian pdf:
$$
\begin{equation*}
\gamma_{d}(\boldsymbol{z})=\frac{1}{(2 \pi)^{d / 2}} e^{-\frac{1}{2}\|\boldsymbol{z}\|_{2}^{2}} \tag{A.11}
\end{equation*}
$$
And as before define:
$$
\begin{equation*}
L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right):=\left\{f: \mathbb{R}^{d} \rightarrow \mathbb{R}: \mathbb{E}_{\boldsymbol{Z} \sim \gamma_{d}}\left[|f(\boldsymbol{Z})|^{2}\right]=\int_{\mathbb{R}^{d}} \gamma_{d}(\mathrm{~d} \boldsymbol{z})|f(\boldsymbol{z})|^{2}<\infty\right\} \tag{A.12}
\end{equation*}
$$
The straightforward construction of an orthonormal polynomial basis for $L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$ is given by taking products of (normalised) Hermite polynomials $h_{j}$. For instance, for any multi-index $\boldsymbol{\alpha} \in \mathbb{N}^{d}$, we can define:
$$
\begin{equation*}
h_{\boldsymbol{\alpha}}(\boldsymbol{z})=\prod_{i=1}^{d} h_{\alpha_{i}}\left(z_{i}\right) \tag{A.13}
\end{equation*}
$$
It is easy to see that $\left(h_{\boldsymbol{\alpha}}(\boldsymbol{z})\right)_{\boldsymbol{\alpha} \in \mathbb{N}^{d}}$ is an orthonormal family, i.e. for any $\boldsymbol{\alpha}, \boldsymbol{\beta} \in \mathbb{N}^{d}$ :
$$
\begin{equation*}
\left\langle h_{\boldsymbol{\alpha}}, h_{\boldsymbol{\beta}}\right\rangle_{\gamma_{d}}=\mathbb{E}_{\boldsymbol{Z} \sim \gamma_{d}}\left[h_{\boldsymbol{\alpha}}(\boldsymbol{Z}) h_{\boldsymbol{\beta}}(\boldsymbol{Z})\right] \stackrel{(a)}{=} \prod_{j=1}^{d} \mathbb{E}_{Z_{j} \sim \gamma}\left[h_{\alpha_{j}}\left(Z_{j}\right) h_{\beta_{j}}\left(Z_{j}\right)\right]=\prod_{j=1}^{d} \delta_{\alpha_{j} \beta_{j}} \tag{A.14}
\end{equation*}
$$
where in (a) we used the fact that $Z_{j} \sim \gamma$ are i.i.d. to bring the product outside the expectation. Therefore, the family $\left(h_{\boldsymbol{\alpha}}(\boldsymbol{z})\right)_{\boldsymbol{\alpha} \in \mathbb{N}^{d}}$ form an orthonormal basis of $L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$, i.e. any $f \in L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$ can be written as:
$$
\begin{equation*}
f(\boldsymbol{z})=\sum_{\boldsymbol{\alpha} \in \mathbb{N}^{d}} \hat{f}_{\boldsymbol{\alpha}} h_{\boldsymbol{\alpha}}(\boldsymbol{z}), \quad \hat{f}_{\boldsymbol{\alpha}}:=\left\langle f, h_{\boldsymbol{\alpha}}\right\rangle_{\gamma_{d}} \tag{A.15}
\end{equation*}
$$

Example 4. As a concrete illustration, let's look at $d=2$. Letting $\boldsymbol{\alpha}=\left(\alpha_{1}, \alpha_{2}\right) \in \mathbb{N}^{2}$, we have the expansion of $f \in L^{2}\left(\mathbb{R}^{2}, \gamma_{2}\right)$ :
$$
\begin{aligned}
f\left(z_{1}, z_{2}\right) & =\sum_{\left(\alpha_{1}, \alpha_{2}\right) \in \mathbb{N}^{2}} \hat{f}_{\alpha_{1}, \alpha_{2}} h_{\alpha_{1}, \alpha_{2}}\left(z_{1}, z_{2}\right)=\sum_{\alpha_{1} \geq 0} \sum_{\alpha_{2} \geq 0} \hat{f}_{\alpha_{1} \alpha_{2}} h_{\alpha_{1}}\left(z_{1}\right) h_{\alpha_{2}}\left(z_{2}\right) \\
& =\hat{f}_{00}+\sum_{\alpha_{1} \geq 1} \hat{f}_{\alpha_{1} 0} h_{\alpha_{1}}\left(z_{1}\right)+\sum_{\alpha_{2} \geq 1} \hat{f}_{0 \alpha_{2}} h_{\alpha_{2}}\left(z_{2}\right)+\sum_{\alpha_{1} \geq 1} \sum_{\alpha_{2} \geq 1} \hat{f}_{\alpha_{1} \alpha_{2}} h_{\alpha_{1}}\left(z_{1}\right) h_{\alpha_{2}} h_{\alpha_{2}}\left(z_{2}\right) \\
& =\hat{f}_{00}+\hat{f}_{01} z_{1}+\hat{f}_{10} z_{2}+\hat{f}_{11} z_{1} z_{2}+\hat{f}_{20} \frac{z_{1}^{2}-1}{\sqrt{2}}+\hat{f}_{02} \frac{z_{2}^{2}-1}{\sqrt{2}}+\cdots
\end{aligned}
$$

The definition in eq. (A.13) is not the unique way to lift $h_{j}$ into an orthonormal basis of $L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$. Indeed, there are as many ways of constructing this extension as there are bases of $\mathbb{R}^{d}$. To see this, let $\left(\boldsymbol{u}_{i}\right)_{i \in[d]}$ denote an orthonormal basis of $\mathbb{R}^{d}$. By construction, the matrix $\boldsymbol{U} \in \mathbb{R}^{d \times d}$ obtained by concatenating $\left(\boldsymbol{u}_{j}\right)_{i \in[d]}$ row-wise defines an orthogonal matrix $\boldsymbol{U}^{\top} \boldsymbol{U}=\boldsymbol{I}_{d}$, and for any $\boldsymbol{z} \in \mathbb{R}^{d}$ we can write:
$$
\begin{equation*}
\boldsymbol{z}=\sum_{i=1}^{d}\left\langle\boldsymbol{u}_{i}, \boldsymbol{z}\right\rangle \boldsymbol{u}_{i} . \tag{A.16}
\end{equation*}
$$
With this in mind, we can define a general lifting of $\left(h_{j}\right)_{j \geq 0}$ :
Definition 3 (Multi-variate Hermite polynomials). Let $\boldsymbol{U} \in \mathcal{O}(d)$ denote an orthogonal matrix. For a multi-index $\boldsymbol{\alpha} \in \mathbb{N}^{d}$, we define the (normalised) multi-variate Hermite polynomial $h_{\boldsymbol{\alpha}}(U) \in L^{2}\left(\mathbb{R}^{d}, \gamma_{d}\right)$ with respect to $\boldsymbol{U}$ as:
$$
\begin{equation*}
h_{\boldsymbol{\alpha}}(\boldsymbol{U})(\boldsymbol{z})=\prod_{i=1}^{d} h_{\alpha_{i}}\left(\left\langle\boldsymbol{u}_{i}, \boldsymbol{z}\right\rangle\right) \tag{A.17}
\end{equation*}
$$
It satisfies the following useful properties:
\begin{itemize}
\item[(a)] Degree: $h_{\boldsymbol{\alpha}}(\boldsymbol{U})(\boldsymbol{z})$ is a polynomial of degree $|\boldsymbol{\alpha}|=\sum_{i=1}^{d} \alpha_{i}$.
\item[(b)] Orthogonality: For any $\boldsymbol{\alpha}, \boldsymbol{\beta} \in \mathbb{N}^{d}$, we have:
$$
\begin{equation*}
\left\langle h_{\boldsymbol{\alpha}}(\boldsymbol{U}), h_{\boldsymbol{\beta}}(\boldsymbol{U})\right\rangle_{\gamma_{d}}=\delta_{\boldsymbol{\alpha} \boldsymbol{\beta}}:=\prod_{i=1}^{d} \delta_{\alpha_{i} \beta_{j}} \tag{A.18}
\end{equation*}
$$
\item[(c)] Completness: Any $f \in L^{2}\left(\mathbb{R}^{d}, \gamma\right)$ can be decomposed :
$$
\begin{equation*}
f(\boldsymbol{z})=\sum_{\boldsymbol{\alpha} \in \mathbb{N}^{d}} \hat{f}_{j} h_{\boldsymbol{\alpha}}(\boldsymbol{U})(\boldsymbol{z}), \quad \hat{f}_{\boldsymbol{\alpha}}:=\left\langle f, h_{\boldsymbol{\alpha}}(\boldsymbol{U})\right\rangle_{\gamma_{d}} \tag{A.19}
\end{equation*}
$$
\end{itemize}

It is easy to see that when $\boldsymbol{U}=\boldsymbol{I}_{d}$, i.e. $\boldsymbol{u}_{i}=\boldsymbol{e}_{i}$ is the canonical basis, this definition reduces to eq. (A.13).

\section*{B Useful Matrix identities}

Let $\boldsymbol{U} \in \mathbb{R}^{n \times d}$ and $\boldsymbol{V} \in \mathbb{R}^{d \times n}$ be two retangular matrices. We have the following useful identities:
\begin{itemize}
\item[-] The traces of the resolvent and co-resolvent are related as:
$$
\begin{equation*}
\operatorname{Tr}\left(\boldsymbol{U} \boldsymbol{V}-z \boldsymbol{I}_{n}\right)^{-1}=\operatorname{Tr}\left(\boldsymbol{V} \boldsymbol{U}-z \boldsymbol{I}_{d}\right)^{-1}-\frac{n-d}{z} \tag{B.1}
\end{equation*}
$$
Taking the derivative with respect to $z$ on both sides, this also implies:
$$
\begin{equation*}
\operatorname{Tr}\left(\boldsymbol{U} \boldsymbol{V}-z \boldsymbol{I}_{n}\right)^{-2}=\operatorname{Tr}\left(\boldsymbol{V} \boldsymbol{U}-z \boldsymbol{I}_{d}\right)^{-2}-\frac{n-d}{z^{2}} \tag{B.2}
\end{equation*}
$$
\item[-] Push-through identity:
$$
\begin{equation*}
\left(\boldsymbol{U} \boldsymbol{V}-z \boldsymbol{I}_{n}\right)^{-1} \boldsymbol{U}=\boldsymbol{U}\left(\boldsymbol{V} \boldsymbol{U}-z \boldsymbol{I}_{d}\right)^{-1} \tag{B.3}
\end{equation*}
$$
\item[-] Block inversion formula:
$$
\begin{equation*}
\left[\begin{array}{ll}
\boldsymbol{A} & \boldsymbol{B} \\
\boldsymbol{C} & \boldsymbol{D}
\end{array}\right]^{-1}=\left[\begin{array}{cc}
\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)^{-1} & -\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)^{-1} \boldsymbol{B} \boldsymbol{D}^{-1} \\
-\boldsymbol{D}^{-1} \boldsymbol{C}\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)^{-1} & \boldsymbol{D}^{-1}+\boldsymbol{D}^{-1} \boldsymbol{C}\left(\boldsymbol{A}-\boldsymbol{B} \boldsymbol{D}^{-1} \boldsymbol{C}\right)^{-1} \boldsymbol{B} \boldsymbol{D}^{-1}
\end{array}\right] \tag{B.4}
\end{equation*}
$$
where $\boldsymbol{A}^{n \times n}, \boldsymbol{B} \in \mathbb{R}^{n \times m}, \boldsymbol{C} \in \mathbb{R}^{m \times n}$ and $\boldsymbol{D} \in \mathbb{R}^{m \times m}$.
\end{itemize}

\section*{C Random Matrix Theory}

In this Appendix, we recall some useful notions and results from random matrix theory. We start by defining the following useful notions:

Definition 4 (Resolvent). Let $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ denote a symmetric matrix with eigenvalues $\operatorname{spec}(\boldsymbol{A})=$ $\left\{\lambda_{1}, \ldots, \lambda_{n}\right\}$. The resolvent of $\boldsymbol{A}$ is defined as:
$$
\begin{equation*}
\boldsymbol{R}(z ; \boldsymbol{A})=\left(\boldsymbol{A}-z \boldsymbol{I}_{n}\right)^{-1} \in \mathbb{R}^{n \times n}, \quad z \in \mathbb{C}-\operatorname{spec}(\boldsymbol{A}) . \tag{C.1}
\end{equation*}
$$

Definition 5 (Empirical spectral measure). Let $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ denote a symmetric matrix with eigenvalues $\operatorname{spec}(\boldsymbol{A})=\left\{\lambda_{1}, \ldots, \lambda_{n}\right\}$. We define its empirical measure:
$$
\begin{equation*}
\hat{\mu}_{n}(\lambda ; \boldsymbol{A})=\frac{1}{n} \sum_{i=1}^{n} \delta\left(\lambda-\lambda_{i}\right) \tag{C.2}
\end{equation*}
$$
Note this is the normalised counting measure of $\operatorname{spec}(\boldsymbol{A})$. Moreover, note that by construction it is normalised $\int_{\mathbb{R}} \hat{\mu}_{n}(\mathrm{~d} \lambda)=1$, hence it is a probability measure.

Definition 6 (Stieltjes transform). Let $\mu$ denote a finite real measure with support $\operatorname{supp}(\mu) \subset \mathbb{R}$. We define its Stieltjes transform:
$$
\begin{equation*}
s(z ; \mu)=\int_{\mathbb{R}} \frac{\mu(\mathrm{d} t)}{t-z}, \quad z \in \mathbb{C}-\operatorname{supp}(\mu) . \tag{C.3}
\end{equation*}
$$
Note that if $\mu=\hat{\mu}_{n}(\cdot ; \boldsymbol{A})$ is the empirical spectral measure associated to a real symmetric matrix $\boldsymbol{A} \in \mathbb{R}^{n \times n}$, we will some times denote $s\left(z ; \hat{\mu}_{n}\right)=s_{n}(z ; \boldsymbol{A})$ and refer to $\hat{s}_{n}$ as the "Stieltjes transform of the matrix $\boldsymbol{A}^{\prime \prime}$, which can also be written as:
$$
\begin{equation*}
s_{n}(z ; \boldsymbol{A})=\frac{1}{n} \operatorname{Tr} \boldsymbol{R}(z ; \boldsymbol{A})=\frac{1}{n} \operatorname{Tr}\left(\boldsymbol{A}-z \boldsymbol{I}_{n}\right)^{-1}, \quad z \in \mathbb{C}-\operatorname{spec}(\boldsymbol{A}), \tag{C.4}
\end{equation*}
$$
where $\boldsymbol{R}(z ; \boldsymbol{A})$ is the resolvent of $\boldsymbol{A}$. The Stieltjes transform satisfy the following useful properties:
\begin{itemize}
\item[•]
$$
\begin{equation*}
|s(z ; \mu)| \leq \frac{1}{\operatorname{dist}(z, \operatorname{supp}(\mu))} \tag{C.5}
\end{equation*}
$$
In particular, if $\operatorname{supp}(\mu)$ is bounded, then:
$$
\begin{equation*}
\lim _{x \rightarrow \pm \infty} s(x ; \mu)=0 \tag{C.6}
\end{equation*}
$$
\item[•]
$$
\begin{equation*}
\operatorname{Im}(z) \operatorname{Im}(s(z ; \mu)) \geq 0 \tag{C.7}
\end{equation*}
$$
\item[-] The restriction of $s(z ; \mu)$ to the real axis $\mathbb{R}-\operatorname{supp}(\mu)$ is an increasing function in all the connected components of $\operatorname{supp}(\mu)$.
\item[-] If $\mu$ admits a density $f$ at $x$ :
$$
\begin{equation*}
f(x)=\frac{1}{\pi} \lim _{\varepsilon \rightarrow 0^{+}} \operatorname{Im}[s(x+i \varepsilon ; \mu)] \tag{C.8}
\end{equation*}
$$
\end{itemize}

Definition 7 (Degrees-of-freedom). Let $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ denote a real symmetric matrix with $\operatorname{spec}(\boldsymbol{A})=$ $\left\{\lambda_{1}, \ldots, \lambda_{n}\right\}$. We define the degrees-of-freedom:
$$
\begin{equation*}
\mathrm{df}_{\alpha}(\lambda ; \boldsymbol{A})=\operatorname{Tr}\left\{\boldsymbol{A}^{\alpha}\left(\boldsymbol{A}+\lambda \boldsymbol{I}_{n}\right)^{-\alpha}\right\}=\sum_{i=1}^{n}\left(\frac{\lambda_{i}}{\lambda_{i}+\lambda}\right)^{\alpha}, \quad \alpha \in\{1,2\} \tag{C.9}
\end{equation*}
$$
The degrees-of-freedom $\operatorname{df}_{\alpha}(\lambda ; \boldsymbol{A})$ provide a notion of an effective dimension for the matrix $\boldsymbol{A}$, as justified by the following properties:
\begin{itemize}
\item[-] $\mathrm{df}_{\alpha}(\lambda ; \boldsymbol{A})$ are strictly decreasing functions of $\lambda$ with $\mathrm{df}_{\alpha}(0 ; \boldsymbol{A})=n$.
\item[-] The following bound hold:
$$
\begin{equation*}
0 \leq \mathrm{df}_{2}(\lambda ; \boldsymbol{A}) \leq \mathrm{df}_{1}(\lambda ; \boldsymbol{A}) \leq n \tag{C.10}
\end{equation*}
$$
\item[-] $\mathrm{df}_{\alpha}$ can be related to the restriction of the Stieltjes transform $s_{n}(z ; \boldsymbol{A})=1 / n \operatorname{Tr}\left(\boldsymbol{A}-z I_{n}\right)^{-1}$ on the negative real axis $z=-\lambda \in \mathbb{R}_{+}-\operatorname{spec}(\boldsymbol{A})$ as follows:
$$
\frac{1}{p} \mathrm{df}_{1}(\lambda ; \boldsymbol{A})=1-\lambda s_{n}(-\lambda)
$$

(C.11)

(C.12)
\end{itemize}

Definition 8 (Deterministic equivalent). Let $\boldsymbol{M} \in \mathbb{R}^{n \times n}$ denote a symmetric random matrix. We say $\bar{M} \in \mathbb{R}^{n \times n}$ is a deterministic equivalent for $\boldsymbol{M}$ if for sequences of deterministic matrices $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ with $\|\boldsymbol{A}\|_{o p}=1$ and unit vectors $\boldsymbol{u}, \boldsymbol{v} \in \mathbb{S}^{n-1}$ we have:
$$
\begin{equation*}
\frac{1}{n} \operatorname{Tr} \boldsymbol{A}(\boldsymbol{M}-\overline{\boldsymbol{M}}) \rightarrow 0, \quad \boldsymbol{u}^{\top}(\boldsymbol{M}-\overline{\boldsymbol{M}}) \boldsymbol{v} \rightarrow 0, \tag{C.13}
\end{equation*}
$$
as $n \rightarrow \infty$, where convergence can be almost surely or in probability. Often, we will denote $\boldsymbol{M} \sim \overline{\boldsymbol{M}}$ to say that $\overline{\boldsymbol{M}}$ is a deterministic equivalent for the random matrix $\boldsymbol{M}$.

\section*{C. 1 Wishart matrices}

We now review some classical RMT results for Wishart matrices.
Theorem 2 (Silverstein and Bai (1995)). Let $\boldsymbol{\Sigma}$ denote a symmetric positive semi-definite matrix with bounded operator norm, and define $\boldsymbol{X}=\boldsymbol{Z} \boldsymbol{\Sigma}^{1 / 2} \in \mathbb{R}^{n \times d}$ with $\boldsymbol{Z} \in \mathbb{R}^{n \times d}$ a matrix with i.i.d. sub-Gaussian entries with zero mean and unit variance. In the proportional asymptotic limit where $n, d \rightarrow \infty$ at fixed ratio $c=d / n$, the following deterministic equivalents hold:
$$
\begin{align*}
& \left(1 / n \boldsymbol{X}^{\top} \boldsymbol{X}-z \boldsymbol{I}_{d}\right)^{-1} \sim-\frac{1}{z}\left(\boldsymbol{I}_{d}+\tilde{s}_{d}(z) \boldsymbol{\Sigma}\right)^{-1}  \tag{C.14}\\
& \left(1 / n \boldsymbol{X} \boldsymbol{X}^{\top}-z \boldsymbol{I}_{n}\right)^{-1} \sim \tilde{s}_{d}(z) \boldsymbol{I}_{n} \tag{C.15}
\end{align*}
$$
where $\left(z, \tilde{s}_{d}(z)\right)$ are the unique solution of the following self-consistent equation:
$$
\begin{equation*}
\frac{1}{\tilde{s}_{d}}+z=\frac{1}{n} \operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{I}_{d}+\tilde{s}_{d} \boldsymbol{\Sigma}\right)^{-1} \tag{C.16}
\end{equation*}
$$
In particular, if $\boldsymbol{\Sigma}$ admits an asymptotic spectral measure $\nu$ as $d \rightarrow \infty$, then:
$$
\begin{equation*}
\hat{\mu}_{d}\left(\cdot ; 1 / n \boldsymbol{X}^{\top} \boldsymbol{X}\right) \rightarrow \mu, \quad \hat{\mu}_{n}\left(\cdot ; 1 / n \boldsymbol{X} \boldsymbol{X}^{\top}\right) \rightarrow \tilde{\mu} \tag{C.17}
\end{equation*}
$$
with associated Stieltjes transform $s(z)=s(z ; \mu)$ and $\tilde{s}=s(z ; \tilde{s})$ satisfying:
$$
\begin{equation*}
s(z)=\frac{1}{c} \tilde{s}(z)+\frac{1-c}{c z}, \quad \frac{1}{\tilde{s}(z)}+z=c \int \nu(\mathrm{~d} t) \frac{t}{1+t \tilde{s}(z)} \tag{C.18}
\end{equation*}
$$
Remark 10. In machine learning, we will often be interested in the asymptotic equivalent of quantities of the type $\operatorname{Tr}\left(\hat{\boldsymbol{\Sigma}}_{n}+\lambda \boldsymbol{I}_{d}\right)^{-1}$ and $\operatorname{Tr} \hat{\boldsymbol{\Sigma}}_{n}\left(\hat{\boldsymbol{\Sigma}}_{n}+\lambda \boldsymbol{I}_{d}\right)^{-1}$, where $\lambda \geq 0$ and $\hat{\boldsymbol{\Sigma}}_{n}:=1 / n \boldsymbol{X}^{\top} \boldsymbol{X}$ is the empirical covariance matrix. We can translate the result from Equation (C.16) to this case:
$$
\begin{equation*}
\operatorname{Tr} \hat{\boldsymbol{\Sigma}}_{n}\left(\hat{\boldsymbol{\Sigma}}_{n}+\lambda \boldsymbol{I}_{d}\right)^{-1} \sim \operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{\Sigma}+\kappa(\lambda) \boldsymbol{I}_{d}\right)^{-1} \tag{C.19}
\end{equation*}
$$
where we have evaluated eq. (C.16) at $z=-\lambda$ and defined:
$$
\begin{equation*}
\kappa(\lambda)=\frac{1}{\tilde{s}(-\lambda)} . \tag{C.20}
\end{equation*}
$$
Therefore, $\kappa: \mathbb{R}_{+} \rightarrow \mathbb{R}_{+}$is an increasing function satisfying the following self-consistent equation:
$$
\begin{equation*}
1-\frac{\lambda}{\kappa}=\frac{1}{n} \operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{\Sigma}+\kappa \boldsymbol{I}_{d}\right)^{-1}=\frac{1}{n} \operatorname{df}_{1}(\kappa ; \boldsymbol{\Sigma}) \tag{C.21}
\end{equation*}
$$

Corollary 1 (Other equivalents). Other useful deterministic equivalents can be obtained from Theorem 2 by differentiation, see Bach (2024) for a derivation. Here, we list two that will be used later.
\begin{itemize}
\item[-]
$$
\begin{equation*}
\operatorname{Tr} \hat{\boldsymbol{\Sigma}}_{n}\left(\hat{\boldsymbol{\Sigma}}_{n}-z \boldsymbol{I}_{d}\right)^{-2} \sim \frac{n \operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}}{n-\operatorname{Tr} \boldsymbol{\Sigma}^{2}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}} \tag{C.22}
\end{equation*}
$$
\item[•]
$$
\begin{gather*}
\operatorname{Tr} \hat{\boldsymbol{\Sigma}}_{n}^{2}\left(\hat{\boldsymbol{\Sigma}}_{n}-z \boldsymbol{I}_{d}\right)^{-2} \sim \operatorname{Tr} \boldsymbol{\Sigma}^{2}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}+\frac{1}{\tilde{s}_{d}(z)^{2}} \frac{\left(\operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}\right)^{2}}{n-\operatorname{Tr} \boldsymbol{\Sigma}^{2}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}}  \tag{C.23}\\
\quad \operatorname{Tr}\left(\hat{\boldsymbol{\Sigma}}_{n}-z \boldsymbol{I}_{d}\right)^{-2} \sim \frac{1}{z} \frac{n \operatorname{Tr} \boldsymbol{\Sigma}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}}{n-\operatorname{Tr} \boldsymbol{\Sigma}^{2}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}_{d}(z)} \boldsymbol{I}_{d}\right)^{-2}}+\frac{1}{z^{2} \tilde{s}_{d}(z)} \operatorname{Tr}\left(\boldsymbol{\Sigma}+\frac{1}{\tilde{s}(z)} \boldsymbol{I}_{d}\right)^{-1} \tag{C.24}
\end{gather*}
$$
\end{itemize}

Corollary 2 (Isotropic Wishart). In the isotropic case $\boldsymbol{\Sigma}=\boldsymbol{I}_{d}$, we have $\nu=\delta_{1}$ and eq. (C.18) simplifies to:
$$
\begin{equation*}
\frac{1}{\tilde{s}}+z=\frac{c}{1+\tilde{s}} \tag{C.25}
\end{equation*}
$$
which admits two explicit solutions, depending on the branch of the complex square-root function:
$$
\begin{equation*}
\tilde{s}_{ \pm}(z)=\frac{c-1-z \pm \sqrt{(1-c+z)^{2}-4 z}}{2 z} \tag{C.26}
\end{equation*}
$$
However, only $\tilde{s}_{+}$satisfies the property $\operatorname{Im}(z) \operatorname{Im}(\tilde{s}) \geq 0$ in eq. (C.7). Thefore, we have the following asymptotic Stieltjes transforms for the isotropic Wishart matrices:
$$
\begin{align*}
s\left(z ; 1 / n \boldsymbol{X}^{\top} \boldsymbol{X}\right) & =\frac{1-c-z+\sqrt{(1-c+z)^{2}-4 z}}{2 c z}  \tag{C.27}\\
\tilde{s}\left(z ; 1 / n \boldsymbol{X} \boldsymbol{X}^{\top}\right) & =\frac{c-1-z+\sqrt{(1-c+z)^{2}-4 z}}{2 z} \tag{C.28}
\end{align*}
$$
Using the Stieltjes inversion formula in eq. (C.8), we can also obtain explicit expressions for the asymptotic spectral distribution:
$$
\mu(x)=\left(1-\frac{1}{c}\right)_{+} \delta(0)+\frac{\sqrt{\left(c_{+}-x\right)\left(x-c_{-}\right)}}{2 \pi c x} \mathbb{I}_{\left[c_{-}, c_{+}\right]}(x)
$$

(C.29)

(C.30)
where $c_{ \pm}=(1 \pm \sqrt{c})^{2}$. Note that since $\boldsymbol{X}^{\top} \boldsymbol{X}$ has the same non-zero eigenvalues as $\boldsymbol{X} \boldsymbol{X}^{\top}$, the only difference between $\mu$ and $\tilde{\mu}$ is on the number of zero eigenvalues:
$$
\begin{equation*}
\mu\left(x ; 1 / n \boldsymbol{X} \boldsymbol{X}^{\top}\right)=\mu\left(x ; 1 / n \boldsymbol{X}^{\top} \boldsymbol{X}\right)+(1-c) \delta(x) . \tag{C.31}
\end{equation*}
$$
Finally, note that in the isotropic case we have:
$$
\begin{equation*}
\mathrm{df}_{1}\left(\lambda ; \boldsymbol{I}_{d}\right)=\frac{d}{1+\lambda} \tag{C.32}
\end{equation*}
$$
and therefore:
$$
\begin{equation*}
\kappa(\lambda)=\frac{1}{\tilde{s}(-\lambda)}=\frac{1}{2}\left(\lambda+c-1+\sqrt{(1-c-\lambda)^{2}+4 \lambda}\right) \tag{C.33}
\end{equation*}
$$
In particular, we also have:
$$
\begin{equation*}
\mathrm{df}_{1}(\lambda ; \hat{\boldsymbol{\Sigma}}) \sim \mathrm{df}_{1}\left(\kappa(\lambda) ; \boldsymbol{I}_{d}\right)=\frac{2}{1+c+\lambda+\sqrt{(1-c-\lambda)^{2}+4 \lambda}} \tag{C.34}
\end{equation*}
$$
Finally, note we can use eq. (C.23) to get:
$$
\begin{align*}
\operatorname{df}_{2}(\lambda ; \hat{\boldsymbol{\Sigma}}) & \sim \operatorname{df}_{2}\left(\kappa(\lambda) ; \boldsymbol{I}_{d}\right)+\frac{d^{2}}{(1+\kappa(\lambda))^{4}} \frac{\kappa(\lambda)^{2}}{n-\operatorname{df}_{2}\left(\kappa(\lambda) ; \boldsymbol{I}_{d}\right)}  \tag{C.35}\\
& =\frac{d}{(1+\kappa)^{2}}\left(1+\frac{c \kappa(\lambda)^{2}}{(1+\kappa(\lambda))^{2}-c}\right) \tag{C.36}
\end{align*}
$$

\section*{D Generalised approximate message passing}

\section*{D. 1 Derivation from Belief Propagation}

In this appendix we discuss the derivation of the Generalised Approximate Message Passing (GAMP) algorithm from belief propagation. Our derivation closely follow the ones appearing in (Zdeborová and Krzakala, 2016). To simplify the exposition, we restrict the derivation to the following particular case of the model discussed in Section 3:
\begin{itemize}
\item[-] Separable prior distribution:
$$
\begin{equation*}
\varphi(\boldsymbol{\theta})=\prod_{k=1}^{p} \varphi\left(\theta_{k}\right) . \tag{D.1}
\end{equation*}
$$
For a discussion of the non-separable case, we refer the reader to Berthier et al. (2020); Gerbelot and Berthier (2023).
\item[-] Isotropic covariates:
$$
\begin{equation*}
\boldsymbol{v}_{i} \rightarrow \boldsymbol{x}_{i} \sim \mathcal{N}\left(\mathbf{0}_{p}, 1 / p \boldsymbol{I}_{p}\right), \quad \text { i.i.d. } \tag{D.2}
\end{equation*}
$$
For notational convenience, we switch from $\boldsymbol{v}_{i} \rightarrow \boldsymbol{x}_{i}$. This is to avoid confusion with the letter $V$ which is commonly used for the pre-activation variance in AMP. The non-isotropic case follows from the isotropic one by adapting the prior denoising function, see Clarté et al. (2023) for a discussion.
\end{itemize}
Under these simplifications, the posterior measure for generalised linear estimation reads:
$$
\begin{equation*}
P(\boldsymbol{\theta} \mid \boldsymbol{X}, \boldsymbol{y})=\frac{1}{Z_{d}(\boldsymbol{X}, \boldsymbol{y})} \prod_{i=1}^{n} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}, \boldsymbol{x}_{i}\right\rangle\right) \prod_{k=1}^{p} \varphi\left(\theta_{k}\right) \tag{D.3}
\end{equation*}
$$
where $\boldsymbol{X} \in \mathbb{R}^{n \times p}$ is the matrix with rows $\boldsymbol{x}_{i} \in \mathbb{R}^{p}$ and $\boldsymbol{y} \in \mathbb{R}^{n}$ the vector with entries $y_{i}$.
Recall that $\varphi$ and $\psi$ are not required to be probability densities, just positive functions.
Factor graph - For the derivation, it will be convenient to represent the posterior distribution eq. (D.3) in a factor graph. This is a bi-partite graph with two types of nodes: variable nodes (◯) and factor (■) nodes. Every variable node represent a random variable in the problem. For the posterior distribution eq. (D.3), the variable nodes are $\theta_{k}$, which we will always index with indices $k, l, m \in[k]$. Factor nodes represent non-negative functions of these random variables, and for the posterior distribution we have the prior $\varphi\left(\theta_{k}\right)$ and the likelihood $\psi\left(y_{i} \mid\left\langle v_{i}, \boldsymbol{\theta}\right\rangle\right)$. We will always denote factor nodes with indices $i, j \in[n]$. Edges are placed between variables and factors whenever they are functionally dependent. Edges can only connect variables to factors, never factors to factors or variables to variables. We adopt the notation from graph theory, and the set of edges by $E$, and $\partial i=\{k \in[p]:(i k) \in E\}, \partial k=\{i \in[n]:(i k) \in E\}$.

The factor graph for the posterior eq. (D.3) is shown in fig. 11. Note that every prior factor connect to a single variable, while likelihood factors connect to all variables - in physics jargon, we say the model is fully-connected.

\section*{D.1.1 Belief Propagation}

Belief propagation, also known as the sum-product message passing algorithm is an algorithm introduced by Pearl (1982) for performing Bayesian inference in graphical models. Its goal is to estimate the

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/7c4130a6-a4d2-4bec-860d-1747488b6cfa-54.jpg?height=513&width=567&top_left_y=188&top_left_x=748}
\captionsetup{labelformat=empty}
\caption{Figure 11: Factor graph for generalised linear estimation}
\end{figure}
marginals of probability distributions defined on graphs through an iterative message passing scheme. For the generalised linear estimation posterior eq. (D.3), the marginals are given by:
$$
\begin{equation*}
P\left(\theta_{k} \mid \boldsymbol{X}, \boldsymbol{y}\right) \propto \int \prod_{l \neq k} \mathrm{~d} \boldsymbol{\theta} P(\boldsymbol{\theta} \mid \boldsymbol{X}, \boldsymbol{y})=\varphi\left(\theta_{k}\right) \int\left(\prod_{l \neq k} \mathrm{~d} \theta_{l} \varphi\left(\theta_{l}\right)\right) \prod_{i \in[n]} \psi\left(y_{i} \mid\left\langle\boldsymbol{\theta}, \boldsymbol{x}_{i}\right\rangle\right) \tag{D.4}
\end{equation*}
$$
And BP seeks to estimate it by the procedure given in Algorithm 2.
Remark 11. A few remarks are in order.
\begin{itemize}
\item[-] BP is composed of two types of messages: the variable-to-factor $m_{k \rightarrow i}$ and factor-to-variable $\hat{m}_{i \rightarrow k}$ beliefs. Factor-to-variable messages $m_{i \rightarrow k}\left(\theta_{k}\right)$ express the current belief of the factor $i$ over variable $k$ state. It aggregates all the variable-to-factor messages $m_{l \rightarrow i}\left(\theta_{l}\right)$ from the neighbouring variables excluding $k(l \in \partial i \backslash k=[p] \backslash k)$ and marginalise over them. Variable-to-factor messages $m_{i \rightarrow k}$ the beliefs of all factors in the neighbourhood of $k$ except $i$ - and therefore express the belief about variable $k$ state when factor $i$ is excluded.
\item[-] At every step, the algorithm requires going through all the factors and nodes of the factor graph. This requires TODO: number of operations per step. Different scheduling methods on what order to update the messages are possible.
\item[-] Note that an implicit assumption in BP is that the beliefs $m_{k \rightarrow i}$ are statistically independent. This is true for instance when the factor graph is a tree. Indeed, on tree-like ${ }^{14}$ factor graphs, BP provably converges to the true marginals eq. (D.4) in a single forward-backward pass with an optimal scheduling. Although the factor graph of fully-connected models such as the GLM fig. 11 are not trees, as we will see later BP can still be exact. Indeed, this will be the case for mean-field models where the interaction between variables are $O(1 / d)$, and therefore although present loops are subleading at large $d$.
\end{itemize}

Under the BP assumptions, $\theta_{k} \sim m_{k \rightarrow i}$ and $\theta_{l} \sim m_{l \rightarrow i}$ are independent random variables for $l \neq k$. This should not be confused with the components $\theta_{k}$ of posterior samples $\boldsymbol{\theta} \sim P(\boldsymbol{\theta} \mid \mathcal{D})$, which are not independent.

\footnotetext{
${ }^{14}$ Tree-like graphs are graphs for which the smallest loops are of size $O(\log d)$, and therefore they locally look like trees.
}
\begin{lstlisting}[mathescape=true]
Algorithm 2: BP
    Input: Data $\boldsymbol{V} \in \mathbb{R}^{n \times p}, \boldsymbol{y} \in \mathbb{R}^{n}$, likelihood $\psi$, prior $\varphi$.
    for $t \leq T$ do
        For every node $k \in[d]$ and factor $i \in[n]$ :
        $m_{k \rightarrow i}^{t+1}\left(\theta_{k}\right)=\frac{\varphi\left(\theta_{k}\right) \prod_{j \neq i} \hat{m}_{j \rightarrow k}^{t}\left(\theta_{k}\right)}{\int_{\mathbb{R}} \mathrm{d} \theta \varphi(\theta) \prod_{j \neq i} \hat{m}_{j \rightarrow k}^{t}(\theta)} ; \quad / *$ Update variable-to-factor belief $* /$
        $\hat{m}_{i \rightarrow k}^{t}\left(\theta_{k}\right)=\frac{\int_{\mathbb{R}}\left(\prod_{l \neq k} \mathrm{~d} \theta_{l} m_{l \rightarrow i}^{t}\left(\theta_{l}\right)\right) \psi\left(y_{i} \mid\left\langle\boldsymbol{x}_{i}, \boldsymbol{\theta}\right\rangle\right)}{\int \mathrm{d} \boldsymbol{\theta} \prod_{l \neq k} m_{l \rightarrow i}^{t}\left(\theta_{l}\right) \psi\left(y_{i} \mid\left\langle\boldsymbol{x}_{i}, \boldsymbol{\theta}\right\rangle\right)} ; \quad / *$ Update factor-to-variable belief ${ }^{*} /$
    end for
    Return: Marginals $m_{k}\left(\theta_{k}\right)=\frac{\prod_{i \in[n]} \hat{m}_{i \rightarrow k}^{T}\left(\theta_{k}\right)}{\int \mathrm{d} \theta \prod_{i \in[n]} \hat{m}_{i \rightarrow k}^{T}(\theta)}$
\end{lstlisting}


\section*{D.1.2 Reduced Belief Propagation}

When the posterior is a discrete probability distribution over a vocabulary $V$, the BP messages $\left(m_{i \rightarrow k}, \hat{m}_{k \rightarrow i}\right)$ will be vectors of dimension $|V|$. However, when the posterior is a continuous probability density, as in the GLM case eq. (D.3), the messages are themselves probability densities. Therefore, running BP in practice for continuous probability densities requires binning the distribution, introducing new hyperparameters to tune and numerical errors.

In this case, it is common practice to assume the messages belong to a class of parametric probability density and reduce BP to an iterative algorithm on the parameters of this density. The simplest case is Gaussian Belief Propagation, in which case we assume the messages take the shape of a Gaussian density, see for example (Shental et al., 2008). In general, an ansatz introduces an inductive bias on the algorithm which will be reflected on the shape of the final BP marginals. This is a consequence of the fact that the model is fully-connected and with weakly interacting edges, implying that the distribution of the pre-activations is asymptotically Gaussian thanks to the central limit theorem. Gaussianity of the pre-activations will imply the posterior marginals take a particularly simple shape of a Gaussian convolution with the prior and likelihoods.

To see this, we start by looking on the factor-to-variable beliefs:
$$
\begin{equation*}
\hat{m}_{i \rightarrow k}^{t}\left(\theta_{k}\right) \propto \int_{\mathbb{R}}\left(\prod_{l \neq k} \mathrm{~d} \theta_{l} m_{l \rightarrow i}^{t}\left(\theta_{l}\right)\right) \psi\left(y_{i} \mid\left\langle\boldsymbol{x}_{i}, \boldsymbol{\theta}\right\rangle\right) \tag{D.5}
\end{equation*}
$$
Our goal is to understand how this distribution looks like for the GLM posterior. This expression takes the form of an expectation over $\theta_{l} \sim m_{l \rightarrow i}$, which by assumption are independent conditionally on $\theta_{k}$.

The first step is to study the distribution of the pre-activations $\boldsymbol{z}=\boldsymbol{X} \boldsymbol{\theta} \in \mathbb{R}^{n}$ (a.k.a. local-fields in the physics jargon). Note we can decompose it as:
$$
\begin{equation*}
z_{i}=\sum_{l=1}^{p} X_{i l} \theta_{l}=\sum_{l \neq k} X_{i l} \theta_{l}+X_{i k} \theta_{k} \tag{D.6}
\end{equation*}
$$
This expression takes the form of an expectation over the variable-to-factor belief $m_{l \rightarrow i}$ for $l \in[p] \backslash k$. Recall that by assumption $\theta_{l} \sim m_{l \rightarrow i}$ are independent. Denoting by $\boldsymbol{z}=\boldsymbol{X} \boldsymbol{\theta} \in \mathbb{R}^{n}$ the pre-activations (a.k.a. local-fields in the physics jargon), we can decompose:
$$
\begin{equation*}
z_{i}=\sum_{l=1}^{p} X_{i l} \theta_{l}=\sum_{l \neq k} X_{i l} \theta_{l}+X_{i k} \theta_{k} \tag{D.7}
\end{equation*}
$$

Note that the first term is a sum of $p-1$ independent random variables (recall $X_{i l}$ are i.i.d. and by assumption $\theta_{\ell} \sim m_{l \rightarrow i}$ are independent). Its mean and variance under the $m_{l \rightarrow i}$ expectation reads:
$$
\begin{align*}
\omega_{i \rightarrow k} & =\mathbb{E}_{\theta_{l} \sim m_{l \rightarrow i}}\left[\sum_{l \neq k} X_{i l} \theta_{l}\right]=\sum_{l \neq k} X_{i l} \hat{\theta}_{l \rightarrow i},  \tag{D.8}\\
V_{i \rightarrow k} & =\operatorname{Var}_{\theta_{l} \sim m_{l \rightarrow i}}\left[X_{i l} \theta_{l}\right]=\sum_{l \neq k} V_{l i}^{2} \hat{c}_{l \rightarrow i} . \tag{D.9}
\end{align*}
$$
Where $\hat{\theta}_{k \rightarrow i}$ and $\hat{c}_{k \rightarrow i}$ are the mean and variances of the beliefs $m_{k \rightarrow i}$ :
$$
\begin{equation*}
\hat{\theta}_{k \rightarrow i}^{t}=\int_{\mathbb{R}} \mathrm{d} \theta m_{k \rightarrow i}^{t}(\theta) \theta, \quad \hat{c}_{k \rightarrow i}^{t}\left(\theta_{k}\right)=\int_{\mathbb{R}} \mathrm{d} \theta m_{k \rightarrow i}(\theta)^{t}\left[\left(\theta-\hat{\theta}_{k \rightarrow i}\right)^{2}\right] \tag{D.10}
\end{equation*}
$$
Since $X_{i l} \sim \mathcal{N}(0,1 / p)$, the mean is a $O(1)$ quantity, while the variance is $O(1 / p)$. Therefore, the central limit theorem holds, and we have that:
$$
\begin{equation*}
z_{i}=z_{i \rightarrow k}+X_{i k} \theta_{k}, \quad z_{i \rightarrow k} \sim \mathcal{N}\left(\omega_{i \rightarrow k}, V_{i \rightarrow k}\right) \tag{D.11}
\end{equation*}
$$
Therefore, we can re-write the expectation in eq. (D.5) as:
$$
\begin{equation*}
\hat{m}_{i \rightarrow k}^{t}\left(\theta_{k}\right) \propto \int \frac{\mathrm{d} z}{\sqrt{2 \pi V_{i \rightarrow k}}} e^{-\frac{1}{2 V_{i \rightarrow k}}\left(z-\omega_{i \rightarrow k}-X_{i k} \theta_{k}\right)^{2}} \psi\left(y_{i} \mid z+X_{i k} \theta_{k}\right) \tag{D.12}
\end{equation*}
$$
Note that this reduces the high-dimensional integral over $p-1$ variables to a single Gaussian integral. The attentive reader will notice that eq. (D.5) start to resemble a quantity we met in our replica computation for the GLM: the likelihood effective partition function $Z_{y}$ in eq. (4.44).

We can further simplify these equations by noting that since $X_{i k} \sim \mathcal{N}\left(0, \frac{1}{p}\right)$, the term $X_{i k} \theta_{k}=$ $O(1 / \sqrt{p})$. Therefore, we can expand eq. (D.12):
$$
\hat{m}_{i \rightarrow k}^{t}\left(\theta_{k}\right) \propto \int \frac{\mathrm{d} z}{\sqrt{2 \pi V_{i \rightarrow k}}} e^{-\frac{1}{2 V_{i \rightarrow k}}\left(z-\omega_{i \rightarrow k}\right)^{2}} \psi\left(y_{i} \mid z\right)\left[1-\frac{X_{i k}^{2} \theta_{k}^{2}}{2 V_{i \rightarrow k}}+\frac{z-\omega_{i \rightarrow k}}{V_{i \rightarrow k}} X_{i k} \theta_{k}+\frac{\left(z-\omega_{i \rightarrow k}\right)^{2}}{2 V_{i \rightarrow k}} X_{i k}^{2} \theta_{k}^{2}+o(1 / p)\right]
$$
Defining the so-called likelihood effective partition function and denoiser functions:
$$
\begin{align*}
& Z_{y}(y, \omega, v)=\mathbb{E}_{z \sim \mathcal{N}(\omega, v)}[\psi(y \mid z)]=\int \frac{\mathrm{d} z}{\sqrt{2 \pi v}} e^{-\frac{1}{2}(z-\omega)^{2}} \psi(y \mid z)  \tag{D.13}\\
& f_{y}(y, \omega, v)=\partial_{\omega} \log Z(y, \omega, v)=\frac{\int \frac{\mathrm{d} z}{\sqrt{2 \pi v}} e^{-\frac{1}{2}(z-\omega)^{2}} \psi(y \mid z) \frac{z-\omega}{v}}{\int \frac{\mathrm{~d} z}{\sqrt{2 \pi v}} e^{-\frac{1}{2}(z-\omega)^{2}} \psi(y \mid z)} \tag{D.14}
\end{align*}
$$
and noting the following identity:
$$
\begin{equation*}
\partial_{\omega} f(y, \omega, v)=\frac{\partial_{\omega}^{2} Z_{y}}{Z_{y}}-\left(\frac{\partial_{\omega} Z_{y}}{Z_{y}}\right)^{2}=\frac{\int \frac{\mathrm{d} z}{\sqrt{2 \pi v}} e^{-\frac{1}{2}(z-\omega)^{2}} \psi(y \mid z)\left(\frac{z-\omega}{v}\right)^{2}}{\int \frac{\mathrm{~d} z}{\sqrt{2 \pi v}} e^{-\frac{1}{2}(z-\omega)^{2}} \psi(y \mid z)}-f_{y}(y, \omega, v)^{2}-\frac{1}{v} \tag{D.15}
\end{equation*}
$$
we can write re-write eq. (D.13) as:
$$
\begin{align*}
\hat{m}_{i \rightarrow k}^{t}\left(\theta_{k}\right) \propto & \mathcal{Z}_{y}\left(y, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right)\left[1-\frac{X_{i k}^{2} \theta_{k}^{2}}{2 V_{i \rightarrow k}}+f_{y}\left(y, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) X_{i k} \theta_{k}\right. \\
& \left.\quad+\frac{1}{2}\left(\partial_{\omega} f_{y}\left(y, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right)+f_{y}\left(y, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right)^{2}+\frac{1}{V_{i \rightarrow k}}\right) V_{i k}^{2} \theta_{k}^{2}+o(1 / p)\right] \\
& =\mathcal{Z}_{y}\left(y, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) e^{\frac{1}{2} \partial_{\omega} f_{y}\left(y_{i}, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) V_{i k}^{2} \theta_{k}^{2}+f_{y}\left(y_{i}, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) X_{i k} \theta_{k}}+o(1 / p) \tag{D.16}
\end{align*}
$$
where in the last equality we have re-exponentiated the expression. Finally, defining the following auxiliary variables:
$$
\begin{equation*}
A_{i \rightarrow k}=-\partial_{\omega} f_{y}\left(y_{i}, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) X_{i k}^{2}, \quad b_{i \rightarrow k}=f_{y}\left(y_{i}, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) X_{i k} \tag{D.17}
\end{equation*}
$$
and putting back the normalisation, we conclude that the factor-to-node beliefs are asymptotically given by a Gaussian density with sufficient statistics $\left(b_{i \rightarrow k}, A_{i \rightarrow k}\right)$ :
$$
\begin{equation*}
\hat{m}_{i \rightarrow k}\left(\theta_{k}\right)=\sqrt{\frac{A_{i \rightarrow k}}{2 \pi}} e^{-\frac{1}{2} A_{i \rightarrow k} \theta_{k}^{2}+b_{i \rightarrow k} \theta_{k}} \tag{D.18}
\end{equation*}
$$
Gaussianity of the factor-to-variable beliefs $\hat{m}_{i \rightarrow k}$ directly imply Gaussianity of $m_{k \rightarrow i}$. Indeed, inserting the above in the update equations for the variable-to-factor beliefs give:
$$
\begin{equation*}
m_{k \rightarrow i}\left(\theta_{k}\right)=\frac{\varphi\left(\theta_{k}\right) e^{-\frac{1}{2} \sum_{j \neq i} A_{i \rightarrow k} \theta_{k}^{2}+\sum_{j \neq i} b_{i \rightarrow k} \theta_{k}}}{\int_{\mathbb{R}} \mathrm{d} \theta \varphi(\theta) e^{-\frac{1}{2} \sum_{j \neq i} A_{i \rightarrow k} \theta^{2}+\sum_{j \neq i} b_{i \rightarrow k} \theta}} \tag{D.19}
\end{equation*}
$$
To close the loop, we note that our starting point, the varible-to-factor belief mean and variances defined in eq. (D.10) are related to the above by:
$$
\begin{equation*}
\hat{\theta}_{k \rightarrow i}=f_{\theta}\left(\sum_{j \neq i} b_{k \rightarrow j}, \sum_{j \neq i} A_{k \rightarrow i}\right), \quad \hat{c}_{k \rightarrow i}=\partial_{b} f_{\theta}\left(\sum_{j \neq i} b_{k \rightarrow i}, \sum_{j \neq i} A_{k \rightarrow i}\right) \tag{D.20}
\end{equation*}
$$
where we have defined the prior denoising function:
$$
\begin{equation*}
f_{\theta}(b, A)=\frac{\int_{\mathbb{R}} \mathrm{d} \theta \varphi(\theta) \theta e^{-\frac{1}{2} A \theta^{2}+b \theta}}{\int_{\mathbb{R}} \mathrm{d} \theta \varphi(\theta) e^{-\frac{1}{2} A \theta^{2}+b \theta}} \tag{D.21}
\end{equation*}
$$

Remark 12. A few remarks about reduced BP are in order.
\begin{itemize}
\item[-] All approximations we made are exact to order $o(1 / p)$.
\item[-] For simplicity, we work with the first and second moments $\left(b_{i \rightarrow k}, A_{i \rightarrow k}\right)$. Alternatively, we could have parametrised the factor-to-variable beliefs by the means and variances:
$$
\begin{equation*}
r_{i \rightarrow k}=\frac{b_{i \rightarrow k}}{A_{i \rightarrow k}}, \quad \Sigma_{i \rightarrow k}=\frac{1}{A_{i \rightarrow k}} \tag{D.22}
\end{equation*}
$$
These are the variables used in some of the GAMP papers, e.g. (Zdeborová and Krzakala, 2016).
\item[-] We have introduced different variables, so it is good to keep in mind the meaning of each of them: $\left(\hat{\theta}_{k \rightarrow i}, \hat{c}_{k \rightarrow i}\right)$ are the mean and variance of the (Gaussian) variable-to-factor beliefs; $\left(\omega_{i \rightarrow k}, V_{i \rightarrow k}\right)$ are the mean and variances of the local fields $z_{i \rightarrow k}=\sum_{l \neq k} X_{i l} ;\left(b_{i \rightarrow k}, A_{i \rightarrow k}\right)$ are sufficient statistics to the (Gaussian) factor-to-variable beliefs.
\item[-] In the context of fully-connected mean-field models where rBP is exact, it is also known as reduced Belief Propagation (rBP).
\end{itemize}

The Gaussian Belief Propagation algorithm is summarised in Algorithm 3
\begin{lstlisting}[mathescape=true]
Algorithm 3: rBP
    Input: Data $\boldsymbol{V} \in \mathbb{R}^{n \times p}, \boldsymbol{y} \in \mathbb{R}^{n}$, likelihood $\psi$, prior $\varphi$ (defining $f_{\theta}, f_{y}$ ).
    Initialise $\hat{\theta}_{k \rightarrow i}^{0}, \hat{c}_{k \rightarrow i}^{0}$.
    for $t \leq T$ do
        For every node $k \in[d]$ and factor $i \in[n]$ :
        /* Update pre-activation mean and variances */
        $V_{i \rightarrow k}^{t}=\sum_{l \neq k} X_{i l}^{2} \hat{c}_{l \rightarrow i}^{t} ; \quad \omega_{i \rightarrow k}^{t}=\sum_{l \neq k} X_{i l} \hat{\theta}_{l \rightarrow i}^{t} ;$
        /* Define auxiliary variables $A_{k \rightarrow i}, b_{k \rightarrow i}{ }^{*} /$
        $b_{i \rightarrow k}^{t}=f_{y}\left(y_{i}, \omega_{i \rightarrow k}^{t}, V_{i \rightarrow k}^{t}\right) X_{i k} ; \quad A_{i \rightarrow k}^{t}=-\partial_{\omega} f_{y}\left(y_{i}, \omega_{i \rightarrow k}, V_{i \rightarrow k}\right) X_{i k}^{2}$;
        /* Update marginal mean and variance beliefs */
        $\hat{\theta}_{k \rightarrow i}^{t+1}=f_{\theta}\left(\sum_{j \neq i} b_{j \rightarrow k}^{t}, \sum_{j \neq i} A_{j \rightarrow k}^{t}\right) ; \quad \hat{c}_{j \rightarrow k}^{t+1}=\partial_{b} f_{\theta}\left(\sum_{j \neq i} b_{j \rightarrow k}^{t}, \sum_{j \neq i} A_{j \rightarrow k}^{t}\right) ;$
    end for
    Return: /* Estimated marginal mean and variance */
            $\hat{\theta}_{k}=f_{\theta}\left(\sum_{i=1}^{n} b_{i \rightarrow k}^{T}, \sum_{i=1}^{n} A_{i \rightarrow k}^{T}\right), \quad \hat{c}_{k}=\partial_{b} f_{\theta}\left(\sum_{i=1}^{n} b_{i \rightarrow k}^{T}, \sum_{i=1}^{n} A_{i \rightarrow k}^{T}\right)$
\end{lstlisting}


\section*{D.1.3 From rBP to GAMP}

Reduced BP 3 and GAMP 1 are pretty similar algorithms. A quick comparison reveals that the main different is on that GAMP depends only on the variable and factors nodes, while rBP has a dependence on the edges. Quite surprisingly, we don't loose anything by going from rBP to GAMP, as the approximation we will introduce in this section will only cost us a $o(1 / p)$ factor, and therefore is asymptotically exact at the same order in which Gaussian GP is an exact approximation of BP. Although this might seem a small difference, it dropping the dependence of the edges has massive impact over the running time, reducing the number of operations to $O(n p)$.

The key idea is to realise that the dependence of rBP on the factor/variable nodes is weak. For instance, consider the pre-activation variance:
$$
\begin{equation*}
V_{k \rightarrow i}^{t}=\sum_{l \neq k} X_{i l}^{2} \hat{c}_{l \rightarrow i}^{t}=\sum_{l=1}^{d} X_{i l}^{2} \hat{c}_{l \rightarrow i}^{t}-X_{i k}^{2} \hat{c}_{k \rightarrow i}^{t} \tag{D.23}
\end{equation*}
$$
Note that the first term in the sum is independent of the variable node $k$ - all the dependence is in the second term. However, since $X_{i k} \sim \mathcal{N}\left(0, \frac{1}{p}\right)$, this term is subleading in $p: V_{i k}^{2} \hat{c}_{k \rightarrow i}^{t}=O(1 / p)$. The idea is to propagate this argument by keeping only leading order terms, which are $O(1 / \sqrt{p})$. To implement this, we start by defining the following variable-independent messages:
$$
\begin{equation*}
\left\{\begin{array}{rl}
\omega_{i}^{t} & :=\sum_{l=1}^{d} X_{i l} \hat{\theta}_{l}^{t} \\
V_{i}^{t} & :=\sum_{l=1}^{d} X_{i l}^{2} \hat{c}_{l}^{t}
\end{array}, \quad\left\{\begin{array}{l}
b_{k}^{t}=\sum_{i=1}^{n} b_{i \rightarrow k}=\sum_{i=1}^{n} X_{i k} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right) \\
A_{k}^{t}=\sum_{i=1}^{n} b_{i \rightarrow k}=-\sum_{i=1}^{n} X_{i k}^{2} \partial_{\omega} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right)
\end{array}, \quad \begin{cases}\hat{\theta}_{k}^{t+1} & =f_{\theta}\left(b_{k}, A_{k}\right) \\
\hat{c}_{k}^{t+1} & :=\partial_{b} f_{\theta}\left(b_{k}, A_{k}\right)\end{cases}\right.\right. \tag{D.24}
\end{equation*}
$$

Note that we define the factor independent quantities $\left(b_{k}, A_{k}\right)$ with the sum. This should not be confused with the messages $\left(b_{k \rightarrow i}, A_{k \rightarrow i}\right)$ which are not summed over.

The first step is to note that the variables involving a $X_{i l}^{2}=O(1 / p)$ factor can be directly simplified:
$$
\begin{equation*}
V_{k \rightarrow i}^{t}=V_{i}^{t}+O(1 / p), \quad \sum_{j \neq i} A_{j \rightarrow k}^{t}=A_{k}^{t}+O(1 / p) . \tag{D.25}
\end{equation*}
$$
This is not the case for the other variables. Take for instance:
$$
\begin{equation*}
\hat{\theta}_{k \rightarrow i}^{t+1}=f_{\theta}\left(\sum_{j \neq i} b_{j \rightarrow k}^{t}, \sum_{j \neq i} A_{j \rightarrow k}^{t}\right)=f_{\theta}\left(b_{k}^{t}-b_{i \rightarrow k}^{t}, A_{k}^{t}\right)+O(1 / p) \tag{D.26}
\end{equation*}
$$
But since $b_{i \rightarrow k}^{t}=X_{i k} f_{y}\left(y_{i}, \omega_{i \rightarrow k}^{t}, V_{i \rightarrow k}^{t}\right)=O(1 / \sqrt{p})$, we can expand on the first argument of $f_{\theta}$ to get:
$$
\begin{align*}
\hat{\theta}_{k \rightarrow i}^{t+1} & =f_{\theta}\left(b_{k}^{t}, A_{k}^{t}\right)+\partial_{b} f_{\theta}\left(b_{k}^{t}, A_{k}^{t}\right) b_{k \rightarrow i}+O(1 / p) \\
& =\hat{\theta}_{k}^{t+1}-\hat{c}_{k}^{t+1} b_{k \rightarrow i}^{t}+O(1 / p) \tag{D.27}
\end{align*}
$$
Note that by definition, this also implies that:
$$
\begin{equation*}
\hat{c}_{k \rightarrow i}^{t+1}=\operatorname{Var}\left(\hat{\theta}_{k \rightarrow i}^{t}\right)=\hat{c}_{k}^{t}+O(1 / p) \tag{D.28}
\end{equation*}
$$
since any correction will be quadratic on $b_{k \rightarrow i}^{t}$, hence $O(1 / p)$. Note, however, that the equations are note closed, since they depend on edges through $b_{k \rightarrow i}^{t}$, which itself depends on $\omega_{k \rightarrow i}$. To close them, we need to further simplify their dependence on the edges. Looking at $\omega_{i \rightarrow k}^{t}$
$$
\begin{align*}
\omega_{i \rightarrow k}^{t} & =\sum_{l \neq k} X_{i l} \hat{\theta}_{l \rightarrow i}=\sum_{l \neq k}^{p} X_{i l}\left(\hat{\theta}_{l}^{t+1}-\hat{c}_{l}^{t+1} b_{l \rightarrow i}^{t}+O(1 / p)\right) \\
& =\omega_{i}^{t}-\sum_{k=1}^{p} X_{i k} \hat{c}_{k}^{t} b_{k \rightarrow i}^{t-1}+O(1 / p) \tag{D.29}
\end{align*}
$$
Now noting that:
$$
\begin{align*}
b_{i \rightarrow k}^{t} & =X_{i k} f_{y}\left(y_{i}, \omega_{k \rightarrow i}^{t}, V_{k \rightarrow i}^{t}\right)=X_{i k} f_{y}\left(y_{i}, \omega_{k}^{t}-X_{i k} \hat{\theta}_{k}^{t}, V_{k}^{t}\right)+o(1 / p) \\
& =X_{i k} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right)-X_{i k}^{2} \partial_{\omega} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right) \hat{\theta}_{k}^{t}+o(1 / p) \tag{D.30}
\end{align*}
$$
we have:
$$
\begin{align*}
\omega_{i \rightarrow k}^{t} & =\omega_{i}^{t}+f_{y}\left(y_{i}, \omega_{i}^{t-1}, V_{i}^{t-1}\right) \sum_{k=1}^{p} X_{i k}^{2} \hat{c}_{k}^{t}+O(1 / p) \\
& =\omega_{i}^{t}-V_{i}^{t} f_{y}\left(y_{i}, \omega_{i}^{t-1}, V_{i}^{t-1}\right) \tag{D.31}
\end{align*}
$$
which allow us to write all the updates using only variable and factors. The only missing update is $b_{k}^{t}$, which can be obtained by summing over eq. (D.30):
$$
\begin{align*}
b_{k}^{t} & =\sum_{i=1}^{n} b_{k \rightarrow k}=\sum_{i=1}^{n} X_{i k} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right)-\hat{\theta}_{k}^{t} \sum_{i=1}^{n} X_{i k}^{2} \partial_{\omega} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right)  \tag{D.32}\\
& =\sum_{i=1}^{n} X_{i k} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right)+A_{i}^{t} \hat{\theta}_{k}^{t} \tag{D.33}
\end{align*}
$$
Putting this together, we recover Algorithm 1 in the main. For convenience, we also write it in components here in Algorithm 4.

Remark 13. Two remarks about GAMP:
\begin{lstlisting}[mathescape=true]
Algorithm 4: GAMP
    Input: Data $\boldsymbol{X} \in \mathbb{R}^{n \times p}, \boldsymbol{y} \in \mathbb{R}^{n}$, likelihood $\psi$, prior $\varphi$ (defining $f_{\theta}, f_{y}$ ).
    Initialise $\hat{\theta}_{k}^{0}, \hat{c}_{k}^{0}, g_{i}^{-1}=0$.
    for $t \leq T$ do
        For every node $k \in[d]$ and factor $i \in[n]$ :
        /* Update pre-activation mean and variances */
        $V_{i \rightarrow k}^{t}=\sum_{k=1}^{p} X_{i l}^{2} \hat{c}_{k}^{t} ; \quad \omega_{i}^{t}=\sum_{k=1}^{p} X_{i k} \hat{\theta}_{k}^{t}-V_{i}^{t} g_{i}^{t-1} ;$
        /* Define likelihood denoisers */
        $g_{i}^{t}=f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right) ; \quad \partial g_{i}=\partial_{\omega} f_{y}\left(y_{i}, \omega_{i}^{t}, V_{i}^{t}\right) ;$
        /* Update A $A_{k}, b_{k}{ }^{*}$ /
        $A_{k}^{t}=-\sum_{i=1}^{n} X_{i k}^{2} \partial g_{i} ; \quad b_{k}^{t}=\sum_{i=1}^{n} X_{i k} g_{i}^{t}+A_{i}^{t} \hat{\theta}_{k}^{t} ;$
        /* Update mean and variance*/
        $\hat{\theta}_{k}^{t+1}=f_{\theta}\left(b_{i}^{t}, A_{i}^{t}\right) ; \quad \hat{c}_{k}^{t+1}=\partial_{b} f_{\theta}\left(b_{k}^{t}, A_{k}^{t}\right) ;$
    end for
    Return: GAMP mean and variance $\hat{\theta}_{k}^{T}, \hat{c}_{k}^{T}$
\end{lstlisting}

\begin{itemize}
\item[-] The term $V_{i} g_{i}^{t-1}$ is known as the Onsager term, and plays a fundamental in ensuring that the AMP marginals remain Gaussian at every iteration, despite the non-Gaussian correlations introduced when repeatedly iterating over the covariates matrix $X_{i k}$. The fact that at iteration $t$ it depends on the previous iterate $t-1$ is also crucial for the stability of the algorithm, and was a source of confusion in the early literature in the context of the TAP equations, see (Zdeborová and Krzakala, 2016) for a discussion.
\item[-] Since $X_{k i} \sim \mathcal{N}(0,1 / p)$, we have $\operatorname{Var}\left(X_{k i}^{2}\right)=O\left(1 / p^{2}\right)$, which means that $X_{i k}^{2}$ concentrate to leading order in $O(1 / p)$. Therefore, we can further take $X_{k i}^{2} \rightarrow 1 / p$ in all terms of GAMP 4 where $X_{k i}^{2}$ appears.
\end{itemize}

\section*{D. 2 State Evolution}

In this section, we discuss the derivation of the state evolution equations. As in Appendix D.1, to simplify the exposition we will focus in the isotropic case $\boldsymbol{x} \sim \mathcal{N}\left(\mathbf{0}, \frac{1}{p} \boldsymbol{I}_{p}\right)$, and will assume that data was independently drawn generated from:
$$
\begin{equation*}
y_{i} \sim P_{\star}\left(y_{i} \mid\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}\right\rangle\right), \quad \boldsymbol{\beta}_{\star} \sim \prod_{k=1}^{p} P_{\beta}\left(\beta_{k}\right) \tag{D.34}
\end{equation*}
$$
As before, the discussion can be generalised to the full GCM model, with non-separable signal distribution $P_{\boldsymbol{\beta}}$ (see (Berthier et al., 2020; Gerbelot and Berthier, 2023)) and non-isotropic covariates $(\boldsymbol{u}, \boldsymbol{v})$ (see (Clarté et al., 2023)).

The goal of state evolution is to derive a closed set of equations tracking the performance of the GAMP algorithm 4.

\section*{D.2.1 Derivation of the state evolution equations}

State evolution can be derived both from GAMP 4 or rBP 3 - since these are asymptotically equivalent algorithms, there is no difference. Here we opt to derive it from rBP since it is neater. The starting point is to note that the pre-activation of the data likelihood $\boldsymbol{\nu}=\boldsymbol{X} \boldsymbol{\beta}_{\star}$ is a Gaussian variable with zero mean and covariance $\mathbb{E}\left[\boldsymbol{\nu} \boldsymbol{\nu}^{\top}\right]=\rho \boldsymbol{I}_{n}$ with $\rho=\mathbb{E}\left[1 / p\left\|\boldsymbol{\beta}_{\star}\right\|^{2}\right]$. The rBP estimator $\hat{\theta}_{k \rightarrow i}^{t}$ correlates with the target pre-activations $\nu$ through the covariates $\boldsymbol{X}_{i k}$, and our go is to track these correlations.

First, as we already noted in remark 13, to leading order $X_{i k}^{2}=\frac{1}{p}+o(1 / p)$. Therefore, to leading order the variables $V_{i}$ and $A_{k}$ are independent of the covariates:
$$
\begin{align*}
V_{i \rightarrow k}^{t} & =V_{i}^{t}+o(1 / p)=\frac{1}{p} \sum_{k=1}^{p} \hat{c}_{k}^{t}+o(1 / p)=\frac{\mathbf{1}^{\top} \hat{\boldsymbol{c}}^{t}}{p}+o(1 / p)  \tag{D.35}\\
\sum_{j \neq i} A_{j \rightarrow k}^{t} & =A_{i}^{t}+o(1 / p)=-\frac{1}{p} \sum_{i=1}^{n} \partial g_{i}^{t}+o(1 / p)=-\frac{\mathbf{1}_{n}^{\top} \boldsymbol{\partial} \boldsymbol{g}^{t}}{p}+o(1 / p) \tag{D.36}
\end{align*}
$$
This means all the dependence on $X_{i k}$ (and hence correlation with $\boldsymbol{\nu}$ ) is through $\omega_{i \rightarrow k}^{t}$ and $b_{i \rightarrow k}^{t}$. Let's start with the first.

At every iteration $t<T, \hat{\theta}_{l \rightarrow i}^{t}$ are independent of $X_{i k}$, and since $X_{k i} \sim \mathcal{N}(0,1 / p)$ the variables $\omega_{i \rightarrow k}^{t}=\sum_{l \neq k} X_{i l} \hat{\theta}_{l \rightarrow i}$ are jointly Gaussian with mean $\mathbb{E}\left[\omega_{i \rightarrow k}\right]=0$ and covariance given by:
$$
\begin{align*}
\mathbb{E}\left[\omega_{i \rightarrow k} \omega_{j \rightarrow l}\right] & =\delta_{i j} \delta_{k l} \frac{1}{p} \sum_{m \neq k}\left(\hat{\theta}_{m \rightarrow i}^{t}\right)^{2}=\delta_{i j} \delta_{k l} \frac{1}{p} \sum_{m}\left(\hat{\theta}_{m}^{t}\right)^{2}+o(1 / p) \\
& =\delta_{i j} \delta_{k l} \frac{1}{p}\left\|\boldsymbol{\theta}^{t}\right\|_{2}^{2}+o(1 / p) \tag{D.37}
\end{align*}
$$
where $\boldsymbol{\theta}^{t} \in \mathbb{R}^{p}$ is the vector with components $\theta_{k}^{t}$. Moreover, $\omega_{i \rightarrow k}^{t}$ are correlated to the target preactivation. Decomposing:
$$
\begin{equation*}
\nu_{j}=\sum_{l=1}^{p} X_{j k} \beta_{\star, l}=\sum_{l \neq k}^{p} X_{j l} \beta_{\star, l}+X_{j k} \beta_{\star, k}=\nu_{j \rightarrow k}+X_{j k} \beta_{\star, k} \tag{D.38}
\end{equation*}
$$
We have:
$$
\begin{equation*}
\mathbb{E}\left[\omega_{i \rightarrow k}^{t} \nu_{j \rightarrow l}\right]=\delta_{i j} \delta_{k l} \frac{1}{p} \sum_{l \neq k} \hat{\theta}_{l \rightarrow i} \beta_{\star, l}=\delta_{i j} \delta_{k l} \frac{1}{p}\left\langle\hat{\boldsymbol{\theta}}^{t}, \boldsymbol{\beta}_{\star}\right\rangle+o(1 / p) \tag{D.39}
\end{equation*}
$$

Note that $\omega_{i \rightarrow k}^{t}=\sum_{l \neq k} X_{i l} \hat{\theta}_{l}^{t}$ are independent of $X_{i k}$ but $\nu_{j}$ does. Therefore, this decomposition is not necessary at this step, since the additional term is zero under the expectation. However, this decomposition will be important for the following steps.

Therefore, defining:
$$
\begin{equation*}
q^{t}=\frac{\left\|\hat{\boldsymbol{\theta}}^{t}\right\|_{2}^{2}}{p}, \quad m=\frac{\left\langle\hat{\boldsymbol{\theta}}^{t}, \boldsymbol{\beta}_{\star}\right\rangle}{p} \tag{D.40}
\end{equation*}
$$
We conclude that to leading order:
$$
\begin{equation*}
\left(\omega_{i \rightarrow k}^{t}, \nu_{i \rightarrow k}\right) \sim \mathcal{N}\left(\mathbf{0}_{2},\left[\begin{array}{cc}
\rho & m^{t} \\
m^{t} & q^{t}
\end{array}\right]\right) \tag{D.41}
\end{equation*}
$$
independently over $i \in[n]$ and $k \in[p]$. Now let's look at $b$, which is a trickier term:
$$
\begin{equation*}
\sum_{j \neq i} b_{j \rightarrow k}=\sum_{j \neq i} X_{j k} f_{y}\left(y_{j}, \omega_{j \rightarrow k}, V_{j \rightarrow k}\right) \tag{D.42}
\end{equation*}
$$
The variance $V_{j \rightarrow k}$ concentrates. Moreover, the variable $\omega_{j \rightarrow k}^{t}=\sum_{l \neq k} X_{i l} \hat{\theta}_{l}^{t}$ is independent of $X_{j k}$. However, $y_{j} \sim P_{\star}\left(y \mid\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{x}_{j}\right\rangle\right)$ is correlated with $X_{j k}$ since it involves a sum over all $k \in[n]$. We need
to account for this dependence. For that, let's denote $y_{i}=f_{\star}\left(\nu_{i}\right)$ with $f_{\star}$ a stochastic function. Then, we can then write:
$$
\begin{align*}
\sum_{j \neq i} b_{j \rightarrow k} & =\sum_{j \neq i} X_{j k} f_{y}\left(f_{\star}\left(\nu_{j \rightarrow k}+X_{j k} \beta_{\star, k}\right), \omega_{j \rightarrow k}, V_{j \rightarrow k}\right) \\
& =\sum_{j \neq i} X_{j k} f_{y}\left(f_{\star}\left(\nu_{j \rightarrow k}\right), \omega_{j \rightarrow k}, V_{j \rightarrow k}\right)+\beta_{\star, k} \sum_{j \neq i} X_{j k}^{2} \partial_{\nu} f_{y}\left(f_{\star}\left(\nu_{j \rightarrow k}\right), \omega_{j \rightarrow k}, V_{j \rightarrow k}\right) \tag{D.43}
\end{align*}
$$
Let's look at both terms in this sum separately. With our splitting, $f_{y}\left(f_{\star}\left(\nu_{j \rightarrow k}\right), \omega_{j \rightarrow k}^{t}, V_{j \rightarrow k}^{t}\right)$ are independent of $X_{j k}$. Moreover, they are also independent over $j$. Therefore, again, the CLT holds, and this first term will be an asymptotically Gaussian random variable with zero mean and variance given by:
$$
\begin{equation*}
\hat{q}=\alpha \mathbb{E}_{(\nu, \omega)}\left[f_{y}\left(f_{\star}(\nu), \omega, v\right)^{2}\right] \tag{D.44}
\end{equation*}
$$
where $\alpha=n / d, v=\frac{1}{p}\left\langle\mathbf{1}_{p}, \hat{\boldsymbol{c}}^{t}\right\rangle$ and the expectation is over eq. (D.41). To leading order, the second concentrates. Defining:
$$
\begin{equation*}
\hat{m}=\alpha \mathbb{E}_{(\nu, \omega)}\left[\partial_{\nu} f_{y}\left(f_{\star}(\nu), \omega, v\right)\right] . \tag{D.45}
\end{equation*}
$$
We can write:
$$
\begin{equation*}
b_{k}^{t}=\sqrt{\hat{q}^{t}} \xi+\hat{m}^{t} \beta_{\star, k} \tag{D.46}
\end{equation*}
$$
Moreover, note that we can also relate $A_{i}^{t}$ in eq. (D.36) to the above:
$$
\begin{equation*}
\hat{v}:=A_{k}^{t}=-\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[\partial_{\omega} f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)\right] \tag{D.47}
\end{equation*}
$$

To close the equations, it remains to relate $(\hat{q}, \hat{m})$ to $(q, m, v)$. This can be achieved by using the definition of the updates:
$$
\begin{equation*}
\hat{\theta}_{k}^{t+1}=f_{\theta}\left(b_{i}^{t}, A_{i}^{t}\right), \quad \hat{c}_{k}^{t+1}=\partial_{b} f_{\theta}\left(b_{k}^{t}, A_{k}^{t}\right) \tag{D.48}
\end{equation*}
$$
Which give us:
$$
\begin{align*}
q^{t+1} & =\mathbb{E}_{\xi, \beta_{\star}}\left[f_{\theta}\left(\sqrt{\hat{q}^{t}} \xi+\hat{m} \beta_{\star}, \hat{q}^{t}\right)^{2}\right],  \tag{D.49}\\
m^{t+1} & =\mathbb{E}_{\xi, \beta_{\star}}\left[f_{\theta}\left(\sqrt{\hat{q}^{t}} \xi+\hat{m}^{t} \beta_{\star}, \hat{q}^{t}\right) \beta_{\star}\right]  \tag{D.50}\\
v^{t+1} & =\mathbb{E}_{\xi, \beta_{\star}}\left[\partial_{b} f_{\theta}\left(\sqrt{\hat{q}^{t}} \xi+\hat{m}^{t} \beta_{\star}, \hat{q}^{t}\right)\right] \tag{D.51}
\end{align*}
$$
Putting together, we have the following state evolution equations:
$$
\begin{equation*}
\left\{\begin{array}{l}
\hat{v}^{t}=-\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[\partial_{\omega} f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)\right] \\
\hat{q}^{t}=\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)^{2}\right] \\
\hat{m}^{t}=\alpha \mathbb{E}_{\left(\nu, \omega^{t}\right)}\left[\partial_{\nu} f_{y}\left(f_{\star}(\nu), \omega^{t}, v^{t}\right)\right]
\end{array}, \quad\left\{\begin{array}{l}
v^{t+1} \\
q^{t+1} \\
m^{t+1} \\
=\mathbb{E}_{\xi, \beta_{\star}}\left[\partial_{b} f_{\theta}\left(\sqrt{\hat{q}^{t}} \xi+\hat{m}^{t} \beta_{\star}, \hat{v}^{t}\right)\right]
\end{array}\right.\right. \tag{D.52}
\end{equation*}
$$

\section*{E Massaging the self-consistent equations}

\section*{E. 1 A simplified expression for ridge regression on the GCM}

We are interested in finding a closed-form expression for the asymptotic excess risk of ridge regression for the Gaussian covariate model:
$$
\begin{equation*}
r-\sigma^{2}=1+q-2 m \tag{E.1}
\end{equation*}
$$
where $q, m$ solve the following self-consistent equations:
$$
\begin{equation*}
\left\{\begin{array} { l }
{ \hat { v } = \frac { \alpha } { 1 + v } } \\
{ \hat { q } = \alpha \frac { 1 + \sigma ^ { 2 } + q - 2 m } { ( 1 + v ) ^ { 2 } } } \\
{ \hat { m } = \sqrt { \gamma } \frac { \alpha } { 1 + v } }
\end{array} \quad \left\{\begin{array}{l}
v=\frac{1}{p} \operatorname{Tr} \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-1} \\
q=\frac{1}{p} \operatorname{Tr}\left(\hat{q} \boldsymbol{\Omega}+\hat{m}^{2} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-2} \\
m=\sqrt{\gamma} \frac{\hat{m}}{p} \operatorname{Tr} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-1}
\end{array}\right.\right. \tag{E.2}
\end{equation*}
$$
To alleviate the notation, we define a short-hand for the normalised trace of a matrix $\boldsymbol{A} \in \mathbb{R}^{n \times n}$ :
$$
\begin{equation*}
\operatorname{tr} \boldsymbol{A}:=\frac{1}{n} \operatorname{Tr} \boldsymbol{A} . \tag{E.3}
\end{equation*}
$$
and for the resolvent of $\boldsymbol{\Omega} \in \mathbb{R}^{p \times p}$ evaluated at the negative real axis $z=-t$ :
$$
\begin{equation*}
\boldsymbol{R}(t ; \boldsymbol{\Omega})=\left(\boldsymbol{\Omega}+t \boldsymbol{I}_{p}\right)^{-1}, \quad t \in \mathbb{R}_{+} \tag{E.4}
\end{equation*}
$$
When it is clear from the context, we will omit the dependency on $\boldsymbol{\Omega}$ and denote $\boldsymbol{R}(t ; \boldsymbol{\Omega}) \boldsymbol{R}(t)$. First, note that many of these variables are redundant. For instance, we can solve for:
$$
\begin{equation*}
v=\frac{\alpha}{\hat{v}}-1 \tag{E.5}
\end{equation*}
$$
Inserting this in the equation for $v$, we get a closed equation for $\hat{v}$ :
$$
\begin{equation*}
\frac{\alpha}{\hat{v}}-1=\operatorname{tr} \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-1}=\frac{1}{\hat{v}} \operatorname{tr} \boldsymbol{\Omega}\left(\frac{\lambda}{\hat{v}} \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-1}=\frac{1}{\hat{v}} \operatorname{df}_{1}(\lambda / \hat{v}) \tag{E.6}
\end{equation*}
$$
where we defined the (normalised) degrees of freedom (c.f. Definition 7):
$$
\begin{equation*}
\tilde{\mathrm{df}}_{\alpha}(\lambda ; \boldsymbol{\Omega})=\frac{1}{p} \mathrm{df}_{\alpha}(\nu ; \boldsymbol{\Omega})=\frac{1}{p} \operatorname{Tr} \boldsymbol{\Omega}^{\alpha}\left(\lambda \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-\alpha} \tag{E.7}
\end{equation*}
$$
This suggests that it makes sense to work with the following variable $\nu=\lambda / \hat{v} \in \mathbb{R}_{+}$, so that eq. (E.6) read:
$$
\begin{equation*}
\alpha \nu-\lambda=\nu \tilde{\mathrm{df}}_{1}(\nu) \quad \Leftrightarrow \quad \alpha-\frac{\lambda}{\nu}=\tilde{\mathrm{df}}_{1}(\nu) \tag{E.8}
\end{equation*}
$$
Similarly, we can trivially rewrite $\hat{m}$ as a function of $\hat{v}$ :
$$
\begin{equation*}
\hat{m}=\sqrt{\gamma} \hat{v} \tag{Е.9}
\end{equation*}
$$
Which allow us to write $m$ entirely as a function of $\hat{v}$
$$
\begin{align*}
m & =\gamma \hat{v} \operatorname{tr} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-1} \\
& =\gamma \operatorname{tr} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\left(\lambda / \hat{v} \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-1} \\
& =\gamma \operatorname{tr} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top} \boldsymbol{R}(\nu) \tag{E.10}
\end{align*}
$$
We now note that:
$$
\begin{equation*}
\hat{q}=\frac{\hat{v}^{2}}{\alpha} r \tag{E.11}
\end{equation*}
$$
Inserting in the equation for $q$ :
$$
\begin{align*}
q & =\hat{v}^{2} \operatorname{tr}\left(\frac{r}{\alpha} \boldsymbol{\Omega}+\gamma \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Omega}\left(\lambda \boldsymbol{I}_{p}+\hat{v} \boldsymbol{\Omega}\right)^{-2} \\
& =\operatorname{tr}\left(\frac{r}{\alpha} \boldsymbol{\Omega}+\gamma \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Omega}\left(\lambda / \hat{v} \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-2}  \tag{E.12}\\
& =\operatorname{tr}\left(\frac{r}{\alpha} \boldsymbol{\Omega}+\gamma \boldsymbol{\Phi} \boldsymbol{\beta}_{\star} \boldsymbol{\beta}_{\star}^{\top} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Omega} \boldsymbol{R}(\nu)^{2} \tag{E.13}
\end{align*}
$$
which we can also write as:
$$
q=\frac{r}{\alpha} \tilde{\mathrm{df}}_{2}(\nu)+\frac{\gamma}{p}\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\lambda \boldsymbol{I}_{p}\right)^{-2} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle
$$

(E.14)

(E.15)
This allow us to derive a self-consistent equation for the risk:
$$
\begin{equation*}
r-\sigma^{2}:=\rho+q-2 m=\rho+\frac{r}{\alpha} \tilde{\mathrm{df}}_{2}(\nu)+B-2 m \tag{E.16}
\end{equation*}
$$
with:
$$
\begin{align*}
B & :=\frac{\gamma}{p}\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{p}\right)^{-2} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle \\
& \stackrel{(a)}{=} m-\frac{\gamma \nu}{p}\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star},\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{p}\right)^{-2} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle \\
m & =\frac{\gamma}{p}\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star},\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{p}\right)^{-1} \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle \tag{E.17}
\end{align*}
$$
where in (a) we used the following identity:
$$
\begin{equation*}
\boldsymbol{\Omega}\left(\nu \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-1}=\left(\boldsymbol{\Omega}+\nu \boldsymbol{I}_{p}-\nu \boldsymbol{I}_{p}\right)\left(\nu \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-1}=\boldsymbol{I}_{p}-\nu\left(\nu \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-1} \tag{E.18}
\end{equation*}
$$
This can be solved to yield an expression for the excess risk:
$$
\begin{align*}
r-\sigma^{2} & =\frac{\alpha}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)}(\rho+B-2 m)+\sigma^{2} \frac{\tilde{\mathrm{df}}_{2}(\nu)}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)} \\
& =\frac{\alpha}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)}\left(\rho-\gamma / p\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star},\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu)\right) \boldsymbol{R}(\nu) \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle\right)+\sigma^{2} \frac{\tilde{\mathrm{df}}_{2}(\nu)}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)} \tag{E.19}
\end{align*}
$$
and allow us to identify the bias and variance decomposition of the excess risk:
$$
\begin{align*}
\mathcal{B}(\alpha, \gamma, \lambda) & =\frac{\alpha}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)}\left(\rho-\gamma / p\left\langle\boldsymbol{\Phi} \boldsymbol{\beta}_{\star},\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu)\right) \boldsymbol{R}(\nu) \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle\right)  \tag{E.20}\\
\mathcal{V}(\alpha, \gamma, \lambda) & =\sigma^{2} \frac{\tilde{\mathrm{df}}_{2}(\nu)}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)} \tag{E.21}
\end{align*}
$$
with $\nu$ the solution of:
$$
\begin{equation*}
\alpha-\frac{\lambda}{\nu}=\tilde{\mathrm{df}}_{1}(\nu) \tag{E.22}
\end{equation*}
$$
Finally, note that this expression can be written in terms of an integral. Consider the spectral decomposition of $\boldsymbol{\Omega}$ :
$$
\begin{equation*}
\boldsymbol{\Omega}=\sum_{j=1}^{p} \sigma_{j} \boldsymbol{u}_{j} \boldsymbol{u}_{j}^{\top} \tag{E.23}
\end{equation*}
$$
We can define:
$$
\begin{equation*}
\eta_{j}=\left\langle\boldsymbol{u}_{j}, \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle \tag{E.24}
\end{equation*}
$$
Then, defining the joint density:
$$
\begin{equation*}
\mu(\eta, \sigma)=\sum_{j=1}^{p} \delta\left(\eta-\eta_{j}\right) \delta\left(\sigma_{j}-\sigma\right) \tag{E.25}
\end{equation*}
$$

Equation (E.19) can be rewritten as:
$$
\begin{align*}
\mathcal{B}(\alpha, \gamma, \lambda) & =\frac{\alpha}{\alpha-\mathbb{E}_{\sigma \sim \mu}\left[\frac{\sigma^{2}}{(\sigma+\nu)^{2}}\right]}\left(\rho-\gamma \mathbb{E}_{(\eta, \sigma) \sim \mu}\left[\frac{\eta^{2}}{\sigma+\nu}\left(\frac{\nu}{\sigma+\nu}+1\right)\right]\right)  \tag{E.26}\\
\mathcal{V}(\alpha, \gamma, \lambda) & =\sigma^{2} \frac{\mathbb{E}_{\sigma \sim \mu}\left[\frac{\sigma^{2}}{(\sigma+\nu)^{2}}\right]}{\alpha-\mathbb{E}_{\sigma \sim \mu}\left[\frac{\sigma^{2}}{(\sigma+\nu)^{2}}\right]} \tag{E.27}
\end{align*}
$$
with $\nu$ the solution of:
$$
\begin{equation*}
\alpha-\frac{\lambda}{\nu}=\mathbb{E}\left[\frac{\sigma}{\sigma+\nu}\right] \tag{E.28}
\end{equation*}
$$

\section*{E. 2 Well-specified ridge regression}

In the well specified case, we have $\gamma=1(p=d)$ and $\boldsymbol{\Phi}=\boldsymbol{\Omega}$. Note the variance term remains the same, while the bias term now reads:
$$
\begin{equation*}
\mathcal{B}(\alpha, \gamma, \lambda)=\frac{\alpha}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)}\left(\rho-1 / p\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}^{2}\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu)\right) \boldsymbol{R}(\nu) \boldsymbol{\beta}_{\star}\right\rangle\right) \tag{E.29}
\end{equation*}
$$
Using eq. (E.18) again:
$$
\begin{align*}
\boldsymbol{\Omega}^{2} \boldsymbol{R}(\nu) & =\boldsymbol{\Omega}-\nu \boldsymbol{\Omega} \boldsymbol{R}(\nu) \\
\boldsymbol{\Omega}^{2} \boldsymbol{R}(\nu)^{2} & =\boldsymbol{\Omega} \boldsymbol{R}(\nu)-\nu \boldsymbol{\Omega} \boldsymbol{R}(\nu)^{2} \tag{E.30}
\end{align*}
$$
This allow us to simplify the inner product term:
$$
\begin{equation*}
1 / p\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}^{2}\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu)\right) \boldsymbol{R}(\nu) \boldsymbol{\beta}_{\star}\right\rangle=\rho-\nu^{2} / p\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega} \boldsymbol{R}(\nu)^{2} \boldsymbol{\beta}_{\star}\right\rangle \tag{E.31}
\end{equation*}
$$
Therefore, the bias term simplifies, and is given by:
$$
\begin{equation*}
\mathcal{B}(\alpha, \lambda)=\frac{\alpha \nu^{2}}{\alpha-\tilde{\mathrm{df}}_{2}(\nu)} \frac{1}{p}\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Omega}\left(\nu \boldsymbol{I}_{p}+\boldsymbol{\Omega}\right)^{-2} \boldsymbol{\beta}_{\star}\right\rangle \tag{E.32}
\end{equation*}
$$

Isotropic covariance - Consider the isotropic case where $\boldsymbol{\Omega}=\boldsymbol{I}_{d}$. We then have:
$$
\begin{equation*}
\alpha-\frac{\lambda}{\nu}=\frac{1}{1+\nu} \tag{E.33}
\end{equation*}
$$
Which admits an explicit solution:
$$
\begin{equation*}
\nu_{\star}(\alpha, \lambda)=\frac{1-\alpha+\lambda+\sqrt{(1-\alpha+\lambda)^{2}+4 \alpha \lambda}}{2 \alpha} \tag{E.34}
\end{equation*}
$$
and the bias and variance terms can be simplified to:
$$
\begin{align*}
& \mathcal{B}(\alpha, \lambda)=\frac{\alpha \nu_{\star}^{2}}{\alpha-\tilde{\mathrm{df}}_{2}\left(\nu_{\star}\right)} \frac{\rho}{\left(1+\nu_{\star}\right)^{2}}=\frac{\alpha \rho \nu_{\star}^{2}}{\alpha\left(1+\nu_{\star}\right)^{2}-1} \\
& \mathcal{V}(\alpha, \lambda)=\sigma^{2} \frac{\tilde{\mathrm{df}}_{2}\left(\nu_{\star}\right)}{\alpha-\tilde{\mathrm{df}}_{2}\left(\nu_{\star}\right)}=\frac{\sigma^{2}}{\alpha\left(1+\nu_{\star}\right)^{2}-1} \tag{E.35}
\end{align*}
$$
Note in particular that at interpolation $\lambda=0^{+}$, we have:
$$
\begin{equation*}
\nu_{\star}(0, \alpha)= \begin{cases}1 / \alpha-1 & \text { for } 0 \leq \alpha<1 \\ 0 & \text { for } \alpha \geq 1\end{cases} \tag{E.36}
\end{equation*}
$$
and therefore:
$$
\begin{equation*}
\mathcal{B}(\alpha, 0)=\left\{\begin{array}{ll}
\frac{1-\alpha}{\alpha^{2}} & \text { for } 0 \leq \alpha<1 \\
0 & \text { for } \alpha \geq 1
\end{array}, \quad \mathcal{V}(\alpha, 0)= \begin{cases}\frac{\sigma^{2} \alpha}{1-\alpha} & \text { for } 0 \leq \alpha<1 \\
\infty & \text { for } \alpha=1 \\
\frac{\sigma^{2}}{\alpha-1} & \text { for } \alpha>1\end{cases}\right. \tag{E.37}
\end{equation*}
$$
In particular, note that we have $\nu_{\star}(\lambda, 1) \sim \sqrt{\lambda}$ as $\lambda \rightarrow 0^{+}$, therefore $\mathcal{V}(\lambda, 1) \sim \frac{1}{\sqrt{\lambda}}$ as $\lambda \rightarrow 0^{+}$.

\section*{E. 3 Random features ridge regression}

We now consider the particular example of ridge regression on the random features model, where:
$$
\begin{equation*}
\boldsymbol{\Phi}=b_{1} \frac{\boldsymbol{W}_{0}}{\sqrt{d}}, \quad \boldsymbol{\Omega}=b_{1}^{2} \frac{\boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}}{d}+b_{\star}^{2} \boldsymbol{I}_{p}=b_{1}^{2} \frac{\boldsymbol{W}_{0} \boldsymbol{W}_{0}^{\top}}{d}+b_{\star}^{2} \boldsymbol{I}_{p} \tag{E.38}
\end{equation*}
$$
In particular, note that we have:
$$
\begin{equation*}
\boldsymbol{\Omega}=\boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}+b_{\star}^{2} \boldsymbol{I}_{p} \tag{E.39}
\end{equation*}
$$
which means that $\boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}$ and $\boldsymbol{\Omega}$ are jointly diagonalisable. We start the discussion by simplifying the bias term. Consider the inner product term in eq. (E.20):
$$
\begin{equation*}
1 / p\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Phi}^{\top}\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu ; \boldsymbol{\Omega})\right) \boldsymbol{R}(\nu ; \boldsymbol{\Omega}) \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle \tag{Е.40}
\end{equation*}
$$
Recalling the following Woodbury identities for a rectangular matrix $\boldsymbol{U} \in \mathbb{R}^{p \times d}$ :
$$
\begin{align*}
& \boldsymbol{U}^{\top}\left(\lambda \boldsymbol{I}_{p}+\boldsymbol{U} \boldsymbol{U}^{\top}\right)^{-1} \boldsymbol{U}=\boldsymbol{I}_{d}-\lambda\left(\lambda \boldsymbol{I}_{d}+\boldsymbol{U}^{\top} \boldsymbol{U}\right)^{-1}  \tag{E.41}\\
& \boldsymbol{U}^{\top}\left(\lambda \boldsymbol{I}_{p}+\boldsymbol{U} \boldsymbol{U}^{\top}\right)^{-2} \boldsymbol{U}=\left(\lambda \boldsymbol{I}_{d}+\boldsymbol{U}^{\top} \boldsymbol{U}\right)^{-1}-\lambda\left(\lambda \boldsymbol{I}_{d}+\boldsymbol{U}^{\top} \boldsymbol{U}\right)^{-2} \tag{Е.42}
\end{align*}
$$
Defining the shorthand $\tilde{\nu}=\nu+b_{\star}^{2}$ to lighten the notation and using the above, we can write:
$$
\begin{align*}
\boldsymbol{\Phi}^{\top} \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}\right) \boldsymbol{\Phi} & =\boldsymbol{I}_{d}-\tilde{\nu}\left(\tilde{\nu} \boldsymbol{I}_{d}+\boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)^{-1} \\
& =\boldsymbol{I}_{d}-\tilde{\nu} \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)  \tag{E.43}\\
\boldsymbol{\Phi}^{\top} \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}\right)^{2} \boldsymbol{\Phi} & =\left(\tilde{\nu} \boldsymbol{I}_{d}+\boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)^{-1}-\tilde{\nu}\left(\tilde{\nu} \boldsymbol{I}_{d}+\boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)^{-2} \\
& =\boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)-\tilde{\nu} \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)^{2} \tag{E.44}
\end{align*}
$$
With this, we can write the inner product term:
$$
\begin{align*}
\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{\Phi}^{\top}\left(\boldsymbol{I}_{p}+\nu \boldsymbol{R}(\nu ; \boldsymbol{\Omega})\right) \boldsymbol{R}(\nu ; \boldsymbol{\Omega}) \boldsymbol{\Phi} \boldsymbol{\beta}_{\star}\right\rangle & =\left\|\boldsymbol{\beta}_{\star}\right\|_{2}^{2}-(\tilde{\nu}-\nu)\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right) \boldsymbol{\beta}_{\star}\right\rangle+\nu \tilde{\nu}\left\langle\boldsymbol{\beta}_{\star}, \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)^{2} \boldsymbol{\beta}_{\star}\right\rangle \\
& =d \rho-\left\langle\boldsymbol{\beta}_{\star},\left(b_{\star}^{2}+\nu\left(\nu+b_{\star}^{2}\right) \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)\right) \boldsymbol{R}\left(\tilde{\nu} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right) \boldsymbol{\beta}_{\star}\right\rangle \tag{Е.45}
\end{align*}
$$
Therefore, the bias term can be simplified to:
$$
\begin{equation*}
\mathcal{B}(\alpha, \gamma, \lambda)=\frac{\alpha \gamma / p\left\langle\boldsymbol{\beta}_{\star},\left(b_{\star}^{2}+\nu\left(\nu+b_{\star}^{2}\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right) \boldsymbol{\beta}_{\star}\right\rangle}{\alpha-\tilde{\mathrm{df}}_{2}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}\right)} \tag{E.46}
\end{equation*}
$$
If moreover we assume the target weights are random: $\boldsymbol{\beta}_{\star} \sim \mathcal{N}\left(\mathbf{0}, \boldsymbol{I}_{d}\right)$, we have concentration of the quadratic forms on the trace, giving us:
$$
\begin{equation*}
\mathcal{B}(\alpha, \gamma, \lambda)=\frac{\alpha / d \operatorname{Tr}\left\{\left(b_{\star}^{2}+\nu\left(\nu+b_{\star}^{2}\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)\right) \boldsymbol{R}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi}^{\top} \boldsymbol{\Phi}\right)\right\}}{\alpha-\tilde{\mathrm{df}}_{2}\left(\nu+b_{\star}^{2} ; \boldsymbol{\Phi} \boldsymbol{\Phi}^{\top}\right)} \tag{E.47}
\end{equation*}
$$
Note that the trace in the enumerator in over a $\mathbb{R}^{d \times d}$ matrix, while the one in the denominator is over $\mathbb{R}^{p \times p}$.

\section*{References}

Ehsan Abbasi, Fariborz Salehi, and Babak Hassibi. Universality in learning from linear measurements. Advances in Neural Information Processing Systems, 32, 2019.

Fabián Aguirre-López, Silvio Franz, and Mauro Pastore. Random features and polynomial rules. arXiv preprint arXiv:2402.10164, 2024.

Benjamin Aubin, Antoine Maillard, Florent Krzakala, Nicolas Macris, Lenka Zdeborová, et al. The committee machine: Computational to statistical gaps in learning a two-layers neural network. Advances in Neural Information Processing Systems, 31, 2018.

Benjamin Aubin, Bruno Loureiro, Antoine Maillard, Florent Krzakala, and Lenka Zdeborová. The spiked matrix model with generative priors. Advances in Neural Information Processing Systems, 32, 2019.

Benjamin Aubin, Bruno Loureiro, Antoine Baker, Florent Krzakala, and Lenka Zdeborová. Exact asymptotics for phase retrieval and compressed sensing with random generative priors. In Mathematical and Scientific Machine Learning, pages 55-73. PMLR, 2020.

Francis Bach. High-dimensional analysis of double descent for linear regression with random projections. SIAM Journal on Mathematics of Data Science, 6(1):26-50, 2024.

Maria-Florina Balcan, Avrim Blum, and Santosh Vempala. Kernels as features: On kernels, margins, and low-dimensional mappings. Machine Learning, 65(1):79-94, 2006.

Afonso S Bandeira, Ahmed El Alaoui, Samuel Hopkins, Tselil Schramm, Alexander S Wein, and Ilias Zadik. The franz-parisi criterion and computational trade-offs in high dimensional statistics. Advances in Neural Information Processing Systems, 35:33831-33844, 2022.

Jean Barbier and Dmitry Panchenko. Strong replica symmetry in high-dimensional optimal bayesian inference. Communications in mathematical physics, 393(3):1199-1239, 2022.

Jean Barbier, Florent Krzakala, Nicolas Macris, Léo Miolane, and Lenka Zdeborová. Optimal errors and phase transitions in high-dimensional generalized linear models. Proceedings of the National Academy of Sciences, 116(12):5451-5460, 2019.

Mohsen Bayati and Andrea Montanari. The dynamics of message passing on dense graphs, with applications to compressed sensing. IEEE Transactions on Information Theory, 57(2):764-785, 2011.

Mikhail Belkin, Daniel Hsu, Siyuan Ma, and Soumik Mandal. Reconciling modern machine-learning practice and the classical bias-variance trade-off. Proceedings of the National Academy of Sciences, 116(32):15849-15854, 2019.

Gérard Ben Arous and Sandrine Péché. Universality of local eigenvalue statistics for some sample covariance matrices. Communications on Pure and Applied Mathematics: A Journal Issued by the Courant Institute of Mathematical Sciences, 58(10):1316-1357, 2005.

Raphael Berthier, Andrea Montanari, and Phan-Minh Nguyen. State evolution for approximate message passing with non-separable functions. Information and Inference: A Journal of the IMA, 9(1): 33-79, 2020.

Hans A Bethe. Statistical theory of superlattices. Proceedings of the Royal Society of London. Series A-Mathematical and Physical Sciences, 150(871):552-575, 1935.

Erwin Bolthausen. An iterative construction of solutions of the tap equations for the sherrington-kirkpatrick model. Communications in Mathematical Physics, 325(1):333-366, 2014.

David Bosch, Ashkan Panahi, and Babak Hassibi. Precise asymptotic analysis of deep random feature models. In The Thirty Sixth Annual Conference on Learning Theory, pages 4132-4179. PMLR, 2023a.

David Bosch, Ashkan Panahi, Ayca Ozcelikkale, and Devdatt Dubhashi. Random features model with general convex regularization: A fine grained analysis with precise asymptotic learning curves. In International Conference on Artificial Intelligence and Statistics, pages 11371-11414. PMLR, 2023b.
S.P. Boyd and L. Vandenberghe. Convex Optimization. Number pt. 1 in Berichte über verteilte messysteme. Cambridge University Press, 2004. ISBN 9780521833783. URL https://books.google.fr/books?id=mYm0bLd3fcoC.

Abdulkadir Canatar, Blake Bordelon, and Cengiz Pehlevan. Spectral bias and task-model alignment explain generalization in kernel regression and infinitely wide neural networks. Nature communications, 12(1):2914, 2021.

Andrea Caponnetto and Ernesto De Vito. Optimal rates for the regularized least-squares algorithm. Foundations of Computational Mathematics, 7:331-368, 2007.

Michael Celentano, Andrea Montanari, and Yuchen Wu. The estimation error of general first order methods. In Conference on Learning Theory, pages 1078-1141. PMLR, 2020.

Chen Cheng and Andrea Montanari. Dimension free ridge regression. arXiv preprint arXiv:2210.08571, 2022.

Tin Sum Cheng, Aurelien Lucchi, Anastasis Kratsios, and David Belius. Characterizing overfitting in kernel ridgeless regression through the eigenspectrum. arXiv preprint arXiv:2402.01297, 2024.

Lucas Clarté, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. On double-descent in uncertainty quantification in overparametrized models. In International Conference on Artificial Intelligence and Statistics, pages 7089-7125. PMLR, 2023.
P. Curie. Propriétés magnétiques des corps à diverses températures. Dissertations. Gauthier-Villars et fils, 1895. URL https://books.google.fr/books?id=QhMywOm_yNsC.

Alex Damian, Loucas Pillaud-Vivien, Jason D Lee, and Joan Bruna. The computational complexity of learning gaussian single-index models. arXiv preprint arXiv:2403.05529, 2024.

Yatin Dandi, Ludovic Stephan, Florent Krzakala, Bruno Loureiro, and Lenka Zdeborová. Universality laws for gaussian mixtures in generalized linear models. Advances in Neural Information Processing Systems, 36, 2024.

Lee H. Dicker. Ridge regression and asymptotic minimax estimation over spheres of growing dimension. Bernoulli, 22(1):1-37, 2016. doi: 10.3150/14-BEJ609. URL https://doi.org/10.3150/14-BEJ609.

Rainer Dietrich, Manfred Opper, and Haim Sompolinsky. Statistical mechanics of support vector networks. Phys. Rev. Lett., 82:2975-2978, Apr 1999. doi: 10.1103/PhysRevLett.82.2975. URL https://link.aps.org/doi/10.1103/PhysRevLett.82.2975.

Edgar Dobriban and Stefan Wager. High-dimensional asymptotics of prediction: Ridge regression and classification. The Annals of Statistics, 46(1):247-279, 2018.

David Donoho and Jared Tanner. Observed universality of phase transitions in high-dimensional geometry, with implications for modern data analysis and signal processing. Philosophical Transactions of the Royal Society A: Mathematical, Physical and Engineering Sciences, 367(1906):4273-4293, 2009.

David L Donoho, Arian Maleki, and Andrea Montanari. Message-passing algorithms for compressed sensing. Proceedings of the National Academy of Sciences, 106(45):18914-18919, 2009.

Sofiia Dubova, Yue M Lu, Benjamin McKenna, and Horng-Tzer Yau. Universality for the global spectrum of random inner-product kernel matrices in the polynomial regime. arXiv preprint arXiv:2310.18280, 2023.

Samuel Frederick Edwards and Phil W Anderson. Theory of spin glasses. Journal of Physics F: Metal Physics, 5(5):965, 1975.

László Erdős, Horng-Tzer Yau, and Jun Yin. Bulk universality for generalized wigner matrices. Probability Theory and Related Fields, 154(1):341-407, 2012.

Zhou Fan and Zhichao Wang. Spectra of the conjugate kernel and neural tangent kernel for linearwidth neural networks. Advances in neural information processing systems, 33:7710-7721, 2020.

Silvio Franz, Giorgio Parisi, Maxime Sevelev, Pierfrancesco Urbani, and Francesco Zamponi. Universality of the sat-unsat (jamming) threshold in non-convex continuous constraint satisfaction problems. SciPost Physics, 2(3):019, 2017.

Marylou Gabrié, Andre Manoel, Clément Luneau, Nicolas Macris, Florent Krzakala, Lenka Zdeborová, et al. Entropy and mutual information in models of deep neural networks. Advances in neural information processing systems, 31, 2018.

David Gamarnik. The overlap gap property: A topological barrier to optimizing over random structures. Proceedings of the National Academy of Sciences, 118(41):e2108492118, 2021.

Elizabeth Gardner and Bernard Derrida. Three unfinished works on the optimal storage capacity of networks. Journal of Physics A: Mathematical and General, 22(12):1983, 1989.

Federica Gerace, Bruno Loureiro, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. Generalisation error in learning with random features and the hidden manifold model. In International Conference on Machine Learning, pages 3452-3462. PMLR, 2020.

Federica Gerace, Florent Krzakala, Bruno Loureiro, Ludovic Stephan, and Lenka Zdeborová. Gaussian universality of perceptrons with random labels. Physical Review E, 109(3):034305, 2024.

Cédric Gerbelot and Raphaël Berthier. Graph-based approximate message passing iterations. Information and Inference: A Journal of the IMA, 12(4):2562-2628, 2023.

Sebastian Goldt, Marc Mézard, Florent Krzakala, and Lenka Zdeborová. Modeling the influence of data structure on learning in neural networks: The hidden manifold model. Physical Review X, 10 (4):041044, 2020.

Sebastian Goldt, Bruno Loureiro, Galen Reeves, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. The gaussian equivalence of generative models for learning with shallow neural networks. In Mathematical and Scientific Machine Learning, pages 426-471. PMLR, 2022.

Trevor Hastie, Andrea Montanari, Saharon Rosset, and Ryan J. Tibshirani. Surprises in high-dimensional ridgeless least squares interpolation. The Annals of Statistics, 50(2):949-986, 2022. doi: 10.1214/21-AOS2133. URL https://doi.org/10.1214/21-AOS2133.
J.A. Hertz. Introduction To The Theory Of Neural Computation. CRC Press, 1991. ISBN 9780429979293. URL https://books.google.fr/books?id=NwpQDwAAQBAJ.

Hong Hu and Yue M Lu. Universality laws for high-dimensional learning with random features. IEEE Transactions on Information Theory, 69(3):1932-1964, 2022.

Hong Hu, Yue M Lu, and Theodor Misiakiewicz. Asymptotics of random feature regression beyond the linear scaling regime. arXiv preprint arXiv:2403.08160, 2024.

Yukito Iba. The nishimori line and bayesian statistics. Journal of Physics A: Mathematical and General, 32(21):3875, 1999.

Ernst Ising. Beitrag zur theorie des ferromagnetismus. Zeitschrift für Physik, 31(1):253-258, 1925. doi: 10.1007/BF02980577. URL https://doi.org/10.1007/BF02980577.

Kurt Johansson Johansson. Universality of the local spacing distribution in certain ensembles of hermitian wigner matrices. Communications in Mathematical Physics, 215:683-705, 2001.

Yoshiyuki Kabashima. A cdma multiuser detection algorithm on the basis of belief propagation. Journal of Physics A: Mathematical and General, 36(43):11111, 2003a.

Yoshiyuki Kabashima. Propagating beliefs in spin-glass models. Journal of the Physical Society of Japan, 72(7):1645-1649, 2003b.

Yoshiyuki Kabashima and David Saad. The belief in tap. In M. Kearns, S. Solla, and D. Cohn, editors, Advances in Neural Information Processing Systems, volume 11. MIT Press, 1998a. URL https://proceedings.neurips.cc/paper_files/paper/1998/file/7949e456002b28988d38185bd30e77fd-Paper.pdf.

Yoshiyuki Kabashima and David Saad. Belief propagation vs. tap for decoding corrupted messages. Europhysics Letters, 44(5):668, 1998b.

Noureddine El Karoui. The spectrum of kernel random matrices. The Annals of Statistics, 38(1):1 - 50, 2010. doi: 10.1214/08-AOS648. URL https://doi.org/10.1214/08-AOS648.

Noureddine El Karoui. Asymptotic behavior of unregularized and ridge-regularized high-dimensional robust regression estimators: rigorous results. arXiv preprint arXiv:1311.2445, 2013.

Satish Babu Korada and Andrea Montanari. Applications of the lindeberg principle in communications and statistical learning. IEEE transactions on information theory, 57(4):2440-2450, 2011.

Anders Krogh and John Hertz. A simple weight decay can improve generalization. Advances in neural information processing systems, 4, 1991.

Anders Krogh and John A Hertz. Generalization in a linear perceptron in the presence of noise. Journal of Physics A: Mathematical and General, 25(5):1135, 1992.

Florent Krzakala, Marc Mézard, François Sausset, YF Sun, and Lenka Zdeborová. Statistical-physics-based reconstruction in compressed sensing. Physical Review X, 2(2):021005, 2012a.

Florent Krzakala, Marc Mézard, Francois Sausset, Yifan Sun, and Lenka Zdeborová. Probabilistic reconstruction in compressed sensing: algorithms, phase diagrams, and threshold achieving matrices. Journal of Statistical Mechanics: Theory and Experiment, 2012(08):P08009, 2012b.

Gen Li and Yuting Wei. A non-asymptotic distributional theory of approximate message passing for sparse and robust regression. arXiv preprint arXiv:2401.03923, 2024.

Gen Li, Wei Fan, and Yuting Wei. Approximate message passing from random initialization with applications to z 2 synchronization. Proceedings of the National Academy of Sciences, 120(31): e2302930120, 2023.

Cosme Louart, Zhenyu Liao, and Romain Couillet. A random matrix approach to neural networks. The Annals of Applied Probability, 28(2):1190-1248, 2018.

Bruno Loureiro, Cedric Gerbelot, Hugo Cui, Sebastian Goldt, Florent Krzakala, Marc Mezard, and Lenka Zdeborová. Learning curves of generic features maps for realistic datasets with a teacherstudent model. Advances in Neural Information Processing Systems, 34:18137-18151, 2021.

Yue M Lu and Horng-Tzer Yau. An equivalence principle for the spectrum of random inner-product kernel matrices with polynomial scalings. arXiv preprint arXiv:2205.06308, 2022.

Antoine Maillard, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. Phase retrieval in high dimensions: Statistical and computational phase transitions. Advances in Neural Information Processing Systems, 33:11071-11082, 2020.

Andre Manoel, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. Multi-layer generalized linear estimation. In 2017 IEEE International Symposium on Information Theory (ISIT), pages 2098-2102. IEEE, 2017.

Enzo Marinari, Giorgio Parisi, and Felix Ritort. Replica field theory for deterministic models. ii. a non-random spin glass with glassy behaviour. Journal of Physics A: Mathematical and General, 27 (23):7647, 1994.

Song Mei and Andrea Montanari. The generalization error of random features regression: Precise asymptotics and the double descent curve. Communications on Pure and Applied Mathematics, 75 (4):667-766, 2022.

Marc Mézard, Giorgio Parisi, and Miguel Angel Virasoro. Spin glass theory and beyond: An Introduction to the Replica Method and Its Applications, volume 9. World Scientific Publishing Company, 1987.

Marc Mézard, Giorgio Parisi, and Riccardo Zecchina. Analytic and algorithmic solution of random satisfiability problems. Science, 297(5582):812-815, 2002.

Theodor Misiakiewicz and Andrea Montanari. Six lectures on linearized neural networks. arXiv preprint arXiv:2308.13431, 2023.

Theodor Misiakiewicz and Basil Saeed. A non-asymptotic theory of kernel ridge regression: deterministic equivalents, test error, and gcv estimator. arXiv preprint arXiv:2403.08938, 2024.

Rémi Monasson and Riccardo Zecchina. Learning and generalization theories of large committee-machines. Modern Physics Letters B, 9(30):1887-1897, 1995.

Marco Mondelli and Andrea Montanari. Fundamental limits of weak recovery with applications to phase retrieval. In Conference On Learning Theory, pages 1445-1450. PMLR, 2018.

Andrea Montanari and Phan-Minh Nguyen. Universality of the elastic net error. In 2017 IEEE International Symposium on Information Theory (ISIT), pages 2338-2342. IEEE, 2017.

Andrea Montanari and Basil N Saeed. Universality of empirical risk minimization. In Conference on Learning Theory, pages 4310-4312. PMLR, 2022.

Hidetoshi Nishimori. Exact results and critical properties of the ising model with competing interactions. Journal of Physics C: Solid State Physics, 13(21):4071, 1980.

Ryan O'Donnell. Analysis of Boolean Functions. Cambridge University Press, 2014.
M. Opper and R. Urbanczik. Universal learning curves of support vector machines. Phys. Rev. Lett., 86:4410-4413, May 2001. doi: 10.1103/PhysRevLett.86.4410. URL https://link.aps.org/doi/10.1103/PhysRevLett.86.4410.

Ashkan Panahi and Babak Hassibi. A universal analysis of large-scale regularized least squares solutions. Advances in Neural Information Processing Systems, 30, 2017.

Giorgio Parisi and Marc Potters. Mean-field equations for spin models with orthogonal interaction matrices. Journal of Physics A: Mathematical and General, 28(18):5267, 1995.

Giorgio Parisi and Tommaso Rizzo. Universality and deviations in disordered systems. Phys. Rev. B, 81:094201, Mar 2010. doi: 10.1103/PhysRevB.81.094201. URL https://link.aps.org/doi/10.1103/PhysRevB.81.094201.

Judea Pearl. Reverend bayes on inference engines: a distributed hierarchical approach. In Proceedings of the Second AAAI Conference on Artificial Intelligence, AAAI'82, pages 133-136. AAAI Press, 1982.

Jeffrey Pennington and Pratik Worah. Nonlinear random matrix theory for deep learning. Advances in neural information processing systems, 30, 2017.

Luca Pesce, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. Subspace clustering in high-dimensions: Phase transitions \& statistical-to-computational gap. Advances in Neural Information Processing Systems, 35:27087-27099, 2022.

Luca Pesce, Florent Krzakala, Bruno Loureiro, and Ludovic Stephan. Are gaussian data all you need? the extents and limits of universality in high-dimensional generalized linear estimation. In International Conference on Machine Learning, pages 27680-27708. PMLR, 2023.

Ali Rahimi and Benjamin Recht. Random features for large-scale kernel machines. In J. Platt, D. Koller, Y. Singer, and S. Roweis, editors, Advances in Neural Information Processing Systems, volume 20. Curran Associates, Inc., 2007. URL https://proceedings.neurips.cc/paper_files/paper/2007/file/013a006f03dbc5392effeb8f18fda755-Paper.pdf.

Ali Rahimi and Benjamin Recht. Weighted sums of random kitchen sinks: Replacing minimization with randomization in learning. In D. Koller, D. Schuurmans, Y. Bengio, and L. Bottou, editors, Advances in Neural Information Processing Systems, volume 21. Curran Associates, Inc., 2008. URL https://proceedings.neurips.cc/paper_files/paper/2008/file/0efe32849d230d7f53049ddc4a4b0c60-Paper.pdf.

Sundeep Rangan. Generalized approximate message passing for estimation with random linear mixing. In 2011 IEEE International Symposium on Information Theory Proceedings, pages 2168-2172. IEEE, 2011.

Maria Refinetti, Sebastian Goldt, Florent Krzakala, and Lenka Zdeborová. Classifying high-dimensional gaussian mixtures: Where kernel methods fail and neural networks succeed. In International Conference on Machine Learning, pages 8936-8947. PMLR, 2021.

Cynthia Rush and Ramji Venkataramanan. Finite sample analysis of approximate message passing algorithms. IEEE Transactions on Information Theory, 64(11):7264-7286, 2018.

Shriram Sarvotham, Dror Baron, and Richard G Baraniuk. Compressed sensing reconstruction via belief propagation. preprint, 14, 2006.

Dominik Schröder, Hugo Cui, Daniil Dmitriev, and Bruno Loureiro. Deterministic equivalent and error universality of deep random features learning. In International Conference on Machine Learning, pages 30285-30320. PMLR, 2023.

Dominik Schröder, Daniil Dmitriev, Hugo Cui, and Bruno Loureiro. Asymptotics of learning with deep structured (random) features. arXiv preprint arXiv:2402.13999, 2024.

Henry Schwarze and John Hertz. Generalization in a large committee machine. Europhysics Letters, 20(4):375, 1992.

Ori Shental, Paul H Siegel, Jack K Wolf, Danny Bickson, and Danny Dolev. Gaussian belief propagation solver for systems of linear equations. In 2008 IEEE international symposium on information theory, pages 1863-1867. IEEE, 2008.

Jack W Silverstein and Zhi Dong Bai. On the empirical distribution of eigenvalues of a class of large dimensional random matrices. Journal of Multivariate analysis, 54(2):175-192, 1995.

Terence Tao and Van Vu. Random matrices: Universality of local eigenvalue statistics. Acta Mathematica, 206(1):127-204, 2011. doi: 10.1007/s11511-011-0061-3. URL https://doi.org/10.1007/s11511-011-0061-3.

David J Thouless, Philip W Anderson, and Robert G Palmer. Solution of'solvable model of a spin glass'. Philosophical Magazine, 35(3):593-601, 1977.

Christos Thrampoulidis, Samet Oymak, and Babak Hassibi. Regularized linear regression: A precise analysis of the estimation error. In Peter Grunwald, Elad Hazan, and Satyen Kale, editors, Proceedings of The 28th Conference on Learning Theory, volume 40 of Proceedings of Machine Learning Research, pages 1683-1709, Paris, France, 03-06 Jul 2015. PMLR. URL https://proceedings.mlr.press/v40/Thrampoulidis15.html.

Umberto M Tomasini, Antonio Sclocchi, and Matthieu Wyart. Failure and success of the spectral bias prediction for Laplace kernel ridge regression: the case of low-dimensional data. In Kamalika Chaudhuri, Stefanie Jegelka, Le Song, Csaba Szepesvari, Gang Niu, and Sivan Sabato, editors, Proceedings of the 39th International Conference on Machine Learning, volume 162 of Proceedings of Machine Learning Research, pages 21548-21583. PMLR, 17-23 Jul 2022.

Emanuele Troiani, Yatin Dandi, Leonardo Defilippis, Lenka Zdeborová, Bruno Loureiro, and Florent Krzakala. Fundamental limits of weak learnability in high-dimensional multi-index models. arXiv preprint arXiv:2405.15480, 2024.

Pierre Weiss. L'hypothèse du champ moléculaire et la propriété ferromagnétique. J. Phys. Theor. Appl., 6(1):661-690, 1907.

Denny Wu and Ji Xu. On the optimal weighted $\ell_{2}$ regularization in overparameterized linear regression. Advances in Neural Information Processing Systems, 33:10112-10123, 2020.

Lechao Xiao, Hong Hu, Theodor Misiakiewicz, Yue M Lu, and Jeffrey Pennington. Precise learning curves and higher-order scaling limits for dot product kernel regression. Journal of Statistical Mechanics: Theory and Experiment, 2023(11):114005, 2023.

Yuansheng Xiong, Chulan Kwon, and Jong-Hoon Oh. The storage capacity of a fully-connected committee machine. Advances in Neural Information Processing Systems, 10, 1997.

Ilias Zadik, Min Jae Song, Alexander S Wein, and Joan Bruna. Lattice-based methods surpass sum-of-squares in clustering. In Conference on Learning Theory, pages 1247-1248. PMLR, 2022.

Lenka Zdeborová and Florent Krzakala. Statistical physics of inference: Thresholds and algorithms. Advances in Physics, 65(5):453-552, 2016.

Tong Zhang. Learning bounds for kernel regression using effective data dimensionality. Neural computation, 17(9):2077-2098, 2005.
