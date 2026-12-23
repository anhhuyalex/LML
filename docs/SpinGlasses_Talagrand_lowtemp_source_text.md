Springer Monographs in Mathematics

\author{
Dmitry Panchenko
}

\title{
The Sherrington- Kirkpatrick Model
}

\section*{Springer Monographs in Mathematics}

Dmitry Panchenko

\title{
The Sherrington-Kirkpatrick Model
}

Dmitry Panchenko
Department of Mathematics
Texas A\&M University
College Station, TX, USA

ISSN 1439-7382
ISBN 978-1-4614-6288-0 ISBN 978-1-4614-6289-7 (eBook)
DOI 10.1007/978-1-4614-6289-7
Springer New York Heidelberg Dordrecht London
Library of Congress Control Number: 2013931655
Mathematics Subject Classification: 60K35, 82B44, 60G15, 60G55, 60G57, 60G09, 82D30
© Springer Science+Business Media New York 2013
This work is subject to copyright. All rights are reserved by the Publisher, whether the whole or part of the material is concerned, specifically the rights of translation, reprinting, reuse of illustrations, recitation, broadcasting, reproduction on microfilms or in any other physical way, and transmission or information storage and retrieval, electronic adaptation, computer software, or by similar or dissimilar methodology now known or hereafter developed. Exempted from this legal reservation are brief excerpts in connection with reviews or scholarly analysis or material supplied specifically for the purpose of being entered and executed on a computer system, for exclusive use by the purchaser of the work. Duplication of this publication or parts thereof is permitted only under the provisions of the Copyright Law of the Publisher's location, in its current version, and permission for use must always be obtained from Springer. Permissions for use may be obtained through RightsLink at the Copyright Clearance Center. Violations are liable to prosecution under the respective Copyright Law.
The use of general descriptive names, registered names, trademarks, service marks, etc. in this publication does not imply, even in the absence of a specific statement, that such names are exempt from the relevant protective laws and regulations and therefore free for general use.
While the advice and information in this book are believed to be true and accurate at the date of publication, neither the authors nor the editors nor the publisher can accept any legal responsibility for any errors or omissions that may be made. The publisher makes no warranty, express or implied, with respect to the material contained herein.

Printed on acid-free paper

Springer is part of Springer Science+Business Media (www.springer.com)

To Noa

\section*{Preface}

This book is an attempt to give, as much as possible, a self-contained presentation of some of the main ideas involved in the mathematical analysis of the Sherrington-Kirkpatrick model and closely related mixed $p$-spin models of spin glasses. Certain topics, such as the high-temperature region and phase transition, are not covered and can be found in the comprehensive manuscript of Michel Talagrand [66].

In 1975 David Sherrington and Scott Kirkpatrick introduced in [58] a model of a spin glass-a disordered magnetic alloy that exhibits unusual magnetic behavior. This model is also often interpreted as a question about a typical behavior of the optimization problem $\max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)$ for a certain function $H_{N}(\sigma)$ on the space of spin configurations $\Sigma_{N}=\{-1,+1\}^{N}$. This means that the parameters of $H_{N}(\sigma)$ are modeled as random variables and one would like to understand the asymptotic behavior of the average $\mathbb{E} \max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)$ in the thermodynamic (infinite-volume) limit, as the size of the system $N$ goes to infinity. We will see in Chap. 1 that, in order to solve this problem, it is enough to compute the limit of the free energy,
$$
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma),
$$
for each inverse temperature parameter $\beta=1 / T>0$, and the formula for this limit was proposed by Sherrington and Kirkpatrick in [58] based on the so-called replica formalism. At the same time, they observed that their replica symmetric solution exhibits "unphysical behavior" at low temperature, which means that it can only be correct at high temperature.

Several years later Giorgio Parisi proposed [51,52] another replica symmetry breaking solution within replica theory, now called the Parisi ansatz, which was consistent at any temperature $T \geq 0$ and, moreover, was in excellent agreement with computer simulations. The key feature of the celebrated Parisi ansatz was the choice of an ultrametric parametrization of the replica matrix in the computation of the free energy based on the replica approach. A rich theory emerged in the physics literature
during the subsequent interpretation of the Parisi solution in terms of some physical properties of the Gibbs measure of the model
$$
G_{N}(\sigma)=\frac{\exp \beta H_{N}(\sigma)}{\sum_{\rho \in \Sigma_{N}} \exp \beta H_{N}(\rho)} .
$$
In particular, in the work of Parisi [53], the order parameter in the ultrametric parametrization of the replica matrix was related to the distribution of the overlap $R_{1,2}=N^{-1} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{2}$ of two spin configurations $\sigma^{1}, \sigma^{2} \in \Sigma_{N}$ sampled from the Gibbs measure. The Parisi ansatz was further interpreted in terms of the geometric structure of the Gibbs measure in the work of Mézard et al. [37, 38], where it was understood, for example, that the ultrametricity of the replica matrix corresponds to the ultrametricity of the support of the Gibbs measure in the infinite-volume limit. Such reinterpretation of the Parisi solution formed a beautiful general physical theory of the model, which was described in the famous book of Mézard, Parisi, and Virasoro, "Spin Glass Theory and Beyond," [40]. In some sense, this also opened a path to a rigorous mathematical theory of the model.

Around the same time, motivated by the developments in the SK model, Bernard Derrida proposed two simplified models of spin glasses-the random energy model, REM, in [16, 17], and the generalized random energy model, GREM, in [18, 19]. The REM can be viewed as a formal limit of the family of the so-called pure $p$-spin models, in which the SK model corresponds to $p=2$, and its Hamiltonian $H_{N}(\sigma)$ is given by an i.i.d. sequence of Gaussian random variables with variance $N$ indexed by $\sigma \in \Sigma_{N}$, which is a rather classical object. The GREM combines several random energy models in a hierarchical way with the ultrametric structure built into the model from the beginning. Even though these simplified models do not shed light on the Parisi ansatz in the SK model directly, the structure of the Gibbs measures in these models was predicted to be, in some sense, identical to that of the SK model in the infinite-volume limit. For example, Derrida and Toulouse showed in [20] that the Gibbs weights in the REM have the same distribution in the thermodynamic limit as the Gibbs weights of the pure states (clusters of spin configurations) in the SK model; this latter distribution was computed earlier in [37] using the replica method. Independently, Mézard et al. [39] illustrated the connection between the REM and the SK model from a different point of view and, finally, de Dominicis and Hilhorst [15] demonstrated a similar connection between the Gibbs measure of the GREM and the global structure of the Gibbs measure in the SK model predicted by the Parisi ansatz.

The realization that the structure of the Gibbs measure in the SK model predicted by the Parisi replica theory coincides with the structure of the Gibbs measure in the GREM, which is much simpler than the SK model, turned out to be a very important step toward a deeper understanding of the Parisi ansatz. In particular, motivated by this connection with the SK model, in his seminal paper [56], David Ruelle gave an alternative explicit description of the Gibbs measure in the GREM in the thermodynamic limit in terms of a certain family of Poisson processes. As a result, one could now study the properties of these measures, nowadays called
the Ruelle probability cascades, using the entire arsenal of the theory of Poisson processes. Some of these properties were already described in the original paper of Ruelle [56], while other important properties, which express certain invariance features of these measures, were discovered later by Erwin Bolthausen and Alain-Sol Sznitman in [10]. We will study the Ruelle probability cascades, including their invariance properties, in Chap. 2.

Another breakthrough in the mathematical analysis of the SK model came at the end of the nineties with the discovery of the two so-called stability properties of the Gibbs measure in the SK model in the work of Stefano Ghirlanda and Francesco Guerra [25] and Michael Aizenman and Pierluigi Contucci [1]. It was clear that these stability properties, known as the Ghirlanda-Guerra identities and the Aizenman-Contucci stochastic stability, impose very strong constraints on the structure of the Gibbs measure, but the question was whether they lead all the way to the Ruelle probability cascades. The Aizenman-Contucci stochastic stability is identical to one part of the Bolthausen-Sznitman invariance property for the Ruelle probability cascades. The fact that the Ghirlanda-Guerra identities also hold for the Ruelle probability cascades was first proved by Michel Talagrand in [62] in the case corresponding to the REM and, soon after, by Anton Bovier and Irina Kurkova [11] in the general case corresponding to the GREM. This means that both the Aizenman-Contucci stochastic stability and the Ghirlanda-Guerra identities, which were discovered in the setting of the SK model, also appear in the setting of the Ruelle probability cascades, suggesting some connection between the two.

The first partial answer to the above question was given in an influential work of Louis-Pierre Arguin and Michael Aizenman [5] who proved that, under a technical assumption that the overlap takes finitely many values in the thermodynamic limit, the Aizenman-Contucci stochastic stability implies the ultrametricity predicted by the Parisi ansatz. Soon after, it was shown in [43] that, under the same technical assumption, the Ghirlanda-Guerra identities also imply ultrametricity (an elementary proof can be found in [47]). Another approach was proposed by Talagrand in [65]. However, since at low temperature the overlap does not necessarily take finitely many values in the thermodynamic limit, all these results were not directly applicable to the SK model. Nevertheless, they strongly suggested that the stability properties can explain the Parisi ansatz and, indeed, the fact that the Ghirlanda-Guerra identities imply ultrametricity in general, without any technical assumptions, was proved in [50]. This means that the Ghirlanda-Guerra identities characterize the Ruelle probability cascades, which confirms the prediction of the physicists that the Gibbs measure in the SK model coincides with (or can be approximated by) the Ruelle probability cascades.

Even though the proof of this result, which will be given at the end of Chap. 2, is based only on the Ghirlanda-Guerra identities, it is important to mention that the Aizenman-Contucci stochastic stability played an important role in the discovery. It started with an observation made by Talagrand in 2007 (private communication, see also [66]) who noticed that in the setting of the Ruelle probability cascades the Ghirlanda-Guerra identities are contained in the Bolthausen-Sznitman invariance.

Talagrand's observation was reversed in [49] where the Ghirlanda-Guerra identities were combined with the Aizenman-Contucci stochastic stability and expressed as one unified stability property for the Gibbs measure in the SK model, which is the exact analogue of the Bolthausen-Sznitman invariance property in the setting of the Ruelle probability cascades. From this unified stability property one can derive a new invariance property that will appear in Sect. 2.5, where it will be used to prove the ultrametricity of the Gibbs measure in the SK model predicted by the Parisi ansatz. However, this new invariance property can be obtained much more easily as a direct consequence of the Ghirlanda-Guerra identities, which means that the Ghirlanda-Guerra identities alone explain the Parisi ansatz in the SK model and, for this reason, the Aizenman-Contucci stochastic stability will not be discussed in the book, even though behind the scenes it played a very important role. In some sense, this is good news because the Aizenman-Contucci stability is a more subtle property to work with than the Ghirlanda-Guerra identities, especially in the infinite-volume limit.

Once the structure of the Gibbs measure is understood, we will be in a position to prove the celebrated Parisi formula for the free energy. This will be the main focus of Chap. 3. The proof is based on two key results in the mathematical theory of the SK model-the replica symmetry breaking interpolation bound of Guerra [27] and the cavity computation scheme of Aizenman et al. [2]. The main idea of Guerra [27] can be viewed as a very clever interpolation between the SK model and the Ruelle probability cascades, which implies, due to monotonicity, that the Parisi formula is, in fact, an upper bound on the free energy of the SK model. Following this breakthrough discovery of Guerra, Talagrand proved in his famous tour-deforce paper [64] that the Parisi formula, indeed, gives the free energy in the SK model in the thermodynamic limit. Talagrand's ingenious proof finds a way around the Parisi ansatz for the Gibbs measure, but it is quite complicated. In Chap. 3 we will describe a much more direct approach to the matching lower bound based on the Aizenman-Sims-Starr cavity computation and the fact that the Gibbs measure can be approximated by the Ruelle probability cascades. Another advantage of this approach is that it yields the Parisi formula for all mixed $p$-spin models, while Talagrand's proof worked only for mixed $p$-spin models for even $p \geq 2$. For simplicity of notation, we only consider models without the external field, but all the results hold with obvious modifications in the presence of the external field.

In Chap. 4, we will study the Gibbs measure in the mixed $p$-spin models in more detail and describe the joint distribution of all spins in terms of the Ruelle probability cascades. This chapter is motivated by a different family of mean-field spin glass models that includes the random $K$-sat and diluted $p$-spin models, for which the main predictions of the physicists remain open and, since we can prove these predictions (in a certain sense) in the setting of the mixed $p$-spin models, we use it as an illustration of what is expected in these other models.

I would to thank Michel Talagrand for valuable advice and Alessandra Cipriani and Tim Austin for a number of useful questions, remarks, and suggestions.

\section*{Contents}
1 The Free Energy and Gibbs Measure ..... 1
1.1 The Sherrington-Kirkpatrick Model ..... 1
1.2 Miscellaneous Gaussian Techniques ..... 5
1.3 The Asymptotic Gibbs Measures ..... 15
1.4 The Aldous-Hoover Representation ..... 22
1.5 The Dovbysh-Sudakov Representation ..... 28
2 The Ruelle Probability Cascades ..... 33
2.1 Overview of Poisson Processes ..... 33
2.2 The Poisson-Dirichlet Processes ..... 39
2.3 The Ruelle Probability Cascades ..... 48
2.4 A Characterization by Invariance ..... 62
2.5 Invariance and Ultrametricity ..... 69
3 The Parisi Formula ..... 79
3.1 Overview of the Parisi Formula ..... 79
3.2 The Ghirlanda-Guerra Identities ..... 83
3.3 The Talagrand Positivity Principle ..... 89
3.4 The Guerra RSB Interpolation ..... 91
3.5 The Aizenman-Sims-Starr Scheme ..... 94
3.6 Proof of the Parisi Formula ..... 98
3.7 Generic Mixed $\boldsymbol{p}$-Spin Models ..... 103
3.8 Universality in the Disorder ..... 113
4 Toward a Generalized Parisi Ansatz ..... 117
4.1 Asymptotic Spin Distributions ..... 117
4.2 Regularizing Perturbations ..... 120
4.3 Invariance via Cavity Method ..... 125
4.4 Structure of Spin Distributions ..... 129
Appendix ..... 137
A. 1 The Aldous-Hoover Representation II ..... 137
Bibliography ..... 149
Notes and Comments ..... 149
References ..... 151
Index ..... 155

\section*{Chapter 1}

\section*{The Free Energy and Gibbs Measure}

In Sect. 1.1, we will introduce the Sherrington-Kirkpatrick model and a family of closely related mixed $p$-spin models and give some motivation for the problem of computing the free energy in these models. A solution of this problem in Chap. 3 will be based on a description of the structure of the Gibbs measure in the thermodynamic limit and in this chapter we will outline several connections between the free energy and Gibbs measure. At the same time, we will introduce various ideas and techniques, such as the Gaussian integration by parts, Gaussian interpolation, and Gaussian concentration, that will play essential roles in the key results of this chapter and throughout the book. In the last section, we will prove the Dovbysh-Sudakov representation for Gram-de Finetti arrays, which will allow us to define a certain analogue of the Gibbs measure in the thermodynamic limit. As a first step, we will prove the Aldous-Hoover representation for exchangeable and weakly exchangeable arrays. In Sect. 1.4, we will give a classic probabilistic proof of this result for weakly exchangeable arrays and, for a change, in the Appendix we will prove the representation for exchangeable arrays using a different approach, based on more recent ideas of Lovász and Szegedy in the framework of limits of dense graph sequences. We will describe another application of the Aldous-Hoover representations for exchangeable arrays in Chap. 4.

\subsection*{1.1 The Sherrington-Kirkpatrick Model}

The Sherrington-Kirkpatrick model originated in physics and was introduced in 1975 as a model for a spin glass-a disordered magnetic alloy that exhibits unusual magnetic behavior. However, even in the physics literature, it is often motivated as a pure optimization problem. We will continue this tradition and consider the following scenario, called the Dean's problem. Suppose we have a group of $N$ people indexed by the elements of $\{1, \ldots, N\}$ and a collection of parameters $g_{i j}$ for $1 \leq i<j \leq N$, called the interaction parameters, which describe how much people $i$
and $j$ like or dislike each other. Naturally, a positive parameter means that they like each other and a negative parameter means that they dislike each other. However unrealistic it may seem, we will assume that the feeling is mutual. We will consider different ways to divide a group into two subgroups and it will be convenient to describe them using vectors of ±1 labels with the agreement that people with the same label belong to the same group. Therefore, vectors
$$
\sigma=\left(\sigma_{1}, \ldots, \sigma_{N}\right) \in \Sigma_{N}=\{-1,+1\}^{N}
$$
describe $2^{N}$ possible such partitions. For a given configuration $\sigma$, let us write $i \sim j$ whenever $\sigma_{i} \sigma_{j}=1$ or, in other words, if $i$ and $j$ belong to the same subgroup, and consider the following comfort function:
$$
\begin{equation*}
c(\sigma)=\sum_{i<j} g_{i j} \sigma_{i} \sigma_{j}=\sum_{i \sim j} g_{i j}-\sum_{i \nsim j} g_{i j} . \tag{1.1}
\end{equation*}
$$
The Dean's problem is then to maximize this function over all configurations $\sigma$ in $\Sigma_{N}$. The interpretation of this objective is clear, since maximizing the comfort function means that we would like to keep positive interactions as much as possible within the same groups and separate negative interactions into different groups. It would be interesting to try to understand how this maximum behaves in a typical situation and one natural way to give this question some meaning is to model the interaction parameters $\left(g_{i j}\right)$ as random variables. The simplest choice is to let the interactions be independent among pairs and have the standard Gaussian distribution (we will see in Sect. 3.8 that, in some sense, the choice of the distribution is not really important). This is one common way to introduce the Sherrington-Kirkpatrick (SK) model.

As a formal definition, we will consider a Gaussian process indexed by $\sigma \in \Sigma_{N}$,
$$
\begin{equation*}
H_{N}(\sigma)=\frac{1}{\sqrt{N}} \sum_{i, j=1}^{N} g_{i j} \sigma_{i} \sigma_{j}, \tag{1.2}
\end{equation*}
$$
where the random variables $g_{i j}$ for $1 \leq i, j \leq N$ are i.i.d. standard Gaussian. This process is called the Hamiltonian of the SK model and our goal is to study its maximum $\max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)$ as the size of the system $N$ goes to infinity or, as the physicists would say, in the thermodynamic limit. Notice that, compared with the comfort function above, the Hamiltonian includes $N^{2}$ terms indexed by all vectors $(i, j)$. From a mathematical point of view this will make no difference whatsoever, but from the point of view of notation this choice will be more convenient. The normalization by $\sqrt{N}$ is, in some sense, also done for convenience of notation. With this normalization, the covariance of the Gaussian process can be written as
$$
\begin{equation*}
\mathbb{E} H_{N}\left(\sigma^{1}\right) H_{N}\left(\sigma^{2}\right)=\frac{1}{N} \sum_{i, j=1}^{N} \sigma_{i}^{1} \sigma_{j}^{1} \sigma_{i}^{2} \sigma_{j}^{2}=N\left(\frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{2}\right)^{2}=N R_{1,2}^{2} \tag{1.3}
\end{equation*}
$$
where the normalized scalar product
$$
\begin{equation*}
R_{1,2}=\frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{2} \tag{1.4}
\end{equation*}
$$
is called the overlap of two configurations $\sigma^{1}, \sigma^{2} \in \Sigma_{N}$. The fact that the covariance of the Gaussian process (1.2) is a function of the scalar product, or overlap, between points in $\Sigma_{N}$ will have very important consequences and one could say that this property is what makes the SK model so special. For example, this means that the distribution of the maximum $\max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)$ would not be affected if we replaced the index set $\Sigma_{N}$ by its image under any orthogonal transformation on $\mathbb{R}^{N}$, since the scalar products and the covariance would be left unchanged. The consequences of this will gradually become clear.

Going back to the maximum of $H_{N}(\sigma)$, one would expect it to be of order $N$, on average, since this is what happens in the case of $2^{N}$ independent Gaussian random variables with variance of order $N$, as in Eq. (1.3). However, we are not just interested in the order of the maximum, but in the precise asymptotics
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E} \max _{\sigma \in \Sigma_{N}} H_{N}(\sigma) . \tag{1.5}
\end{equation*}
$$
One standard approach to this random optimization problem is to think of it as the zero-temperature case of a general family of problems at positive temperature and, instead of dealing with the maximum in Eq. (1.5) directly, first to try to compute its "smooth approximation"
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N \beta} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma) \tag{1.6}
\end{equation*}
$$
for every inverse temperature parameter $\beta>0$. To connect these two quantities, let us write
$$
\begin{align*}
\frac{1}{N} \mathbb{E} \max _{\sigma \in \Sigma_{N}} H_{N}(\sigma) & \leq \frac{1}{N \beta} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma) \\
& \leq \frac{\log 2}{\beta}+\frac{1}{N} \mathbb{E} \max _{\sigma \in \Sigma_{N}} H_{N}(\sigma), \tag{1.7}
\end{align*}
$$
where the lower bound follows by keeping only the largest term in the sum inside the logarithm and the upper bound follows by replacing each term by the largest one. This shows that Eqs. (1.5) and (1.6) differ by at most $\beta^{-1} \log 2$ and Eq. (1.6) approximates Eq. (1.5) when the inverse temperature parameter $\beta$ goes to infinity. Let us denote
$$
\begin{equation*}
F_{N}(\beta)=\frac{1}{N} \mathbb{E} \log Z_{N}(\beta), \tag{1.8}
\end{equation*}
$$
where $Z_{N}(\beta)$ is defined by
$$
\begin{equation*}
Z_{N}(\beta)=\sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma) . \tag{1.9}
\end{equation*}
$$

The quantity $Z_{N}(\beta)$ is called the partition function and $F_{N}(\beta)$ is called the free energy of the model. We will prove in the next section that the limit
$$
F(\beta)=\lim _{N \rightarrow \infty} F_{N}(\beta)
$$
exists, which means that Eq. (1.6) is equal to $\beta^{-1} F(\beta)$. It is easy to see, by Hölder's inequality, that
$$
\beta^{-1}\left(F_{N}(\beta)-\log 2\right)=\frac{1}{N \beta} \mathbb{E} \log \frac{1}{2^{N}} \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma)
$$
is increasing in $\beta$ and, therefore, so is $\beta^{-1}(F(\beta)-\log 2)$, which implies that the limit $\lim _{\beta \rightarrow \infty} \beta^{-1} F(\beta)$ exists. It then follows from Eq. (1.7) that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E} \max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)=\lim _{\beta \rightarrow \infty} \frac{F(\beta)}{\beta} . \tag{1.10}
\end{equation*}
$$
The problem of computing Eq. (1.5) was reduced to the problem of computing the limit $F(\beta)$ of the free energy $F_{N}(\beta)$ at every positive temperature. The formula for $F(\beta)$ was discovered by the physicist Giorgio Parisi in 1979 and a proof of the Parisi formula will be one of the main results presented in this book.

In statistical mechanics, the notion of the free energy $F_{N}(\beta)$ is closely related to another notion-the Gibbs measure of the model-which is a random probability measure on $\Sigma_{N}$ defined by
$$
\begin{equation*}
G_{N}(\sigma)=\frac{\exp \beta H_{N}(\sigma)}{Z_{N}(\beta)} . \tag{1.11}
\end{equation*}
$$
The problem of computing the free energy in the thermodynamic limit turns out to be closely related to the problem of understanding the asymptotic structure of the Gibbs measure $G_{N}$, in a certain sense. On a purely intuitive level, it is clear that the Gibbs measure Eq. (1.11) assigns more weight to the configurations $\sigma$ corresponding to the larger values of the Hamiltonian $H_{N}(\sigma)$ and, when the inverse temperature parameter $\beta$ goes to infinity, in the limit, $G_{N}$ concentrates on the optimal configurations corresponding to the maximum $\max _{\sigma \in \Sigma_{N}} H_{N}(\sigma)$. Therefore, a set where $G_{N}$ carries most of its weight, in some sense, corresponds to a set where $H_{N}$ takes large values and understanding the structure of this set can be helpful in the computation of the limit in Eq. (1.5), or the limit of the free energy $F_{N}(\beta)$. This is another way to see that the model at small but positive temperature can be viewed as an approximation of the model at zero temperature, the original optimization problem. In the remainder of the chapter, we will try to explain this connection between the free energy and Gibbs measure from several different points of view, while at the same time introducing various techniques that will be used throughout the book.

Besides the classical Sherrington-Kirkpatrick model, we will also consider its generalization, the so-called mixed $p$-spin model, corresponding to the Hamiltonian
$$
\begin{equation*}
H_{N}(\sigma)=\sum_{p \geq 1} \beta_{p} H_{N, p}(\sigma), \tag{1.12}
\end{equation*}
$$
given by a linear combination of pure $p$-spin Hamiltonians
$$
\begin{equation*}
H_{N, p}(\sigma)=\frac{1}{N^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1} \ldots i_{p}} \sigma_{i_{1}} \cdots \sigma_{i_{p}}, \tag{1.13}
\end{equation*}
$$
where $\left(g_{i_{1} \ldots i_{p}}\right)$ are standard Gaussian random variables independent for all $p \geq 1$ and all $\left(i_{1}, \ldots, i_{p}\right)$. We will assume that the coefficients $\left(\beta_{p}\right)$ decrease fast enough, for example, $\Sigma_{p \geq 1} 2^{p} \beta_{p}^{2}<\infty$, to ensure that the process is well defined when the sum includes infinitely many terms. The covariance of the Gaussian process $H_{N}(\sigma)$ can be computed similarly to Eq. (1.3) and is given by
$$
\begin{equation*}
\mathbb{E} H_{N}\left(\sigma^{1}\right) H_{N}\left(\sigma^{2}\right)=N \xi\left(R_{1,2}\right), \tag{1.14}
\end{equation*}
$$
where
$$
\begin{equation*}
\xi(x)=\sum_{p \geq 1} \beta_{p}^{2} x^{p} . \tag{1.15}
\end{equation*}
$$
As in the Sherrington-Kirkpatrick model, the covariance is a function of the overlap Eq. (1.4). In the mixed $p$-spin models, we will define the free energy by
$$
\begin{equation*}
F_{N}=\frac{1}{N} \mathbb{E} \log Z_{N}, \tag{1.16}
\end{equation*}
$$
where the partition function
$$
\begin{equation*}
Z_{N}=\sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma), \tag{1.17}
\end{equation*}
$$
and will not explicitly write the inverse temperature parameter $\beta$ as in Eq. (1.8), since it can be included in the sequence $\left(\beta_{p}\right)$. Compared to the original SK model (1.2), no new ideas will be required to deal with the mixed $p$-spin model (1.12) which only includes terms for even $p \geq 2$ and $p=1$. The case when terms for odd $p \geq 3$ are present will sometimes require extra attention, but in the end all the results will hold for all mixed $p$-spin models. In fact, we will see that some results will be even stronger when parameters $\beta_{p} \neq 0$ for all or sufficiently many $p \geq 1$.

\subsection*{1.2 Miscellaneous Gaussian Techniques}

In this section, we will describe several Gaussian techniques, such as the Gaussian integration by parts, interpolation, and concentration, which will be used many times throughout the book. We will begin with the Gaussian integration by parts. Let $g$ be a centered Gaussian random variable with variance $v^{2}$ and let us denote the density function of its distribution by
$$
\begin{equation*}
\varphi_{v}(x)=\frac{1}{\sqrt{2 \pi} v} \exp \left(-\frac{x^{2}}{2 v^{2}}\right) . \tag{1.18}
\end{equation*}
$$

Since $x \varphi_{v}(x)=-v^{2} \varphi_{v}^{\prime}(x)$, given a continuously differentiable function $F: \mathbb{R} \rightarrow \mathbb{R}$, we can formally integrate by parts,
$$
\begin{aligned}
\mathbb{E} g F(g) & =\int x F(x) \varphi_{v}(x) d x=-\left.v^{2} F(x) \varphi_{v}(x)\right|_{-\infty} ^{+\infty}+v^{2} \int F^{\prime}(x) \varphi_{v}(x) d x \\
& =v^{2} \int F^{\prime}(x) \varphi_{v}(x) d x=v^{2} \mathbb{E} F^{\prime}(g),
\end{aligned}
$$
if the limits $\lim _{x \rightarrow \pm \infty} F(x) \varphi_{\nu}(x)=0$ and the expectations on both sides are finite. Therefore,
$$
\begin{equation*}
\mathbb{E} g F(g)=\mathbb{E} g^{2} \mathbb{E} F^{\prime}(g) . \tag{1.19}
\end{equation*}
$$
This computation can be generalized to Gaussian vectors. Let $g=\left(g_{l}\right)_{1 \leq l \leq n}$ be a vector of jointly Gaussian random variables and, given a continuously differentiable function
$$
F=F\left(\left(x_{l}\right)_{1 \leq l \leq n}\right): \mathbb{R}^{n} \rightarrow \mathbb{R}
$$
that satisfies some mild growth conditions, let us show how one can integrate $\mathbb{E} g_{1} F(g)$ by parts. If $v^{2}=\mathbb{E} g_{1}^{2}$ then the Gaussian vector $g^{\prime}=\left(g_{l}^{\prime}\right)_{1 \leq l \leq n}$ defined by
$$
\begin{equation*}
g_{l}^{\prime}=g_{l}-\lambda_{l} g_{1} \text { where } \lambda_{l}=v^{-2} \mathbb{E} g_{1} g_{l}, \tag{1.20}
\end{equation*}
$$
is independent of $g_{1}$, since $\mathbb{E} g_{1} g_{l}^{\prime}=\mathbb{E} g_{1} g_{l}-\lambda_{l} v^{2}=0$. If we denote $\lambda=\left(\lambda_{l}\right)_{1 \leq l \leq n}$ then we can write $g=g^{\prime}+g_{1} \lambda$. If $\mathbb{E}_{1}$ denotes the expectation in $g_{1}$ only then using Eq. (1.19) conditionally on $g^{\prime}$ implies that
$$
\begin{equation*}
\mathbb{E}_{1} g_{1} F(g)=\mathbb{E}_{1} g_{1} F\left(g^{\prime}+g_{1} \lambda\right)=\left.v^{2} \mathbb{E}_{1} \frac{\partial F}{\partial x}\left(g^{\prime}+x \lambda\right)\right|_{x=g_{1}} \tag{1.21}
\end{equation*}
$$
if the limits $\lim _{x \rightarrow \pm \infty} F\left(g^{\prime}+x \lambda\right) \varphi_{\nu}(x)=0$ and both sides are finite for all $g^{\prime}$, which can be ensured by some mild growth conditions on $F$ and its partial derivatives. If we assume that
$$
\begin{equation*}
g_{1} F\left(g^{\prime}+g_{1} \lambda\right) \text { and }\left.\frac{\partial F}{\partial x}\left(g^{\prime}+x \lambda\right)\right|_{x=g_{1}} \tag{1.22}
\end{equation*}
$$
are absolutely integrable then, integrating Eq. (1.21) in $g^{\prime}$, by Fubini's theorem,
$$
\begin{equation*}
\mathbb{E} g_{1} F(g)=\left.v^{2} \mathbb{E} \frac{\partial F}{\partial x}\left(g^{\prime}+x \lambda\right)\right|_{x=g_{1}} . \tag{1.23}
\end{equation*}
$$
Finally, if we compute the derivative,
$$
\begin{equation*}
\left.\frac{\partial F}{\partial x}\left(g^{\prime}+x \lambda\right)\right|_{x=g_{1}}=\left.\sum_{l \leq n} \lambda_{l} \frac{\partial F}{\partial x_{l}}\left(g^{\prime}+x \lambda\right)\right|_{x=g_{1}}=\sum_{l \leq n} \lambda_{l} \frac{\partial F}{\partial x_{l}}(g), \tag{1.24}
\end{equation*}
$$
the Eq. (1.23) can be rewritten as
$$
\begin{equation*}
\mathbb{E} g_{1} F(g)=\sum_{l \leq n} \mathbb{E}\left(g_{1} g_{l}\right) \mathbb{E} \frac{\partial F}{\partial x_{l}}(g) . \tag{1.25}
\end{equation*}
$$

The conditions that were used in the derivation of this formula can usually be easily verified in applications. We will encounter two types of examples, when the function $F=F\left(\left(x_{l}\right)_{1 \leq l \leq n}\right)$ and all its partial derivatives are bounded, or, when they grow at most exponentially fast in the Euclidean norm of the vector $\left(x_{l}\right)$. In both cases, all the conditions in the proof of Eq. (1.25) are, obviously, satisfied. For example, the most common application of the Gaussian integration by parts formula (1.25) will be of the following type. Suppose that we have two jointly Gaussian vectors $(x(\sigma))$ and $(y(\sigma))$ indexed by some finite set of indices $\sigma \in \Sigma$. Let $G$ be a measure on $\Sigma$ and let us define a new (random) measure on $\Sigma$ by the change of density
$$
\begin{equation*}
G^{\prime}(\sigma)=\frac{\exp y(\sigma)}{Z} G(\sigma) \text { where } Z=\sum_{\sigma \in \Sigma} \exp (y(\sigma)) G(\sigma) . \tag{1.26}
\end{equation*}
$$
Let us denote by $\langle\cdot\rangle$ the average with respect to the product measure $G^{\prime \otimes \infty}$, which means that for any $n \geq 1$ and any function $f=f\left(\sigma^{1}, \ldots, \sigma^{n}\right)$,
$$
\begin{equation*}
\langle f\rangle=\sum_{\sigma^{1}, \ldots, \sigma^{n} \in \Sigma} f\left(\sigma^{1}, \ldots, \sigma^{n}\right) G^{\prime}\left(\sigma^{1}\right) \cdots G^{\prime}\left(\sigma^{n}\right) . \tag{1.27}
\end{equation*}
$$
The following is a consequence of the Gaussian integration by parts formula in Eq. (1.25).

Lemma 1.1. If we denote $C\left(\sigma^{1}, \sigma^{2}\right)=\mathbb{E} x\left(\sigma^{1}\right) y\left(\sigma^{2}\right)$ then
$$
\begin{equation*}
\mathbb{E}\langle x(\sigma)\rangle=\mathbb{E}\left\langle C\left(\sigma^{1}, \sigma^{1}\right)-C\left(\sigma^{1}, \sigma^{2}\right)\right\rangle . \tag{1.28}
\end{equation*}
$$
Proof. Let us consider one term in the sum
$$
\mathbb{E}\langle x(\sigma)\rangle=\mathbb{E} \sum_{\sigma^{1} \in \Sigma} x\left(\sigma^{1}\right) G^{\prime}\left(\sigma^{1}\right) .
$$
Let us view the function
$$
F=G^{\prime}\left(\sigma^{1}\right)=\frac{\exp y\left(\sigma^{1}\right)}{Z} G\left(\sigma^{1}\right)
$$
as a function of $y\left(\sigma^{1}\right)$ and $\left(y\left(\sigma^{2}\right)\right)_{\sigma^{2} \in \Sigma}$, which means that we view a copy of $y\left(\sigma^{1}\right)$ that appears in the denominator $Z$ as a separate variable. Notice that
$$
\frac{\partial F}{\partial y\left(\sigma^{1}\right)}=G^{\prime}\left(\sigma^{1}\right), \frac{\partial F}{\partial y\left(\sigma^{2}\right)}=-G^{\prime}\left(\sigma^{1}\right) G^{\prime}\left(\sigma^{2}\right),
$$
and, since each factor $G^{\prime}(\sigma) \in[0,1]$, the function $F$ and all its derivatives are bounded and, therefore, all the conditions in the proof of the Gaussian integration by parts formula (1.25) are satisfied. Then, Eq. (1.25) implies that
$$
\mathbb{E} x\left(\sigma^{1}\right) G^{\prime}\left(\sigma^{1}\right)=C\left(\sigma^{1}, \sigma^{1}\right) \mathbb{E} G^{\prime}\left(\sigma^{1}\right)-\sum_{\sigma^{2} \in \Sigma} C\left(\sigma^{1}, \sigma^{2}\right) \mathbb{E} G^{\prime}\left(\sigma^{1}\right) G^{\prime}\left(\sigma^{2}\right) .
$$
If we now sum this equality over $\sigma^{1} \in \Sigma$, we get Eq. (1.28). \(\square\)

Exercise 1.1. Given a function $\Phi=\Phi\left(\sigma^{1}, \ldots, \sigma^{n}\right)$, show that
$$
\begin{equation*}
\mathbb{E}\left\langle\Phi x\left(\sigma^{1}\right)\right\rangle=\mathbb{E}\left\langle\Phi\left(\sum_{l=1}^{n} C\left(\sigma^{1}, \sigma^{l}\right)-n C\left(\sigma^{1}, \sigma^{n+1}\right)\right)\right\rangle, \tag{1.29}
\end{equation*}
$$
using a similar computation as in the proof of Lemma 1.1.
The formula (1.29) can also be used in the case when the measure $G$ is random and independent of the Gaussian processes $(x(\sigma))$ and $(y(\sigma))$, by applying it conditionally on $G$. Moreover, by approximation, it can be easily extended to the case of a finite measure $G$ on a countably infinite set $\Sigma$, under the condition that $\Phi$ is bounded and all the variances
$$
\begin{equation*}
\mathbb{E} x(\sigma)^{2}, \mathbb{E} y(\sigma)^{2} \leq a \tag{1.30}
\end{equation*}
$$
are uniformly bounded over $\sigma \in \Sigma$. Notice that under this condition $Z<\infty$ and the measure $G^{\prime}$ in Eq. (1.26) is well defined, since, by Fubini's theorem,
$$
\mathbb{E} \sum_{\sigma \in \Sigma} \exp (y(\sigma)) G(\sigma) \leq e^{a / 2} G(\Sigma)<\infty .
$$
Under these additional assumptions, we have the following.
Lemma 1.2. If $G$ is a finite measure on a countably infinite set $\Sigma, \Phi$ is a bounded function of $\sigma^{1}, \ldots, \sigma^{n}$ and Eq. (1.30) holds then Eq. (1.29) still holds.

Proof. Let $G_{m}$ be the restriction of the measure $G$ to the set of points $A_{m} \subseteq \Sigma$ corresponding to the largest $m$ weights of $G$. Then, the formula (1.29) holds for the measure $G_{m}$ and elementary estimates can be used to show that, taking a limit and using the condition (1.30), the same formula holds for the measure $G$. Let us write down the details for completeness. Similarly to Eq. (1.26), let us define for $\sigma \in A_{m}$,
$$
\begin{equation*}
G_{m}^{\prime}(\sigma)=\frac{\exp y(\sigma)}{Z_{m}} G(\sigma) \text { where } Z_{m}=\sum_{\sigma \in A_{m}} \exp (y(\sigma)) G(\sigma) . \tag{1.31}
\end{equation*}
$$
Let $\langle\cdot\rangle_{m}$ denote the average with respect to the product measure $G_{m}^{\prime \otimes \infty}$, as in Eq. (1.27), and let us compare the left-hand side of Eq. (1.29) for these two measures,
$$
\begin{equation*}
\left|\mathbb{E}\left\langle\Phi x\left(\sigma^{1}\right)\right\rangle-\mathbb{E}\left\langle\Phi x\left(\sigma^{1}\right)\right\rangle_{m}\right|=\left|\mathbb{E} Z^{-n} Y-\mathbb{E} Z_{m}^{-n} Y_{m}\right|, \tag{1.32}
\end{equation*}
$$
where we denoted
$$
Y=\sum_{\sigma^{1}, \ldots, \sigma^{n} \in \Sigma} \Phi\left(\sigma^{1}, \ldots, \sigma^{n}\right) x\left(\sigma^{1}\right) \prod_{l \leq n} \exp \left(y\left(\sigma^{l}\right)\right) G\left(\sigma^{l}\right)
$$
and
$$
Y_{m}=\sum_{\sigma^{1}, \ldots, \sigma^{n} \in A_{m}} \Phi\left(\sigma^{1}, \ldots, \sigma^{n}\right) x\left(\sigma^{1}\right) \prod_{l \leq n} \exp \left(y\left(\sigma^{l}\right)\right) G\left(\sigma^{l}\right) .
$$

First of all, by Eq. (1.30) and Fubini's theorem,
$$
\begin{equation*}
\mathbb{E}\left|Z-Z_{m}\right|=\mathbb{E} \sum_{\sigma \in A_{m}^{c}} \exp (y(\sigma)) G(\sigma) \leq e^{a / 2} G\left(A_{m}^{c}\right) . \tag{1.33}
\end{equation*}
$$
To control $\mathbb{E}\left|Y-Y_{m}\right|$, let us notice that, by Eq. (1.30) and Hölder's inequality,
$$
\begin{equation*}
\mathbb{E}\left|\Phi\left(\sigma^{1}, \ldots, \sigma^{n}\right) x\left(\sigma^{1}\right) \prod_{l \leq n} \exp y\left(\sigma^{l}\right)\right| \leq L(n, a)\|\Phi\|_{\infty}, \tag{1.34}
\end{equation*}
$$
for some constant $L(n, a)$ that depends on $n$ and $a$ only and, using that
$$
G\left(\left\{\text { at least one } \sigma^{1}, \ldots, \sigma^{n} \in A_{m}^{c}\right\}\right) \leq n G\left(A_{m}^{c}\right),
$$
we obtain the following bound:
$$
\begin{equation*}
\mathbb{E}\left|Y-Y_{m}\right| \leq n L(n, a)\|\Phi\|_{\infty} G\left(A_{m}^{c}\right) . \tag{1.35}
\end{equation*}
$$
By Eqs. (1.33) and (1.35), we can choose a subsequence along which $Z_{m}$ and $Y_{m}$ converge to $Z$ and $Y$ almost surely. The fact that $\mathbb{E} Z_{m}^{-n} Y_{m}$ converges to $\mathbb{E} Z^{-n} Y$ along the same subsequence follows from the dominated convergence theorem, since if we denote by $\sigma_{0}$ the point in $\Sigma$ corresponding to the largest weight of the measure $G$, then $Z_{m} \geq \exp \left(y\left(\sigma_{0}\right)\right) G\left(\sigma_{0}\right)$ and $\left|Z_{m}^{-n} Y_{m}\right|$ can be bounded by
$$
\|\Phi\|_{\infty}\left(\exp \left(y\left(\sigma_{0}\right)\right) G\left(\sigma_{0}\right)\right)^{-n} \sum_{\sigma^{1}, \ldots, \sigma^{n}}\left|x\left(\sigma^{1}\right)\right| \prod_{l \leq n} \exp \left(y\left(\sigma^{l}\right)\right) G\left(\sigma^{l}\right) .
$$
As in Eq. (1.34), it is easy to see that this is integrable and we proved that the quantity in Eq. (1.32) goes to zero along the above subsequence. One can treat the right-hand side of Eq. (1.29) similarly. \(\square\)

Our next application of the Gaussian integration by parts will also serve as an illustration of a purely technical connection between the free energy and the Gibbs measure. The Gibbs measure appears as soon as we take a derivative of the free energy with respect to a parameter in the Hamiltonian so, in a way, they are two faces of the same coin.

Theorem 1.1 (Guerra-Toninelli). If the mixed $p$-spin Hamiltonian Eq. (1.12) includes terms only for even $p \geq 2$ and $p=1$ then the limit $\lim _{N \rightarrow \infty} F_{N}$ exists.

Eventually, we will show that the limit exists for all mixed $p$-spin models, but in the case when terms for odd $p \geq 3$ are present we will prove this simultaneously with computing the limit $F(\beta)$. The proof of this theorem will also serve as the first illustration of a general idea of Gaussian interpolation, which plays a very important role throughout the book.

Proof. We will show that the sequence $\left(N F_{N}\right)$ is superadditive:
$$
\begin{equation*}
N F_{N}+M F_{M} \leq(N+M) F_{N+M} \tag{1.36}
\end{equation*}
$$
for any $N, M \geq 1$, and, therefore, the limit of $F_{N}$ exists by Fekete's lemma, the proof of which will be given in Lemma 1.3 below for convenience. The proof of Eq. (1.36) will be based on an interpolation between the system with $N+M$ coordinates and a product of two independent systems with $N$ and $M$ coordinates. Given $N, M \geq 1$, let us consider three independent mixed $p$-spin Hamiltonians $H_{N}(\rho), H_{M}(\tau)$, and $H_{N+M}(\sigma)$ of the type (1.12) on $\Sigma_{N}, \Sigma_{M}$, and $\Sigma_{N+M}=\Sigma_{N} \times \Sigma_{M}$ correspondingly. Let us represent $\sigma=(\rho, \tau) \in \Sigma_{N+M}$ and for $t \in[0,1]$ define a Hamiltonian $H_{t}(\sigma)$ on $\Sigma_{N+M}$ by
$$
H_{t}(\sigma)=\sqrt{t} H_{N+M}(\sigma)+\sqrt{1-t}\left(H_{N}(\rho)+H_{M}(\tau)\right) .
$$
Let us denote the Gibbs measure corresponding to this Hamiltonian by
$$
G_{t}(\sigma)=\frac{\exp H_{t}(\sigma)}{Z_{t}} \text { where } Z_{t}=\sum_{\sigma \in \Sigma_{N+M}} \exp H_{t}(\sigma),
$$
and let $\langle\cdot\rangle_{t}$ denote the average with respect to the product measure $G_{t}^{\otimes \infty}$, defined similarly to Eq. (1.27). Consider a continuous function $\varphi(t)=(N+M)^{-1} \mathbb{E} \log Z_{t}$, which can be viewed as an interpolating free energy, since it interpolates between
$$
\varphi(0)=\frac{N}{N+M} F_{N}+\frac{M}{N+M} F_{M} \text { and } \varphi(1)=F_{N+M} .
$$
Then the derivative $\varphi^{\prime}(t)$ for $t \in(0,1)$ can be represented as
$$
\varphi^{\prime}(t)=\frac{1}{N+M} \mathbb{E} \frac{1}{Z_{t}} \sum_{\sigma \in \Sigma_{N+M}} \frac{\partial H_{t}(\sigma)}{\partial t} \exp H_{t}(\sigma)=\frac{1}{N+M} \mathbb{E}\left\langle\frac{\partial H_{t}(\sigma)}{\partial t}\right\rangle_{t}
$$
and this is how an average with respect to the Gibbs measure appears. Using Eq. (1.14), it is easy to check that
$$
\mathbb{E} \frac{\partial H_{t}\left(\sigma^{1}\right)}{\partial t} H_{t}\left(\sigma^{2}\right)=\frac{1}{2}\left((N+M) \xi\left(R_{1,2}\right)-N \xi\left(R_{1,2}^{1}\right)-M \xi\left(R_{1,2}^{2}\right)\right),
$$
where, given $\sigma^{1}=\left(\rho^{1}, \tau^{1}\right)$ and $\sigma^{2}=\left(\rho^{2}, \tau^{2}\right)$, we denoted the overlaps of $\rho^{1}, \rho^{2}$ and $\tau^{1}, \tau^{2}$ by
$$
R_{1,2}^{1}=\frac{1}{N} \sum_{i=1}^{N} \rho_{i}^{1} \rho_{i}^{2} \text { and } R_{1,2}^{2}=\frac{1}{M} \sum_{i=1}^{M} \tau_{i}^{1} \tau_{i}^{2} .
$$
Since $R_{1,1}=R_{1,1}^{1}=R_{1,1}^{2}=1$, using the Gaussian integration by parts formula (1.28),
$$
\varphi^{\prime}(t)=-\frac{1}{2} \mathbb{E}\left\langle\xi\left(R_{1,2}\right)-\frac{N}{N+M} \xi\left(R_{1,2}^{1}\right)-\frac{M}{N+M} \xi\left(R_{1,2}^{2}\right)\right\rangle_{t} .
$$

If we write
$$
R_{1,2}=\frac{N}{N+M} R_{1,2}^{1}+\frac{M}{N+M} R_{1,2}^{2}
$$
and notice that the function $\xi(x)$ defined in Eq. (1.15) is convex, since we assumed that the model includes terms only for even $p \geq 2$ and $p=1$, this proves that $\varphi^{\prime}(t) \geq$ 0 . Therefore, $\varphi(0) \leq \varphi(1)$ and Eq. (1.36) holds. \(\square\)

Lemma 1.3 (Fekete's Lemma). Let $\left(x_{n}\right)_{n \geq 1}$ be a superadditive sequence, such that $x_{n}+x_{m} \leq x_{n+m}$ for all $n, m \geq 1$. Then,
$$
\begin{equation*}
\lim _{n \rightarrow \infty} \frac{x_{n}}{n}=\sup _{n \geq 1} \frac{x_{n}}{n} . \tag{1.37}
\end{equation*}
$$

Proof. Let us fix $k \geq 1$. The superadditivity condition implies that $a_{m}+n a_{k} \leq a_{m+n k}$ for any $n, m \geq 1$. Therefore,
$$
\liminf _{n \rightarrow \infty} \frac{a_{m+n k}}{m+n k} \geq \liminf _{n \rightarrow \infty} \frac{a_{m}+n a_{k}}{m+n k}=\frac{a_{k}}{k} .
$$
Since any integer can be written as $m+n k$ for some $n$ and $m=0, \ldots, k-1$, this implies that
$$
\liminf _{n \rightarrow \infty} \frac{a_{n}}{n} \geq \frac{a_{k}}{k} .
$$
Since $k$ was arbitrary, taking supremum over $k \geq 1$ implies Eq. (1.37). \(\square\)

Next, we will use the Gaussian integration by parts and Gaussian interpolation to obtain a very important Gaussian concentration inequality. Even though Gaussian concentration is a much more general phenomenon (see, e.g., [33]), we will only need it for the following free-energy-type functions. Again, consider a countable set $\Sigma$ and some finite measure $G$ on it. Let us consider the quantity
$$
\begin{equation*}
X=\log \sum_{\sigma \in \Sigma} \exp (g(\sigma)) G(\sigma), \tag{1.38}
\end{equation*}
$$
where $(g(\sigma))_{\sigma \in \Sigma}$ is a Gaussian process such that for some constant $a>0$,
$$
\begin{equation*}
\mathbb{E} g(\sigma)^{2} \leq a \text { for all } \sigma \in \Sigma . \tag{1.39}
\end{equation*}
$$
The quantity (1.38) is well defined in this case, because, by Fubini's theorem,
$$
\begin{equation*}
\mathbb{E} \sum_{\sigma \in \Sigma} \exp (g(\sigma)) G(\sigma) \leq e^{a / 2} G(\Sigma)<\infty . \tag{1.40}
\end{equation*}
$$
The following concentration inequality holds.

Theorem 1.2. If Eq. (1.39) holds then, for all $x \geq 0$,
$$
\begin{equation*}
\mathbb{P}(|X-\mathbb{E} X| \geq x) \leq 2 \exp \left(-\frac{x^{2}}{4 a}\right), \tag{1.41}
\end{equation*}
$$
which implies that $\mathbb{E}(X-\mathbb{E} X)^{2} \leq 8 a$.
To state one immediate application of this concentration inequality, consider the free energy $F_{N}$ in the mixed $p$-spin model defined in Eq. (1.16). If we define $X_{N}=$ $N^{-1} \log Z_{N}$ then $F_{N}=\mathbb{E} X_{N}$. Since, by Eq. (1.14), the variance $\mathbb{E} H_{N}(\sigma)^{2}=N \xi(1)$ for all $\sigma \in \Sigma_{N}$, the Eq. (1.41) implies that
$$
\begin{equation*}
\mathbb{P}\left(\left|X_{N}-\mathbb{E} X_{N}\right| \geq x\right) \leq 2 \exp \left(-\frac{N x^{2}}{4 \xi(1)}\right) . \tag{1.42}
\end{equation*}
$$
Such concentration inequalities play an indispensable role in the analysis of the Sherrington-Kirkpatrick model, for example, in the proof of the Ghirlanda-Guerra identities in Chap. 3. Another very important example of application will appear in the next section, where Theorem 1.2 will be used to prove that the Aizenman-Sims-Starr representation can be approximated by continuous functions of the distribution of the overlap array.

Proof (Theorem 1.2). It is sufficient to prove Eq. (1.41) in the case when the measure $G$ is supported on finitely many points, since the general case follows by approximation. Indeed, if $A_{m} \subseteq \Sigma$ is the set of points corresponding to the $m$ largest weights of $G$ then, by Eq. (1.39),
$$
\begin{aligned}
& \mathbb{E}\left|\sum_{\sigma \in \Sigma} \exp (g(\sigma)) G(\sigma)-\sum_{\sigma \in A_{m}} \exp (g(\sigma)) G(\sigma)\right| \\
& \quad=\mathbb{E} \sum_{\sigma \in A_{m}^{c}} \exp (g(\sigma)) G(\sigma) \leq e^{a / 2} G\left(A_{m}^{c}\right) .
\end{aligned}
$$
Therefore, if similarly to Eq. (1.38) we define
$$
X_{m}=\log \sum_{\sigma \in A_{m}} \exp (g(\sigma)) G(\sigma),
$$
then we can choose a subsequence along which $X_{m}$ converges to $X$ almost surely. The fact that $\mathbb{E} X_{m}$ converges to $\mathbb{E} X$ along the same subsequence follows from the dominated convergence theorem and the condition (1.39), since, if we denote by $\sigma_{0}$ the point corresponding to the largest weight of the measure $G$, we can estimate
$$
g\left(\sigma_{0}\right)+\log G\left(\sigma_{0}\right) \leq X_{m} \leq \sum_{\sigma \in \Sigma} \exp (g(\sigma)) G(\sigma) .
$$
Therefore, if the concentration inequality (1.41) holds for $X_{m}$ then it also holds for $X$, by taking the limit along the above subsequence. From now on, we assume that the measure $G$ is supported on finitely many points. Let $g_{1}(\sigma)$ and $g_{2}(\sigma)$ be two
independent copies of the process $g(\sigma)$. For $0 \leq t \leq 1$, we consider two interpolating Hamiltonians for $j=1,2$,
$$
\begin{equation*}
g_{j, t}(\sigma)=\sqrt{t} g_{j}(\sigma)+\sqrt{1-t} g(\sigma), \tag{1.43}
\end{equation*}
$$
and define the corresponding analogues of Eq. (1.38) by
$$
\begin{equation*}
F_{j}=\log \sum_{\sigma \in \Sigma} \exp \left(g_{j, t}(\sigma)\right) G(\sigma) . \tag{1.44}
\end{equation*}
$$
We will keep the dependence of $F_{j}$ on $t$ implicit. For $0<t<1$, let us denote
$$
d_{j, t}(\sigma)=\frac{\partial g_{j, t}(\sigma)}{\partial t}=\frac{1}{2 \sqrt{t}} g_{j}(\sigma)-\frac{1}{2 \sqrt{1-t}} g(\sigma) .
$$
Let us immediately observe that if we denote $C(\sigma, \rho)=\mathbb{E} g(\sigma) g(\rho)$ then
$$
\begin{equation*}
\mathbb{E} d_{1, t}(\sigma) g_{2, t}(\rho)=\mathbb{E} d_{2, t}(\sigma) g_{1, t}(\rho)=-\frac{1}{2} C(\sigma, \rho) \tag{1.45}
\end{equation*}
$$
and
$$
\begin{equation*}
\mathbb{E} d_{j, t}(\sigma) g_{j, t}(\rho)=\frac{1}{2}(C(\sigma, \rho)-C(\sigma, \rho))=0 . \tag{1.46}
\end{equation*}
$$
Let us fix $\lambda \geq 0$ and consider the function $\varphi(t)=\mathbb{E} \exp \lambda\left(F_{1}-F_{2}\right)$. Since
$$
\frac{\partial F_{j}}{\partial t}=\exp \left(-F_{j}\right) \sum_{\sigma \in \Sigma} d_{j, t}(\sigma) \exp \left(g_{j, t}(\sigma)\right) G(\sigma),
$$
the derivative of $\varphi(t)$ for $0<t<1$ can be written as
$$
\begin{align*}
\varphi^{\prime}(t)= & \lambda \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}\right) \sum_{\sigma \in \Sigma} d_{1, t}(\sigma) \exp \left(g_{1, t}(\sigma)\right) G(\sigma) \\
& -\lambda \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{2}\right) \sum_{\sigma \in \Sigma} d_{2, t}(\sigma) \exp \left(g_{2, t}(\sigma)\right) G(\sigma) . \tag{1.47}
\end{align*}
$$
Let us compute this derivative using the covariance formulae (1.45) and (1.46) and the Gaussian integration by parts formula (1.25). Let us fix one $\sigma \in \Sigma$ and consider the quantity from the first sum in Eq. (1.47), $\mathbb{E} d_{1, t}(\sigma) F$, where
$$
F=\lambda \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}+g_{1, t}(\boldsymbol{\sigma})\right) G(\boldsymbol{\sigma}) .
$$
By the definition (1.44), it is obvious that $F$, viewed as a function of the vector $\left(g_{j, t}(\rho)\right)_{\rho \in \Sigma, j=1,2}$, has at most exponential growth with respect to the norm of this vector. It is easy to check that all the partial derivatives of $F$ also have at most exponential growth and, therefore, all the conditions in the proof of the Gaussian integration by parts formula (1.25) are satisfied. Since the covariance in Eq. (1.46)
is zero, to compute $\mathbb{E} d_{1, t}(\sigma) F$, we only need to compute the partial derivatives with respect to $g_{2, t}(\rho)$ :
$$
\begin{aligned}
\frac{\partial F}{\partial g_{2, t}(\rho)} & =-\lambda F \frac{\partial F_{2}}{\partial g_{2, t}(\rho)}=-\lambda F \exp \left(-F_{2}\right) \exp \left(g_{2, t}(\rho)\right) G(\rho) \\
& =-\lambda^{2} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}-F_{2}+g_{1, t}(\sigma)+g_{2, t}(\rho)\right) G(\sigma) G(\rho),
\end{aligned}
$$
and, therefore, using the covariance formula in Eq. (1.45) in the Gaussian integration by parts formula (1.25), $\mathbb{E} d_{1, t}(\sigma) F$ is equal to
$$
\frac{\lambda^{2}}{2} \sum_{\rho \in \Sigma} C(\sigma, \rho) \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}-F_{2}+g_{1, t}(\sigma)+g_{2, t}(\rho)\right) G(\sigma) G(\rho) .
$$
Summing over $\sigma \in \sum$ implies that the first term in Eq. (1.47) is equal to
$$
\frac{\lambda^{2}}{2} \sum_{\sigma, \rho \in \Sigma} C(\sigma, \rho) \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}-F_{2}+g_{1, t}(\sigma)+g_{2, t}(\rho)\right) G(\sigma) G(\rho) .
$$
The second term in Eq. (1.47) can be computed similarly and one can easily check that it is exactly the same. This means that the derivative in Eq. (1.47) equals
$$
\lambda^{2} \sum_{\sigma, \rho \in \Sigma} C(\sigma, \rho) \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}-F_{2}+g_{1, t}(\sigma)+g_{2, t}(\rho)\right) G(\sigma) G(\rho) .
$$
By the assumption (1.39), $|C(\sigma, \rho)| \leq a$. Therefore, $\varphi^{\prime}(t)$ is bounded by
$$
a \lambda^{2} \sum_{\sigma, \rho \in \Sigma} \mathbb{E} \exp \left(\lambda\left(F_{1}-F_{2}\right)-F_{1}-F_{2}+g_{1, t}(\sigma)+g_{2, t}(\rho)\right) G(\sigma) G(\rho)
$$
and, recalling the definition (1.44), this bound is equal to $a \lambda^{2} \varphi(t)$. Therefore,
$$
\left(\exp \left(-a \lambda^{2} t\right) \varphi(t)\right)^{\prime}=\exp \left(-a \lambda^{2} t\right)\left(\varphi^{\prime}(t)-a \lambda^{2} \varphi(t)\right) \leq 0
$$
and $\varphi(1) \leq \varphi(0) \exp \left(a \lambda^{2}\right)$. By construction, $F_{1}=F_{2}$ for $t=0$, which means that $\varphi(0)=1$. On the other hand, $\varphi(1)=\mathbb{E} \exp \lambda\left(X_{1}-X_{2}\right)$ where $X_{1}$ and $X_{2}$ are two independent copies of $X$. Finally, by Jensen's inequality,
$$
\mathbb{E} \exp \lambda(X-\mathbb{E} X) \leq \mathbb{E} \exp \lambda\left(X_{1}-X_{2}\right) \leq \exp \left(a \lambda^{2}\right)
$$
and, by Chebyshev's inequality,
$$
\mathbb{P}(X-\mathbb{E} X \geq x) \leq \inf _{\lambda \geq 0} \exp \left(a \lambda^{2}-\lambda x\right)=\exp \left(-x^{2} / 4 a\right) .
$$
A similar inequality can be written for $\mathbb{E} X-X$ and, therefore, Eq.(1.41) holds. Integrating this tail bound,
$$
\mathbb{E}(X-\mathbb{E} X)^{2}=\int_{0}^{\infty} \mathbb{P}\left((X-\mathbb{E} X)^{2} \geq x^{2}\right) d\left(x^{2}\right) \leq \int_{0}^{\infty} 2 e^{-y / 4 a} d y=8 a
$$
finishes the proof. \(\square\)

\subsection*{1.3 The Asymptotic Gibbs Measures}

In this section, we will describe another, more conceptual, connection between the free energy and the Gibbs measure, which will also serve as a motivation for a definition of the asymptotic Gibbs measure. First, we will carry out a computation that will provide a direct link between the free energy $F_{N}(\beta)$ and the Gibbs measure $G_{N}$. This is the so-called Aizenman-Sims-Starr scheme. For simplicity, we will work with the Sherrington-Kirkpatrick model (1.2) and postpone the case of the mixed $p$-spin models until Chap. 3. Since the inverse temperature parameter $\beta$ will always be fixed, we will make the dependence of the partition function $Z_{N}$ and free energy $F_{N}$ in Eq. (1.8) on $\beta$ implicit. For $j \geq 0$, let us denote
$$
\begin{equation*}
A_{j}=\mathbb{E} \log Z_{j+1}-\mathbb{E} \log Z_{j}, \tag{1.48}
\end{equation*}
$$
with the convention that $Z_{0}=1$, and rewrite the free energy as follows:
$$
\begin{equation*}
F_{N}=\frac{1}{N} \mathbb{E} \log Z_{N}=\frac{1}{N} \sum_{j=0}^{N-1} A_{j} . \tag{1.49}
\end{equation*}
$$
Clearly, this representation implies that if the sequence $A_{N}$ converges then its limit is also the limit of the free energy $F_{N}$. Unfortunately, we will not be able to prove that the limit of $A_{N}$ exists and, in the sequel, will only use this representation to obtain a lower bound on the free energy in the limit,
$$
\liminf _{N \rightarrow \infty} F_{N} \geq \liminf _{N \rightarrow \infty} A_{N} .
$$
However, this representation will provide a crucial connection to the Gibbs measure if we rewrite one term, say $A_{N}$, in the following way. Let us compare the partition functions $Z_{N}$ and $Z_{N+1}$ and see what they have in common and what makes them different. If we denote $\rho=(\sigma, \varepsilon) \in \Sigma_{N+1}$ for $\sigma \in \Sigma_{N}$ and $\varepsilon \in\{-1,+1\}$ then we can write
$$
\begin{equation*}
H_{N+1}(\rho)=H_{N}^{\prime}(\sigma)+\varepsilon z_{N}(\sigma)+\frac{1}{N+1} g_{(N+1)(N+1)}, \tag{1.50}
\end{equation*}
$$
where
$$
\begin{equation*}
H_{N}^{\prime}(\sigma)=\frac{1}{\sqrt{N+1}} \sum_{i, j=1}^{N} g_{i j} \sigma_{i} \sigma_{j} \tag{1.51}
\end{equation*}
$$
and
$$
\begin{equation*}
z_{N}(\sigma)=\frac{1}{\sqrt{N+1}} \sum_{i=1}^{N}\left(g_{i(N+1)}+g_{(N+1) i}\right) \sigma_{i} . \tag{1.52}
\end{equation*}
$$
One the other hand, the part (1.51) of the Hamiltonian $H_{N+1}(\rho)$ is, in some sense, also a part of the Hamiltonian $H_{N}(\sigma)$ since, in distribution, the Gaussian process $H_{N}(\sigma)$ can be decomposed into a sum of two independent Gaussian processes
$$
\begin{equation*}
H_{N}(\sigma) \stackrel{d}{=} H_{N}^{\prime}(\sigma)+y_{N}(\sigma), \tag{1.53}
\end{equation*}
$$
where
$$
\begin{equation*}
y_{N}(\sigma)=\frac{1}{\sqrt{N(N+1)}} \sum_{i, j=1}^{N} g_{i j}^{\prime} \sigma_{i} \sigma_{j} \tag{1.54}
\end{equation*}
$$
for some independent array $\left(g_{i j}^{\prime}\right)$ of standard Gaussian random variables. Using the above decompositions (1.50) and (1.53), we can write
$$
\begin{equation*}
\mathbb{E} \log Z_{N+1}=\mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} 2 \operatorname{ch}\left(\beta z_{N}(\sigma)\right) \exp \beta H_{N}^{\prime}(\sigma) \tag{1.55}
\end{equation*}
$$
and
$$
\begin{equation*}
\mathbb{E} \log Z_{N}=\mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \left(\beta y_{N}(\sigma)\right) \exp \beta H_{N}^{\prime}(\sigma) . \tag{1.56}
\end{equation*}
$$
Finally, if we consider the Gibbs measure on $\Sigma_{N}$ corresponding to the Hamiltonian $H_{N}^{\prime}(\sigma)$ in Eq. (1.51),
$$
\begin{equation*}
G_{N}^{\prime}(\sigma)=\frac{\exp \beta H_{N}^{\prime}(\sigma)}{Z_{N}^{\prime}} \text { where } Z_{N}^{\prime}=\sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}^{\prime}(\sigma), \tag{1.57}
\end{equation*}
$$
and denote the average with respect to the product measure $G_{N}^{\prime \otimes \infty}$ by $\langle\cdot\rangle^{\prime}$, then Eqs. (1.55) and (1.56) can be combined to give the Aizenman-Sims-Starr representation,
$$
\begin{equation*}
A_{N}=\mathbb{E} \log \left\langle 2 \operatorname{ch}\left(\beta z_{N}(\sigma)\right)\right\rangle^{\prime}-\mathbb{E} \log \left\langle\exp \left(\beta y_{N}(\sigma)\right)\right\rangle^{\prime} . \tag{1.58}
\end{equation*}
$$
The method by which it was obtained is an example of what physicists might call a cavity computation since it was based on the comparison of the system with $N$ coordinates to the system with an additional cavity coordinate $\varepsilon$. This representation will play a crucial role in the computation of the limit of the free energy, but it will take us a lot of work and a number of important ideas to get from Eq. (1.58) to an actual formula. At this moment, we will only use it to motivate and outline the work that will prepare us to prove many of the central predictions of the physicists in the Sherrington-Kirkpatrick model, such as the Parisi formula for the free energy.

First of all, the fact that the Gibbs measure $G_{N}^{\prime}$ is defined in terms of a slightly different Hamiltonian than the original Gibbs measure $G_{N}$ is not so important,
because we can just as well study the Gibbs measure $G_{N}^{\prime}$. What is important is that the Gaussian processes $z_{N}(\sigma)$ and $y_{N}(\sigma)$ are independent of the randomness of the measure $G_{N}^{\prime}$ and their covariances
$$
\begin{equation*}
\mathbb{E} z_{N}\left(\sigma^{1}\right) z_{N}\left(\sigma^{2}\right)=2 a_{N} R_{1,2} \text { and } \mathbb{E} y_{N}\left(\sigma^{1}\right) y_{N}\left(\sigma^{2}\right)=a_{N} R_{1,2}^{2} \tag{1.59}
\end{equation*}
$$
for $a_{N}=N /(N+1)$ are, again, functions of the overlap $R_{1,2}$, which, of course, was a direct consequence of the covariance structure (1.3) of the Hamiltonian $H_{N}(\sigma)$. As we already mentioned before, this has the following key implication. Since the covariance operators (1.59) and, therefore, the distributions of the processes $z_{N}(\sigma)$ and $y_{N}(\sigma)$ are not affected by an orthogonal transformation $U$ of the index set $\Sigma_{N}$, replacing the average with respect to $G_{N}^{\prime}$ in Eq. (1.58) by the average with respect to $G_{N}^{\prime} \circ U^{-1}$ does not change $A_{N}$. This means that, in some sense, we only need to understand how to compute the Gibbs averages asymptotically up to orthogonal transformations. One way to encode the information about the Gibbs measure up to orthogonal transformations is as follows. For simplicity of notation, we will talk about the Gibbs measure $G_{N}$, but, of course, everything we say here also applies to the Gibbs measure $G_{N}^{\prime}$. Let us consider an infinite sequence $\left(\sigma^{l}\right)_{l \geq 1}$ of i.i.d. random variables sampled from the measure $G_{N}$, called replicas, and consider the normalized Gram matrix of the overlaps
$$
\begin{equation*}
R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}=\frac{1}{N}\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)_{l, l^{\prime} \geq 1} . \tag{1.60}
\end{equation*}
$$
It is easy to see that, given $R$, one can reconstruct the Gibbs measure $G_{N}$ up to orthogonal transformations. This will be proved in a more general situation in Lemma 1.7, but in the present case it is almost obvious, because every time we observe an entry $R_{l, l^{\prime}}=1$ it means that $\sigma^{l}=\sigma^{l^{\prime}}$. This way we can partition all replicas $\left(\sigma^{l}\right)$ into $2^{N}$ groups and then use the law of large numbers to estimate their Gibbs weights from the frequencies of these groups in large blocks of the overlap matrix $R$. Of course, the overlaps only describe a relative position of points in $\mathbb{R}^{N}$ up to orthogonal transformations and, therefore, the Gram matrix $R$ encodes the information about the Gibbs measure $G_{N}$ up to orthogonal transformations. This information is sufficient if we want to compute the Gibbs averages $\langle\cdot\rangle$ of functions that depend on replicas $\left(\sigma^{l}\right)$ only through their overlaps $\left(R_{l, l^{\prime}}\right)$. Formally, the Gibbs averages in Eq. (1.58) are not of this type, but, because of the special form of the covariances of the Gaussian processes $\left(z_{N}(\sigma)\right)$ and $\left(y_{N}(\sigma)\right)$, Eq. (1.58) can be approximated by functions of the overlap array $R$, as will be shown in the following result.

Consider an arbitrary atomic probability measure $\Gamma$ on the unit sphere of a separable Hilbert space $H$. Let $\langle\cdot\rangle_{\Gamma}$ denote the average with respect to the product measure $\Gamma^{\otimes \infty}$, let $\left(\rho^{l}\right)$ denote an i.i.d. sample from $\Gamma$, and let
$$
\begin{equation*}
Q=\left(Q_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}=\left(\rho^{l} \cdot \rho^{l^{\prime}}\right)_{l, l^{\prime} \geq 1} \tag{1.61}
\end{equation*}
$$
be the Gram matrix of this sample. Notice that, because the measure $\Gamma$ is on the unit sphere, the scalar products $\rho^{l} \cdot \rho^{l^{\prime}} \in[-1,1]$. Let $(z(\rho))$ and $(y(\rho))$ be two Gaussian
processes indexed by the points in the support of $\Gamma$ with the covariance
$$
\begin{equation*}
\mathbb{E} z\left(\rho^{1}\right) z\left(\rho^{2}\right)=C_{z}\left(\rho^{1} \cdot \rho^{2}\right), \mathbb{E} y\left(\rho^{1}\right) y\left(\rho^{2}\right)=C_{y}\left(\rho^{1} \cdot \rho^{2}\right), \tag{1.62}
\end{equation*}
$$
for some bounded continuous functions $C_{z}, C_{y}$ on the interval [-1, 1]. Finally, let us consider the quantity
$$
\begin{equation*}
\Phi(\Gamma)=\mathbb{E} \log \langle 2 \operatorname{ch} z(\rho)\rangle_{\Gamma}-\mathbb{E} \log \langle\exp y(\rho)\rangle_{\Gamma} . \tag{1.63}
\end{equation*}
$$
We will now show that, because of the special form of the covariance (1.62) of the Gaussian processes $(z(\rho))$ and $(y(\rho))$, the functional $\Phi(\Gamma)$ satisfies the following approximation property.

Theorem 1.3. For each $\varepsilon>0$, there exists a continuous bounded function $F_{\varepsilon}(Q)$ of finitely many coordinates of the Gram matrix $\left(Q_{l, l^{\prime}}\right)$, that depends only on $\varepsilon$ and the functions $C_{z}, C_{y}$ in Eq. (1.62), such that
$$
\begin{equation*}
\left|\Phi(\Gamma)-\left\langle F_{\varepsilon}(Q)\right\rangle_{\Gamma}\right| \leq \varepsilon \tag{1.64}
\end{equation*}
$$
uniformly over all possible choices of the measure $\Gamma$ as above.
Proof. For simplicity of notation, we will write $\langle\cdot\rangle$ instead of $\langle\cdot\rangle_{\Gamma}$. We will only consider the first term in Eq. (1.63) since the second term can be treated similarly. Recall that the measure $\Gamma$ is nonrandom. Given $a>0$, let us denote by
$$
\log _{a} x=\max (-a, \min (\log x, a)), \operatorname{ch}_{a} x=\min (\operatorname{ch} x, \operatorname{ch} a),
$$
the truncated versions of the logarithm and hyperbolic cosine. Using the Gaussian concentration inequality in Theorem 1.2, we will show below that for some small enough $c>0$ and for all large enough $a>0$,
$$
\begin{equation*}
\left|\mathbb{E} \log \langle\operatorname{ch} z(\rho)\rangle-\mathbb{E} \log _{a}\left\langle\operatorname{ch}_{a} z(\rho)\right\rangle\right| \leq \exp \left(-c a^{2}\right) . \tag{1.65}
\end{equation*}
$$
First of all, by taking $a$ sufficiently large, we can make this bound smaller than $\varepsilon / 2$. Then, since $1 \leq\left\langle\operatorname{ch}_{a} z(\rho)\right\rangle \leq e^{a}$, approximating the logarithm by polynomials uniformly on the interval $\left[1, e^{a}\right]$, the quantity $\mathbb{E} \log _{a}\left\langle\operatorname{ch}_{a} z(\rho)\right\rangle$ can be approximated within $\varepsilon / 2$ by some linear combinations of moments
$$
\begin{equation*}
\mathbb{E}\left\langle\operatorname{ch}_{a} z(\rho)\right\rangle^{r}=\mathbb{E}\left\langle\prod_{l \leq r} \operatorname{ch}_{a} z\left(\rho^{l}\right)\right\rangle=\left\langle\mathbb{E} \prod_{l \leq r} \operatorname{ch}_{a} z\left(\rho^{l}\right)\right\rangle . \tag{1.66}
\end{equation*}
$$
Since $\operatorname{ch}_{a} x$ is continuous and bounded and since, by Eq. (1.62), the covariance matrix of the Gaussian vector $\left(z\left(\rho^{l}\right)\right)_{l \leq r}$ is given by $\left(C_{z}\left(Q_{l, l^{\prime}}\right)\right)_{l, l^{\prime} \leq r}$ for some continuous function $C_{z}$, we can write
$$
\begin{equation*}
\mathbb{E} \prod_{l \leq r} \operatorname{ch}_{a} z\left(\rho^{l}\right)=F_{r}\left(\left(Q_{l, l^{\prime}}\right)_{l, l^{\prime} \leq r}\right) \tag{1.67}
\end{equation*}
$$
for some continuous bounded function $F_{r}$ of the scalar products $\left(Q_{l, l^{\prime}}\right)_{l, l^{\prime} \leq r}$ (recall that convergence of the covariance matrix implies convergence of a Gaussian vector in distribution). Together with Eq. (1.65), this shows that we can approximate the first term in Eq. (1.63) within $\varepsilon$ by some finite linear combination of $\left\langle F_{r}(Q)\right\rangle$, where each $F_{r}$ is a continuous bounded function of finitely many coordinates of $Q$ that does not depend on the choice of the measure $\Gamma$. It remains to prove Eq. (1.65). This will be done by controlling two terms separately:
$$
\begin{equation*}
\left|\mathbb{E} \log \langle\operatorname{ch} z(\rho)\rangle-\mathbb{E} \log _{a}\langle\operatorname{ch} z(\rho)\rangle\right|,\left|\mathbb{E} \log _{a}\langle\operatorname{ch} z(\rho)\rangle-\mathbb{E} \log _{a}\left\langle\operatorname{ch}_{a} z(\rho)\right\rangle\right| . \tag{1.68}
\end{equation*}
$$
Let us begin with the first term. Since the support of $\Gamma$ belongs to the unit sphere, by Eq. (1.62), $\mathbb{E} z(\rho)^{2}=C_{z}(1)$ for all $\rho$ in the support of $\Gamma$. If we write $\log \langle\operatorname{ch} z(\rho)\rangle$ as $\log \left\langle\operatorname{Av}_{\varepsilon} \exp \varepsilon z(\rho)\right\rangle$, where $\operatorname{Av}_{\varepsilon}$ denotes the average over $\varepsilon \in\{-1,1\}$, then the Gaussian concentration inequality in Theorem 1.2 implies that
$$
\begin{equation*}
\mathbb{P}(|\log \langle\operatorname{ch} z(\rho)\rangle-\mathbb{E} \log \langle\operatorname{ch} z(\rho)\rangle| \geq a) \leq 2 \exp \left(-c a^{2}\right) \tag{1.69}
\end{equation*}
$$
for some constant $c$ that depends only on $C_{z}(1)$. Since
$$
0 \leq \mathbb{E} \log \langle\operatorname{ch} z(\rho)\rangle \leq \log \langle\mathbb{E} \operatorname{ch} z(\rho)\rangle=C_{z}(1) / 2,
$$
we can write the following inclusion for $a \geq C_{z}(1)$,
$$
\{|\log \langle\operatorname{ch} z(\rho)\rangle| \geq a\} \subseteq\{|\log \langle\operatorname{ch} z(\rho)\rangle-\mathbb{E} \log \langle\operatorname{ch} z(\rho)\rangle| \geq a / 2\},
$$
and, therefore, the inequality (1.69) implies that for some small enough $c>0$ and for all large enough $a>0$,
$$
\begin{equation*}
\mathbb{P}(|\log \langle\operatorname{ch} z(\rho)\rangle| \geq a) \leq \exp \left(-c a^{2}\right) . \tag{1.70}
\end{equation*}
$$
If the tail of a random variable $\xi \geq 0$ satisfies $\mathbb{P}(\xi \geq a) \leq \exp \left(-c a^{2}\right)$ for all large enough $a>0$ then its average over the tail can be bounded as follows:
$$
\begin{aligned}
\mathbb{E} \xi I(\xi \geq a) & =\mathbb{E} \int_{0}^{\infty} I(\xi \geq s \vee a) d s=\int_{0}^{\infty} \mathbb{P}(\xi \geq s \vee a) d s \\
& =a \mathbb{P}(\xi \geq a)+\int_{a}^{\infty} \mathbb{P}(\xi \geq s) d s \\
& \leq a \exp \left(-c a^{2}\right)+\frac{1}{a} \int_{a}^{\infty} s \exp \left(-c s^{2}\right) d s \\
& =\left(a+\frac{1}{2 c a}\right) \exp \left(-c a^{2}\right) \leq \exp \left(-\frac{c a^{2}}{2}\right)
\end{aligned}
$$
for large enough $a>0$. Therefore, by Eq. (1.70), the first term in Eq. (1.68) is bounded by
$$
\begin{equation*}
\mathbb{E}|\log \langle\operatorname{ch} z(\rho)\rangle| I(|\log \langle\operatorname{ch} z(\rho)\rangle| \geq a) \leq \exp \left(-c a^{2}\right) \tag{1.71}
\end{equation*}
$$
for some small enough $c>0$ and for all large enough $a>0$. Next, using that
$$
\left|\log _{a} x-\log _{a} y\right| \leq e^{a}|x-y| \text { and }\left|\operatorname{ch} x-\operatorname{ch}_{a} x\right| \leq \operatorname{ch} x I(|x| \geq a),
$$
we can bound the second term in Eq. (1.68) by
$$
\begin{equation*}
e^{a} \mathbb{E}\langle | \operatorname{ch} z(\rho)-\operatorname{ch}_{a} z(\rho)| \rangle \leq e^{a}\langle\mathbb{E} \operatorname{ch} z(\rho) I(|z(\rho)| \geq a)\rangle . \tag{1.72}
\end{equation*}
$$
By Hölder's inequality, the expectation inside $\langle\cdot\rangle$ can be bounded by
$$
\mathbb{E} \operatorname{ch} z(\rho) I(|z(\rho)| \geq a) \leq\left(\mathbb{E c h}^{2} z(\rho)\right)^{1 / 2} \mathbb{P}(|z(\rho)| \geq a)^{1 / 2},
$$
which is, obviously, bounded by $\exp \left(-c a^{2}\right)$ for some small enough $c>0$ and for all large enough $a>0$. Combining this with Eq. (1.71) proves Eq. (1.65). \(\square\)

To represent the quantity $A_{N}$ in Eq. (1.58), obtained by the Aizenman-Sims-Starr scheme, in the form (1.63), we should simply redefine the measure $G_{N}^{\prime}$ in Eq. (1.57) as a measure on the subset $N^{-1 / 2} \Sigma_{N}$ of the unit sphere by the map $\pi(\sigma)=N^{-1 / 2} \sigma$ and let $G_{N}^{\pi}=G_{N}^{\prime} \circ \pi^{-1}$. Since the overlap $R_{1,2}=N^{-1} \sigma^{1} \cdot \sigma^{2}$ is just the scalar product $\pi\left(\sigma^{1}\right) \cdot \pi\left(\sigma^{2}\right)$ of the rescaled configurations, the covariance formulae in Eq. (1.59) are of the type (1.62) under this definition. To ensure that $F_{\varepsilon}$ in Eq. (1.64) does not depend on $N$, the factor $a_{N}=N /(N+1)$ in Eq. (1.59) can be replaced by 1 without affecting $A_{N}$ much, which will be shown in Chap. 3. The bound (1.64) holds uniformly over all measures $\Gamma$ and, therefore, if we first apply Eq. (1.64) conditionally on the randomness of the measure $G_{N}^{\pi}$ and then average with respect to this randomness, we get
$$
\begin{equation*}
\left|A_{N}-\mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G_{N}^{\pi}}\right|=\left|A_{N}-\mathbb{E}\left\langle F_{\varepsilon}(R)\right\rangle^{\prime}\right| \leq \varepsilon . \tag{1.73}
\end{equation*}
$$
Since $F_{\varepsilon}$ is a continuous bounded function of finitely many scalar products, or overlaps, $\mathbb{E}\left\langle F_{\varepsilon}(R)\right\rangle^{\prime}$ is a continuous function of the distribution of the overlap array $R$ under the average Gibbs measure $\mathbb{E} G_{N}^{\prime \otimes \infty}$, which takes into account both sources of randomness-the randomness of the Gibbs measure $G_{N}^{\prime}$ coming from the random Hamiltonian and the randomness of sampling from this measure. Continuity here is with respect to the topology of weak convergence of all finite dimensional distributions of the overlap array $R$.

For all the above reasons, the question of understanding the structure of the Gibbs measure in the Sherrington-Kirkpatrick model is often identified with the problem of describing the distribution of the overlap matrix $R$ in Eq. (1.60) under $\mathbb{E} G_{N}^{\otimes \infty}$. This point of view turns out to be very beneficial for another reason-it allows us to define and work with some asymptotic objects rather than with a fixed finite system of size $2^{N}$. Namely, if we make the dependence of the overlap array (1.60) on $N$ explicit, $R^{N}$, since its elements are bounded, by the selection theorem, every sequence has a subsequence along which $R^{N}$ converges in distribution. Usually, it is not clear whether the entire sequence $R^{N}$ converges in distribution (one such example will be given in Corollary 3.3), but if we can show that all possible limits
over subsequences have some common structure, then, often, the entire sequence will have this structure asymptotically. On the other hand, working with asymptotic distributions will allow us to use some properties of the overlap matrix that hold approximately for a system of finite size and become exact only in the thermodynamic limit. For example, in Chap. 3, we will prove that the distribution of the overlap matrix $R^{N}$ satisfies the so-called Ghirlanda-Guerra identities in some approximate sense, but in the limit they become exact, resulting in far-reaching consequences.

This raises another very important question, namely, what happens to the Gibbs measure in the limit? The overlap matrix Eq. (1.60) was generated as a normalized Gram matrix $R^{N}$ of a sequence of replicas $\left(\sigma^{l}\right)$ drawn from a random measure, $G_{N}$. We consider its distribution under the average Gibbs measure $\mathbb{E} G_{N}^{\otimes \infty}$. Then, we consider a limit of these distributions over a subsequence and obtain some distribution of an infinite matrix $R$. This matrix inherits some basic properties of $R^{N}$, for example, with probability one, it will still be positive definite. Clearly, it also inherits some basic symmetry,
$$
\begin{equation*}
\left(R_{\pi(l), \pi\left(l^{\prime}\right)}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}, \tag{1.74}
\end{equation*}
$$
for any permutation $\pi$ of finitely many indices, where equality is in distribution. However, the Gibbs measure disappears in the limit, at least temporarily. It turns out that these two simple properties inherited by the limiting distribution guarantee the existence of a random measure $G$ on the unit ball of a separable Hilbert space $H$ such that
$$
\begin{equation*}
\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}} \stackrel{d}{=}\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)_{l \neq l^{\prime}} \tag{1.75}
\end{equation*}
$$
where $\left(\sigma^{l}\right)$ is an i.i.d. sequence sampled from the measure $G$. A random measure $G(\omega, A)$ is a function of a generic point $\omega$ in some probability space and a Borel set $A$ in $H$ such that, for a fixed $\omega, G(\omega, \cdot)$ is a probability measure and, for a fixed $A, G(\cdot, A)$ is a measurable function on that probability space. The fact that we can generate the asymptotic overlap array as in Eq. (1.75) is a consequence of the Dovbysh-Sudakov representation proved in Theorem 1.7 below. We will call such measures $G$ the asymptotic Gibbs measures. One can think of them as the limits of the sequence $G_{N}$ over subsequences if the convergence is defined by way of the overlap arrays, as above. The reason why we do not include the diagonal elements in Eq. (1.75) is because they were equal to one in Eq. (1.60), while the asymptotic Gibbs measure will not necessarily be concentrated on the unit sphere. The existence of the asymptotic Gibbs measures in the Dovbysh-Sudakov representation will play an indispensable role in the analysis of the Sherrington-Kirkpatrick model, most importantly, because their geometric nature as random measures on a Hilbert space will be very useful in the proofs of several key results. In the last two sections of this chapter, we will prove the Dovbysh-Sudakov representation (1.75). As a first step, we will prove the Aldous-Hoover representation for exchangeable arrays. This famous representation has many other applications, for example, it is used in Chap. 4 to define the asymptotic Gibbs measures in mean-field spin glass models which do not have the rotation-invariance properties of the SK model.

\subsection*{1.4 The Aldous-Hoover Representation}

Let us consider an infinite random array $s=\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$. The array $s$ is called an exchangeable array if for any permutations $\pi$ and $\rho$ of finitely many indices we have equality in distribution,
$$
\begin{equation*}
\left(s_{\pi(l), \rho\left(l^{\prime}\right)}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}, \tag{1.76}
\end{equation*}
$$
in the sense that their finite dimensional distributions are equal. Here is one natural example of an exchangeable array. Given a measurable function $\sigma:[0,1]^{4} \rightarrow \mathbb{R}$ and sequences of i.i.d. random variables $w,\left(u_{l}\right),\left(v_{l^{\prime}}\right),\left(x_{l, l^{\prime}}\right)$ that have the uniform distribution on [0, 1], the array
$$
\begin{equation*}
\left(\sigma\left(w, u_{l}, v_{l^{\prime}}, x_{l, l^{\prime}}\right)\right)_{l, l^{\prime} \geq 1} \tag{1.77}
\end{equation*}
$$
is, obviously, exchangeable. It turns out that all exchangeable arrays are of this form.

Theorem 1.4 (Aldous-Hoover). Any infinite exchangeable array $\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ is equal in distribution to Eq. (1.77) for some function $\sigma$.

Another version of the Aldous-Hoover representation holds in the symmetric case. A symmetric array $s$ is called weakly exchangeable if for any permutation $\pi$ of finitely many indices we have equality in distribution:
$$
\begin{equation*}
\left(s_{\pi(l), \pi\left(l^{\prime}\right)}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} . \tag{1.78}
\end{equation*}
$$
For example, the overlap matrix in Eq. (1.74) is weakly exchangeable. Because of the symmetry, we can consider only half of the array indexed by $\left(l, l^{\prime}\right)$ such that $l \leq l^{\prime}$ or, equivalently, consider the array indexed by sets $\left\{l, l^{\prime}\right\}$ and rewrite Eq. (1.78) as
$$
\begin{equation*}
\left(s_{\left\{\pi(l), \pi\left(l^{\prime}\right)\right\}}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \geq 1} . \tag{1.79}
\end{equation*}
$$
Notice that, compared to Eq. (1.76), the diagonal elements now play somewhat different roles from the rest of the array. One natural example of a weakly exchangeable array is given by
$$
\begin{equation*}
s_{\{l, l\}}=g\left(w, u_{l}\right) \text { and } s_{\left\{l, l^{\prime}\right\}}=f\left(w, u_{l}, u_{l^{\prime}}, x_{\left\{l, l^{\prime}\right\}}\right) \text { for } l \neq l^{\prime}, \tag{1.80}
\end{equation*}
$$
for any measurable functions $g:[0,1]^{2} \rightarrow \mathbb{R}$ and $f:[0,1]^{4} \rightarrow \mathbb{R}$, which is symmetric in its middle two coordinates $u_{l}, u_{l^{\prime}}$, and i.i.d. random variables $w,\left(u_{l}\right),\left(x_{\left\{l, l^{\prime}\right\}}\right)$ with the uniform distribution on [0, 1]. Again, it turns out that such examples cover all possible weakly exchangeable arrays.

Theorem 1.5 (Aldous-Hoover). Any infinite weakly exchangeable array is equal in distribution to the array (1.80) for some functions $g$ and $f$, which is symmetric in its two middle coordinates.

We will only prove Theorem 1.5 since the proof of Theorem 1.4 is very similar. (Moreover, we will prove Theorem 1.4 in the Appendix A. 1 using a very different approach based on the ideas in the framework of limits of dense graph sequences.) The proof of the Dovbysh-Sudakov representation in the next section will be based on Theorem 1.4, and another application of Theorem 1.4 will be given in Sect. 4.1. As a first step, we will prove the famous de Finetti representation for exchangeable sequences. A sequence $\left(s_{l}\right)_{l \geq 1}$ is called exchangeable if for any permutation $\pi$ of finitely many indices we have equality in distribution
$$
\begin{equation*}
\left(s_{\pi(l)}\right)_{l \geq 1} \stackrel{d}{=}\left(s_{l}\right)_{l \geq 1} . \tag{1.81}
\end{equation*}
$$
The following holds.
Theorem 1.6 (de Finetti). If the sequence $\left(s_{l}\right)_{l \geq 1}$ is exchangeable then there exists a measurable function $g:[0,1]^{2} \rightarrow \mathbb{R}$ such that
$$
\begin{equation*}
\left(s_{l}\right)_{l \geq 1} \stackrel{d}{=}\left(g\left(w, u_{l}\right)\right)_{l \geq 1}, \tag{1.82}
\end{equation*}
$$
where $w$ and $\left(u_{l}\right)$ are i.i.d. random variables with the uniform distribution on [0, 1].
Before we proceed to prove the above results, let us make a couple of important observations that will be used below. Recall that a measurable space $(\Omega, \mathscr{B})$ is called a Borel space if there exists a one-to-one function $\varphi$ from $\Omega$ onto a Borel subset $A \subseteq$ $[0,1]$ such that both $\varphi$ and $\varphi^{-1}$ are measurable. For example, it is well known that all complete separable metric spaces and their Borel subsets are Borel spaces (see, e.g., Sect. 13.1 in [23]). The existence of the isomorphism $\varphi$ automatically implies that if we can prove the above results in the case when the elements of the sequence $\left(s_{l}\right)$ or the array $\left(s_{\left\{l, l^{\prime}\right\}}\right)$ take values in [0,1] then the same representation results hold when the elements take values in a Borel space. Similarly, other standard results for realvalued or [0,1]-valued random variables are often automatically extended to Borel spaces. For example, using the quantile transform, we can generate any real-valued random variable as a function of a uniform random variable on [0, 1] and, therefore, any random element on a Borel space can also be generated by a function of a uniform random variable on [0, 1]. Let us describe another typical measure theoretic argument that will be used several times below.

Lemma 1.4 (Coding Lemma). Suppose that a random pair $(X, Y)$ takes values in the product of a measurable space $\left(\Omega_{1}, \mathscr{B}_{1}\right)$ and a Borel space $\left(\Omega_{2}, \mathscr{B}_{2}\right)$. Then, there exists a measurable function $f: \Omega_{1} \times[0,1] \rightarrow \Omega_{2}$ such that
$$
\begin{equation*}
(X, Y) \stackrel{d}{=}(X, f(X, u)), \tag{1.83}
\end{equation*}
$$
where $u$ is a uniform random variable on $[0,1]$ independent of $X$.
Rather than using the Coding Lemma itself we will often use the general ideas of conditioning and generating random variables as functions of uniform random variables on [0, 1] that are used in its proof, without repeating the same argument.

Proof. By the definition of a Borel space, one can easily reduce the general case to the case when $\Omega_{2}=[0,1]$ equipped with the Borel $\sigma$-algebra. Since in this case the regular conditional distribution $\operatorname{Pr}(x, B)$ of $Y$ given $X$ exists (see, e.g., Theorem 10.2.2 in [23]), for a fixed $x \in \Omega_{1}$, we can define by $F(x, y)=\operatorname{Pr}(x,[0, y])$ the conditional distribution function of $Y$ given $x$ and by
$$
f(x, u)=F^{-1}(x, u)=\inf \{q \in \mathbb{Q} \cap[0,1]: u \leq F(x, q)\}
$$
its quantile transformation. It is easy to see that $f$ is measurable on the product space $\Omega_{1} \times[0,1]$. If $u$ is uniform on [0,1] then, for a fixed $x \in \Omega_{1}, f(x, u)$ has the distribution $\operatorname{Pr}(x, \cdot)$ and this finishes the proof. \(\square\)

The most important way in which the exchangeability condition (1.81) will be used is to say that for any infinite subset $I \subseteq \mathbb{N}$,
$$
\begin{equation*}
\left(s_{l}\right)_{l \in I} \stackrel{d}{=}\left(s_{l}\right)_{l \geq 1} . \tag{1.84}
\end{equation*}
$$
Let us describe one immediate consequence of this simple observation. If we let
$$
\begin{equation*}
\mathscr{F}_{I}=\sigma\left(s_{l}: l \in I\right) \tag{1.85}
\end{equation*}
$$
be the $\sigma$-algebra generated by the random variables $s_{l}$ for $l \in I$ then the following holds.

Lemma 1.5. For any infinite subset $I \subseteq \mathbb{N}$ and $j \notin I$, the conditional expectations
$$
\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right)=\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\{j\}}\right)
$$
almost surely, for any bounded measurable function $f: \mathbb{R} \rightarrow \mathbb{R}$.
Proof. First, using the property (1.84) for $I \cup\{j\}$ instead of $I$ implies the equality in distribution,
$$
\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right) \stackrel{d}{=} \mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\{j\}}\right),
$$
and, therefore, the equality of the $L^{2}$-norms,
$$
\begin{equation*}
\left\|\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right)\right\|_{2}=\left\|\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\{j\}}\right)\right\|_{2} . \tag{1.86}
\end{equation*}
$$
On the other hand, $I \subseteq \mathbb{N} \backslash\{j\}$ and $\mathscr{F}_{I} \subseteq \mathscr{F}_{\mathbb{N} \backslash\{j\}}$, which implies that
$$
\mathbb{E}\left(\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right) \mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\{j\}}\right)\right)=\mathbb{E}\left(\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right)^{2}\right)=\left\|\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right)\right\|_{2}^{2} .
$$
Combining this with Eq. (1.86) yields that
$$
\begin{equation*}
\left\|\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{I}\right)-\mathbb{E}\left(f\left(s_{j}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\{j\}}\right)\right\|_{2}^{2}=0, \tag{1.87}
\end{equation*}
$$
which finishes the proof. \(\square\)

Proof (Theorem 1.6). Let us take any infinite subset $I \subseteq \mathbb{N}$ such that its complement $\mathbb{N} \backslash I$ is also infinite. By Eq. (1.84), we only need to prove the representation (1.82) for $\left(s_{l}\right)_{l \in I}$. First, we will show that, conditionally on $\left(s_{l}\right)_{l \in \mathbb{N} \backslash I}$, the random variables $\left(s_{l}\right)_{l \in I}$ are independent. This means that, given $n \geq 1$, any distinct $l_{1}, \ldots, l_{n} \in I$, and any bounded measurable functions $f_{1}, \ldots, f_{n}: \mathbb{R} \rightarrow \mathbb{R}$,
$$
\begin{equation*}
\mathbb{E}\left(\prod_{j \leq n} f_{j}\left(s_{l_{j}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right)=\prod_{j \leq n} \mathbb{E}\left(f_{j}\left(s_{l_{j}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right), \tag{1.88}
\end{equation*}
$$
or, in other words, for any $A \in \mathscr{F}_{\mathbb{N} \backslash I}$,
$$
\mathbb{E} I_{A} \prod_{j \leq n} f_{j}\left(s_{l_{j}}\right)=\mathbb{E} I_{A} \prod_{j \leq n} \mathbb{E}\left(f_{j}\left(s_{l_{j}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right) .
$$
Since $I_{A}$ and $f_{1}\left(s_{l_{1}}\right), \ldots, f_{n-1}\left(s_{l_{n-1}}\right)$ are $\mathscr{F}_{\mathbb{N} \backslash\left\{l_{n}\right\}}$-measurable, we can write
$$
\begin{aligned}
\mathbb{E} I_{A} \prod_{j \leq n} f_{j}\left(s_{l_{j}}\right) & =\mathbb{E} I_{A} \prod_{j \leq n-1} f_{j}\left(s_{l_{j}}\right) \mathbb{E}\left(f_{n}\left(s_{l_{n}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash\left\{l_{n}\right\}}\right) \\
& =\mathbb{E} I_{A} \prod_{j \leq n-1} f_{j}\left(s_{l_{j}}\right) \mathbb{E}\left(f_{n}\left(s_{l_{n}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right),
\end{aligned}
$$
where the second equality follows from Lemma 1.5. This implies that
$$
\mathbb{E}\left(\prod_{j \leq n} f_{j}\left(s_{l_{j}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right)=\mathbb{E}\left(\prod_{j \leq n-1} f_{j}\left(s_{l_{j}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right) \mathbb{E}\left(f_{n}\left(s_{l_{n}}\right) \mid \mathscr{F}_{\mathbb{N} \backslash I}\right)
$$
and Eq. (1.88) follows by induction on $n$. Let us also observe that, because of Eq. (1.84), the distribution of the array $\left(s_{l},\left(s_{j}\right)_{j \in \mathbb{N} \backslash I}\right)$ does not depend on $l \in I$. This implies that, conditionally on $\left(s_{j}\right)_{j \in \mathbb{N} \backslash I}$, the random variables $\left(s_{l}\right)_{l \in I}$ are identically distributed in addition to being independent. The product space $[0,1]^{\infty}$ with the Borel $\sigma$-algebra corresponding to the product topology is a Borel space (recall that, equipped with the usual metric, it becomes a complete separable metric space). Therefore, in order to conclude the proof, it remains to generate $X=\left(s_{l}\right)_{l \in \mathbb{N} \backslash I}$ as a function of a uniform random variable $w$ on $[0,1], X=X(w)$, and then use the argument in the Coding Lemma 1.4 to generate the sequence $\left(s_{l}\right)_{l \in I}$ as $\left(f\left(X(w), u_{l}\right)\right)_{l \in I}$, where $\left(u_{l}\right)_{l \in I}$ are i.i.d. random variables uniform on [0, 1]. This finishes the proof. \(\square\)

We are almost ready to prove the Aldous-Hoover representation in Theorem 1.5. The most important way in which the exchangeability condition (1.78) will be used is to say that, for any infinite subset $I \subseteq \mathbb{N}$,
$$
\begin{equation*}
\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \in I} \stackrel{d}{=}\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \geq 1} . \tag{1.89}
\end{equation*}
$$
Again, one important consequence of this observation will be the following. Given $j, j^{\prime} \in I$ such that $j \neq j^{\prime}$, let us now define the $\sigma$-algebra
$$
\begin{equation*}
\mathscr{F}_{I}\left(j, j^{\prime}\right)=\sigma\left(s_{\left\{l, l^{\prime}\right\}}: l, l^{\prime} \in I,\left\{l, l^{\prime}\right\} \neq\left\{j, j^{\prime}\right\}\right) . \tag{1.90}
\end{equation*}
$$

In other words, this $\sigma$-algebra is generated by all elements $s_{\left\{l, l^{\prime}\right\}}$ with both indices $l$ and $l^{\prime}$ in $I$, excluding $s_{\left\{j, j^{\prime}\right\}}$. The following analogue of Lemma 1.5 holds.

Lemma 1.6. For any infinite subset $I \subseteq \mathbb{N}$ and any $j, j^{\prime} \in I$ such that $j \neq j^{\prime}$, the conditional expectations
$$
\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{I}\left(j, j^{\prime}\right)\right)=\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right)
$$
almost surely, for any bounded measurable function $f: \mathbb{R} \rightarrow \mathbb{R}$.
Proof. The proof is almost identical to the proof of Lemma 1.5. The property (1.89) implies the equality in distribution,
$$
\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{I}\left(j, j^{\prime}\right)\right) \stackrel{d}{=} \mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right),
$$
and, therefore, the equality of the $L^{2}$-norms,
$$
\left\|\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{I}\left(j, j^{\prime}\right)\right)\right\|_{2}=\left\|\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right)\right\|_{2} .
$$
On the other hand, since $\mathscr{F}_{I}\left(j, j^{\prime}\right) \subseteq \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)$, as in Eq. (1.87), this implies that
$$
\left\|\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{I}\left(j, j^{\prime}\right)\right)-\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right)\right\|_{2}^{2}=0,
$$
which finishes the proof. \(\square\)

Proof (Theorem 1.5). Let us take an infinite subset $I \subseteq \mathbb{N}$ such that its complement $\mathbb{N} \backslash I$ is also infinite. By Eq. (1.89), we only need to prove the representation (1.80) for $\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \in I}$. For each $j \in I$, let us consider the array
$$
\begin{equation*}
S_{j}=\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \in(\mathbb{N} \backslash I) \cup\{j\}}=\left(s_{\{j, j\}},\left(s_{\{j, l\}}\right)_{l \in \mathbb{N} \backslash I},\left(s_{\left\{l, l^{\prime}\right\}}\right)_{l, l^{\prime} \in \mathbb{N} \backslash I}\right) . \tag{1.91}
\end{equation*}
$$
It is obvious that the weak exchangeability (1.79) implies that the sequence $\left(S_{j}\right)_{j \in I}$ is exchangeable, since any permutation $\pi$ of finitely many indices from $I$ in the array (1.79) results in the corresponding permutation of the sequence $\left(S_{j}\right)_{j \in I}$. We can view each array $S_{j}$ as an element of the Borel space $[0,1]^{\infty}$ and de Finetti's Theorem 1.6 implies that
$$
\begin{equation*}
\left(S_{j}\right)_{j \in I} \stackrel{d}{=}\left(X\left(w, u_{j}\right)\right)_{j \in I} \tag{1.92}
\end{equation*}
$$
for some measurable function $X$ on $[0,1]^{2}$ taking values in the space of such arrays. Next, we will show that, conditionally on the sequence $\left(S_{j}\right)_{j \in I}$, the off-diagonal elements $s_{\left\{j, j^{\prime}\right\}}$ for $j, j^{\prime} \in I, j \neq j^{\prime}$, are independent and, moreover, the conditional distribution of $s_{\left\{j, j^{\prime}\right\}}$ depends only on $S_{j}$ and $S_{j^{\prime}}$. This means that if we consider the $\sigma$-algebras
$$
\begin{equation*}
\mathscr{F}=\sigma\left(\left(S_{j}\right)_{j \in I}\right), \mathscr{F}_{j, j^{\prime}}=\sigma\left(S_{j}, S_{j^{\prime}}\right) \text { for } j, j^{\prime} \in I, j \neq j^{\prime}, \tag{1.93}
\end{equation*}
$$
then we would like to show that, for any finite set $\mathscr{C}$ of indices $\left\{l, l^{\prime}\right\}$ for $l, l^{\prime} \in I$ such that $l \neq l^{\prime}$ and any bounded measurable functions $f_{l, l^{\prime}}$ corresponding to the indices $\left\{l, l^{\prime}\right\} \in \mathscr{C}$, we have
$$
\begin{equation*}
\mathbb{E}\left(\prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mid \mathscr{F}\right)=\prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}} \mathbb{E}\left(f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mid \mathscr{F}_{l, l^{\prime}}\right) . \tag{1.94}
\end{equation*}
$$
Notice that the definitions (1.90) and (1.93) imply that $\mathscr{F}_{j, j^{\prime}}=\mathscr{F}_{(\mathbb{N} \backslash I) \cup\left\{j, j^{\prime}\right\}}\left(j, j^{\prime}\right)$, since all the elements $s_{\left\{l, l^{\prime}\right\}}$ with both indices in $(\mathbb{N} \backslash I) \cup\left\{j, j^{\prime}\right\}$, except for $s_{\left\{j, j^{\prime}\right\}}$, appear as one of the coordinates in the arrays $S_{j}$ or $S_{j^{\prime}}$. Therefore, by Lemma 1.6,
$$
\begin{equation*}
\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{j, j^{\prime}}\right)=\mathbb{E}\left(f\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right) . \tag{1.95}
\end{equation*}
$$
Let us fix any $\left\{j, j^{\prime}\right\} \in \mathscr{C}$, let $\mathscr{C}^{\prime}=\mathscr{C} \backslash\left\{\left\{j, j^{\prime}\right\}\right\}$ and consider an arbitrary set $A \in \mathscr{F}$. Since $I_{A}$ and $f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right)$ for $\left\{l, l^{\prime}\right\} \in \mathscr{C}^{\prime}$ are $\mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)$-measurable,
$$
\begin{aligned}
& \mathbb{E} I_{A} \prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}^{\prime}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) f_{j, j^{\prime}}\left(s_{\left\{j, j^{\prime}\right\}}\right) \\
& \quad=\mathbb{E}\left(I_{A} \prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}^{\prime}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mathbb{E}\left(f_{j, j^{\prime}}\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{\mathbb{N}}\left(j, j^{\prime}\right)\right)\right) \\
& \quad=\mathbb{E}\left(I_{A} \prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}^{\prime}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mathbb{E}\left(f_{j, j^{\prime}}\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{j, j^{\prime}}\right)\right),
\end{aligned}
$$
where the second equality follows from Eq. (1.95). Since $\mathscr{F}_{j, j^{\prime}} \subseteq \mathscr{F}$, this implies that
$$
\mathbb{E}\left(\prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mid \mathscr{F}\right)=\mathbb{E}\left(\prod_{\left\{l, l^{\prime}\right\} \in \mathscr{C}^{\prime}} f_{l, l^{\prime}}\left(s_{\left\{l, l^{\prime}\right\}}\right) \mid \mathscr{F}\right) \mathbb{E}\left(f_{j, j^{\prime}}\left(s_{\left\{j, j^{\prime}\right\}}\right) \mid \mathscr{F}_{j, j^{\prime}}\right)
$$
and Eq. (1.94) follows by induction on the cardinality of $\mathscr{C}$. By the argument in the Coding Lemma 1.4, Eq. (1.94) implies that, conditionally on $\mathscr{F}$, we can generate
$$
\begin{equation*}
\left(s_{\left\{j, j^{\prime}\right\}}\right)_{j \neq j^{\prime} \in I} \stackrel{d}{=}\left(h\left(S_{j}, S_{j^{\prime}}, x_{\left\{j, j^{\prime}\right\}}\right)\right)_{j \neq j^{\prime} \in I}, \tag{1.96}
\end{equation*}
$$
for some measurable function $h$ and i.i.d. uniform random variables $x_{\left\{j, j^{\prime}\right\}}$ on [0, 1]. The reason why the function $h$ can be chosen to be the same for all $\left\{j, j^{\prime}\right\}$ is because, by symmetry, the distribution of $\left(S_{j}, S_{j^{\prime}}, S_{\left\{j, j^{\prime}\right\}}\right)$ does not depend on $\left\{j, j^{\prime}\right\}$ and the conditional distribution of $s_{\left\{j, j^{\prime}\right\}}$ given $S_{j}$ and $S_{j^{\prime}}$ does not depend on $\left\{j, j^{\prime}\right\}$. Also, the arrays $\left(S_{j}, S_{j^{\prime}}, S_{\left\{j, j^{\prime}\right\}}\right)$ and $\left(S_{j^{\prime}}, S_{j}, S_{\left\{j, j^{\prime}\right\}}\right)$ are equal in distribution and, therefore, the function $h$ is symmetric in the coordinates $S_{j}$ and $S_{j^{\prime}}$. Finally, let us recall Eq. (1.92) and define the function
$$
f\left(w, u_{j}, u_{j^{\prime}}, x_{\left\{j, j^{\prime}\right\}}\right)=h\left(X\left(w, u_{j}\right), X\left(w, u_{j^{\prime}}\right), x_{\left\{j, j^{\prime}\right\}}\right),
$$
which is, obviously, symmetric in $u_{j}$ and $u_{j^{\prime}}$. Then, the Eqs. (1.92) and (1.96) imply that
$$
\left(\left(S_{j}\right)_{j \in I},\left(s_{\left\{j, j^{\prime}\right\}}\right)_{j \neq j^{\prime} \in I}\right) \stackrel{d}{=}\left(\left(X\left(w, u_{j}\right)\right)_{j \in I},\left(f\left(w, u_{j}, u_{j^{\prime}}, x_{\left\{j, j^{\prime}\right\}}\right)\right)_{j \neq j^{\prime} \in I}\right) .
$$
In particular, if we denote by $g$ the first coordinate of the map $X$ corresponding to the element $s_{\{j, j\}}$ in the array $S_{j}$ in Eq. (1.91), this proves that
$$
\left(\left(s_{\{j, j\}}\right)_{j \in I},\left(s_{\left\{j, j^{\prime}\right\}}\right)_{j \neq j^{\prime} \in I}\right) \stackrel{d}{=}\left(\left(g\left(w, u_{j}\right)\right)_{j \in I},\left(f\left(w, u_{j}, u_{j^{\prime}}, x_{\left\{j, j^{\prime}\right\}}\right)\right)_{j \neq j^{\prime} \in I}\right) .
$$
Recalling Eq. (1.89) finishes the proof of the representation (1.80). \(\square\)

\subsection*{1.5 The Dovbysh-Sudakov Representation}

Let us consider an infinite symmetric random array $R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$, which is weakly exchangeable in the sense defined in Eq. (1.78) and positive definite with probability one, where by positive definite we will always mean nonnegative definite. Such weakly exchangeable positive definite arrays are called Gram-de Finetti arrays. It turns out that all such arrays are generated very similarly to the overlap matrix (1.60) in the Sherrington-Kirkpatrick model, except, in general, one can also add some nonnegative sequence on the diagonal. Let $H$ be the Hilbert space $L^{2}([0,1], d v)$, where $d v$ denotes the Lebesgue measure on [ 0,1 ].

Theorem 1.7 (Dovbysh-Sudakov). There exists a random probability measure $\eta$ on $H \times \mathbb{R}^{+}$such that the array $R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ is equal in distribution to
$$
\begin{equation*}
\left(h_{l} \cdot h_{l^{\prime}}+a_{l} \delta_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}, \tag{1.97}
\end{equation*}
$$
where, conditionally on $\eta,\left(h_{l}, a_{l}\right)_{l \geq 1}$ is a sequence of i.i.d. random variables with the distribution $\eta$ and $h \cdot h^{\prime}$ denotes the scalar product on $H$.

In particular, the marginal $G$ of $\eta$ on $H$ can be used to generate the sequence $\left(h_{l}\right)$ and the off-diagonal elements of the array $R$. In the case of the overlap array in Sect. 1.3, we called this $G$ the asymptotic Gibbs measure. Let us recall that a random measure $\eta=\eta(\omega, A)$ is a function of a generic point $\omega \in \Omega$ for some probability space $(\Omega, \mathscr{F}, \operatorname{Pr})$ and a measurable set $A$, in this case, a Borel set in $H \times \mathbb{R}^{+}$, such that for a fixed $\omega, \eta(\omega, \cdot)$ is a probability measure and for a fixed $A, \eta(\cdot, A)$ is a measurable function on $\Omega$. If we denote by $\mathscr{P}\left(H \times \mathbb{R}^{+}\right)$the space of all probability measures on $H \times \mathbb{R}^{+}$equipped with the topology of weak convergence, then it is well known that the measurable functions on $(\Omega, \mathscr{F})$ with values in the space $\mathscr{P}\left(H \times \mathbb{R}^{+}\right)$coincide with random measures in the above sense (see, e.g., Lemma 1.37 and Theorem A2.3 in [31]).

Proof (Theorem 1.7). Since the array $R$ is positive definite, conditionally on $R$, we can generate a Gaussian vector $g$ in $\mathbb{R}^{\mathbb{N}}$ with the covariance equal to $R$. Now, also conditionally on $R$, let $\left(g_{i}\right)_{i \geq 1}$ be independent copies of $g$. If, for each $i \geq 1$, we denote the coordinates of $g_{i}$ by $g_{l, i}$ for $l \geq 1$, then, since the array $R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ is weakly exchangeable, it should be obvious that the array $\left(g_{l, i}\right)_{l, i \geq 1}$ is exchangeable in the sense of Eq. (1.76). By Theorem 1.4, there exists a measurable function $\sigma$ : $[0,1]^{4} \rightarrow \mathbb{R}$ such that
$$
\begin{equation*}
\left(g_{l, i}\right)_{l, i \geq 1} \stackrel{d}{=}\left(\sigma\left(w, u_{l}, v_{i}, x_{l, i}\right)\right)_{l, i \geq 1}, \tag{1.98}
\end{equation*}
$$
where $w,\left(u_{l}\right),\left(v_{i}\right),\left(x_{l, i}\right)$ are i.i.d. random variables with the uniform distribution on $[0,1]$. By the strong law of large numbers (applied conditionally on $R$ ), for any $l, l^{\prime} \geq 1$,
$$
\frac{1}{n} \sum_{i=1}^{n} g_{l, i} g_{l^{\prime}, i} \rightarrow R_{l, l^{\prime}}
$$
almost surely as $n \rightarrow \infty$. Similarly, by the strong law of large numbers (now applied conditionally on $w$ and $\left(u_{l}\right)_{l \geq 1}$ ),
$$
\frac{1}{n} \sum_{i=1}^{n} \sigma\left(w, u_{l}, v_{i}, x_{l, i}\right) \sigma\left(w, u_{l^{\prime}}, v_{i}, x_{l^{\prime}, i}\right) \rightarrow \mathbb{E}^{\prime} \sigma\left(w, u_{l}, v_{1}, x_{l, 1}\right) \sigma\left(w, u_{l^{\prime}}, v_{1}, x_{l^{\prime}, 1}\right)
$$
almost surely, where $\mathbb{E}^{\prime}$ denotes the expectation with respect to the random variables $v_{1}$ and $\left(x_{l, 1}\right)_{l \geq 1}$. Therefore, Eq. (1.98) implies that
$$
\begin{equation*}
\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(\mathbb{E}^{\prime} \sigma\left(w, u_{l}, v_{1}, x_{l, 1}\right) \sigma\left(w, u_{l^{\prime}}, v_{1}, x_{l^{\prime}, 1}\right)\right)_{l, l^{\prime} \geq 1} . \tag{1.99}
\end{equation*}
$$
If we denote
$$
\sigma^{(1)}(w, u, v)=\int \sigma(w, u, v, x) d x, \sigma^{(2)}(w, u, v)=\int \sigma(w, u, v, x)^{2} d x
$$
then the off-diagonal and diagonal elements on the right-hand side of Eq. (1.99) are given by
$$
\int \sigma^{(1)}\left(w, u_{l}, v\right) \sigma^{(1)}\left(w, u_{l^{\prime}}, v\right) d v \text { and } \int \sigma^{(2)}\left(w, u_{l}, v\right) d v
$$
correspondingly. Notice that, for almost all $w$ and $u$, the function $v \rightarrow \sigma^{(1)}(w, u, v)$ is in $H=L^{2}([0,1], d v)$, since
$$
\int \sigma^{(1)}(w, u, v)^{2} d v \leq \int \sigma^{(2)}(w, u, v) d v
$$
and, by Eq. (1.99), the right-hand side is equal in distribution to $R_{1,1}$. Therefore, if we denote
$$
h_{l}=\sigma^{(1)}\left(w, u_{l}, \cdot\right), a_{l}=\int \sigma^{(2)}\left(w, u_{l}, v\right) d v-h_{l} \cdot h_{l},
$$
then Eq. (1.99) becomes
$$
\begin{equation*}
\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(h_{l} \cdot h_{l^{\prime}}+a_{l} \delta_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} . \tag{1.100}
\end{equation*}
$$
It remains to observe that $\left(h_{l}, a_{l}\right)_{l \geq 1}$ is an i.i.d. sequence on $H \times \mathbb{R}^{+}$from the random measure $\eta=\eta(w)$ given by the image of the Lebesgue measure $d u$ on [0,1] by the map
$$
u \rightarrow\left(\sigma^{(1)}(w, u, \cdot), \int \sigma^{(2)}(w, u, v) d v-\int \sigma^{(1)}(w, u, v) \sigma^{(1)}(w, u, v) d v\right)
$$
This finishes the proof. \(\square\)

Let us now suppose that there is equality instead of equality in distribution in Eq. (1.97), i.e. the array $R$ is generated by an i.i.d. sample ( $h_{l}, a_{l}$ ) from the random measure $\eta$. To complete the picture, let us show that one can reconstruct $\eta$, up to an orthogonal transformation of its marginal on $H$, as a measurable function of the array $R$ itself, with values in the set $\mathscr{P}\left(H \times \mathbb{R}^{+}\right)$of all probability measures on $H \times \mathbb{R}^{+}$equipped with the topology of weak convergence.

Lemma 1.7. There exists a measurable function $\eta^{\prime}=\eta^{\prime}(R)$ of the array $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ with values in $\mathscr{P}\left(H \times \mathbb{R}^{+}\right)$such that $\eta^{\prime}=\eta \circ(U, \mathrm{id})^{-1}$ almost surely for some orthogonal operator $U$ on $H$ that depends on the sequence $\left(h_{l}\right)_{l \geq 1}$.

Proof. Let us begin by showing that the norms $\left\|h_{l}\right\|$ can be reconstructed almost surely from the array $R$. Consider a sequence $\left(g_{l}\right)$ on $H$ such that $g_{l} \cdot g_{l^{\prime}}=R_{l, l^{\prime}}$ for all $l, l^{\prime} \geq 1$. In other words, $\left\|g_{l}\right\|^{2}=\left\|h_{l}\right\|^{2}+a_{l}$ and $g_{l} \cdot g_{l^{\prime}}=h_{l} \cdot h_{l^{\prime}}$ for all $l \neq l^{\prime}$. Without loss of generality, let us assume that $g_{l}=h_{l}+\sqrt{a_{l}} e_{l}$, where $\left(e_{l}\right)_{l \geq 1}$ is an orthonormal sequence orthogonal to the closed span of $\left(h_{l}\right)$. If necessary, we identify $H$ with $H \oplus H$ to choose such a sequence $\left(e_{l}\right)$. Since $\left(h_{l}\right)$ is an i.i.d. sequence from the marginal $G$ of the measure $\eta$ on $H$, with probability one, there are elements in the sequence $\left(h_{l}\right)_{l \geq 2}$ arbitrarily close to $h_{1}$ and, therefore, the length of the orthogonal projection of $h_{1}$ onto the closed span of $\left(h_{l}\right)_{l \geq 2}$ is equal to $\left\|h_{1}\right\|$. As a result, the length of the orthogonal projection of $g_{1}$ onto the closed span of $\left(g_{l}\right)_{l \geq 2}$ is also equal to $\left\|h_{1}\right\|$, and it is obvious that this length is a measurable function of the array $g_{l} \cdot g_{l^{\prime}}=R_{l, l^{\prime}}$. Similarly, we can reconstruct all the norms $\left\|h_{l}\right\|$ as measurable functions of the array $R$ and, thus, all $a_{l}=R_{l, l}-\left\|h_{l}\right\|^{2}$. Therefore,
$$
\begin{equation*}
\left(h_{l} \cdot h_{l^{\prime}}\right)_{l, l^{\prime} \geq 1} \text { and }\left(a_{l}\right)_{l \geq 1} \tag{1.101}
\end{equation*}
$$
are both measurable functions of the array $R$. Given the matrix $\left(h_{l} \cdot h_{l^{\prime}}\right)$, we can find a sequence ( $x_{l}$ ) in $H$ isometric to ( $h_{l}$ ), for example, by choosing $x_{l}$ to be in the span of the first $l$ elements of some fixed orthonormal basis. This means that all $x_{l}$ are measurable functions of $R$ and that there exists an orthogonal operator $U=U\left(\left(h_{l}\right)_{l \geq 1}\right)$ on $H$ such that
$$
\begin{equation*}
x_{l}=U h_{l} \text { for } l \geq 1 . \tag{1.102}
\end{equation*}
$$

Since $\left(h_{l}, a_{l}\right)_{l \geq 1}$ is an i.i.d. sequence from distribution $\eta$, by the strong law of large numbers for empirical measures (Theorem 11.4.1 in [23]),
$$
\frac{1}{n} \sum_{1 \leq l \leq n} \delta_{\left(h_{l}, a_{l}\right)} \rightarrow \eta \text { weakly }
$$
almost surely and, therefore, Eq. (1.102) implies that
$$
\begin{equation*}
\frac{1}{n} \sum_{1 \leq l \leq n} \delta_{\left(x_{l}, a_{l}\right)} \rightarrow \eta \circ(U, \mathrm{id})^{-1} \text { weakly } \tag{1.103}
\end{equation*}
$$
almost surely. The left-hand side is, obviously, a measurable function of the array $R$ in the space of all probability measures on $H \times \mathbb{R}^{+}$equipped with the topology of weak convergence and, therefore, as a limit, $\eta^{\prime}=\eta \circ(U, \mathrm{id})^{-1}$ is also a measurable function of $R$. This finishes the proof. \(\square\)

\section*{Chapter 2}

\section*{The Ruelle Probability Cascades}

In this chapter we will describe a remarkable family of random measures on a Hilbert space, called the Ruelle probability cascades, that play a central role in the Sherrington-Kirkpatrick model, and the first three sections will be devoted to the construction of these measures and study of their properties. We will see that they satisfy certain special invariance properties, one of which, called the Ghirlanda-Guerra identities, will serve as a key link between the Ruelle probability cascades and the Gibbs measure in the Sherrington-Kirkpatrick model. This connection will be explained in the last two sections, where it will be shown that, in a certain sense, the Ghirlanda-Guerra identities completely determine a random measure up to a functional order parameter. We will see in the next chapter that, as a consequence, the asymptotic Gibbs measures in the Sherrington-Kirkpatrick and mixed $p$-spin models can be approximated by the Ruelle probability cascades.

\subsection*{2.1 Overview of Poisson Processes}

In this section we will introduce and review several important properties of Poisson processes on a measurable space $(S, \mathscr{S})$. In the sequel, $(S, \mathscr{S})$ will always be some nice space, such as a Euclidean space $\mathbb{R}^{n}$ with the Borel $\sigma$-algebra. However, in general, it is enough to require that the diagonal $\left\{\left(s, s^{\prime}\right): s=s^{\prime}\right\}$ is measurable on the product space $S \times S$ which, in particular, implies that every singleton set $\{s\}$ in $S$ is measurable as a section of the diagonal. This condition is needed to be able to write $\mathbb{P}(X=Y)$ for a pair ( $X, Y$ ) of random variables defined on the product space. From now on, every time we consider a measurable space, we will assume that it satisfies this condition. Let us also notice that a product $S \times S^{\prime}$ of two such spaces will also satisfy this condition since $\left\{\left(s_{1}, s_{1}^{\prime}\right)=\left(s_{2}, s_{2}^{\prime}\right)\right\}=\left\{s_{1}=s_{2}\right\} \cap\left\{s_{1}^{\prime}=s_{2}^{\prime}\right\}$. Let $\mu$ and $\mu_{n}$ for $n \geq 1$ be some nonatomic (not having any atoms) measures on $\mathscr{S}$ such that
$$
\begin{equation*}
\mu=\sum_{n \geq 1} \mu_{n}, \mu_{n}(S)<\infty . \tag{2.1}
\end{equation*}
$$

For each $n \geq 1$, let $N_{n}$ be a random variable with the Poisson distribution $\Pi\left(\mu_{n}(S)\right)$ with the mean $\mu_{n}(S)$ and let $\left(X_{n l}\right)_{l \geq 1}$ be i.i.d. random variables, also independent of $N_{n}$, with the distribution
$$
\begin{equation*}
p_{n}(B)=\frac{\mu_{n}(B)}{\mu_{n}(S)} . \tag{2.2}
\end{equation*}
$$
We assume that all these random variables are independent for different $n \geq 1$. The condition that $\mu$ is nonatomic implies that $\mathbb{P}\left(X_{n l}=X_{m j}\right)=0$ if $n \neq m$ or $l \neq j$. Let us consider random sets
$$
\begin{equation*}
\Pi_{n}=\left\{X_{n 1}, \ldots, X_{n N_{n}}\right\} \text { and } \Pi=\bigcup_{n \geq 1} \Pi_{n} . \tag{2.3}
\end{equation*}
$$
The set $\Pi$ will be called a Poisson process on $S$ with the mean measure $\mu$. Let us point out a simple observation that will be used many times below that if, first, we are given the means $\mu_{n}(S)$ and distributions (2.2) that were used to generate the set (2.3), then the measure $\mu$ in Eq. (2.1) can be written as
$$
\begin{equation*}
\mu=\sum_{n \geq 1} \mu_{n}(S) p_{n} . \tag{2.4}
\end{equation*}
$$
We will show in Theorem 2.4 below that when the measure $\mu$ is $\sigma$-finite, then, in some sense, this definition of a Poisson process $\Pi$ is independent of the particular representation (2.1). However, for several reasons, it is convenient to think of the above construction as the definition of a Poisson process. First of all, it allows us to avoid any discussion about what "a random set" means and, moreover, many important properties of Poisson processes follow from it rather directly. In any case, we will show in Theorem 2.5 below that all such processes satisfy the traditional definition of a Poisson process.

One important immediate consequence of the definition in Eq. (2.3) is the Mapping Theorem. Given a Poisson process $\Pi$ on $S$ with the mean measure $\mu$ and a measurable map $f: S \rightarrow S^{\prime}$ into another measurable space $\left(S^{\prime}, \mathscr{S}^{\prime}\right)$, let us consider the image set
$$
f(\Pi)=\bigcup_{n \geq 1}\left\{f\left(X_{n 1}\right), \ldots, f\left(X_{n N_{n}}\right)\right\} .
$$
Since random variables $f\left(X_{n l}\right)$ have the distribution $p_{n} \circ f^{-1}$ on $\mathscr{S}^{\prime}$, the set $f(\Pi)$ resembles the definition (2.3) corresponding to the measure
$$
\sum_{n \geq 1} \mu_{n}(S) p_{n} \circ f^{-1}=\sum_{n \geq 1} \mu_{n} \circ f^{-1}=\mu \circ f^{-1} .
$$
Therefore, to conclude that $f(\Pi)$ is a Poisson process on $S^{\prime}$ we only need to require that this image measure is nonatomic.

Theorem 2.1 (Mapping Theorem). If $\Pi$ is a Poisson process on $S$ with the mean measure $\mu$ and $f: S \rightarrow S^{\prime}$ is such that $\mu \circ f^{-1}$ is nonatomic then $f(\Pi)$ is a Poisson process on $S^{\prime}$ with the mean measure $\mu \circ f^{-1}$.

Next, let us consider a sequence $\left(\lambda_{m}\right)$ of measures that satisfy Eq. (2.1), $\lambda_{m}=$ $\sum_{n \geq 1} \lambda_{m n}$ and $\lambda_{m n}(S)<\infty$. Let $\Pi_{m}=\cup_{n \geq 1} \Pi_{m n}$ be a Poisson process with the mean measure $\lambda_{m}$ defined as in Eq. (2.3) and suppose that all these Poisson processes are generated independently over $m \geq 1$. Since
$$
\lambda:=\sum_{m \geq 1} \lambda_{m}=\sum_{m \geq 1} \sum_{n \geq 1} \lambda_{m n}=\sum_{l \geq 1} \lambda_{m(l) n(l)}
$$
and $\Pi:=\cup_{m \geq 1} \Pi_{m}=\cup_{l \geq 1} \Pi_{m(l) n(l)}$ for any enumeration of the pairs $(m, n)$ by the indices $l \in \mathbb{N}$, we immediately get the following.

Theorem 2.2 (Superposition Theorem). If $\Pi_{m}$ for $m \geq 1$ are independent Poisson processes with the mean measures $\lambda_{m}$ then their superposition $\Pi=\cup_{m \geq 1} \Pi_{m}$ is a Poisson process with the mean measure $\lambda=\sum_{m \geq 1} \lambda_{m}$.

Another important property of Poisson processes is the Marking Theorem. Consider another measurable space $\left(S^{\prime}, \mathscr{S}^{\prime}\right)$ and let $K: S \times \mathscr{S}^{\prime} \rightarrow[0,1]$ be a transition function (a probability kernel), which means that for each $s \in S, K(s, \cdot)$ is a probability measure on $\mathscr{S}^{\prime}$ and for each $A \in \mathscr{S}^{\prime}, K(\cdot, A)$ is a measurable function on $(S, \mathscr{S})$. For each point $s \in \Pi$, let us generate a point $m(s) \in S^{\prime}$ from the distribution $K(s, \cdot)$, independently for different points $s$. The point $m(s)$ is called a marking of $s$ and a random subset of $S \times S^{\prime}$,
$$
\begin{equation*}
\Pi^{*}=\{(s, m(s)): s \in \Pi\}, \tag{2.5}
\end{equation*}
$$
is called a marked Poisson process. In other words, $\Pi^{*}=\cup_{n \geq 1} \Pi_{n}^{*}$, where
$$
\Pi_{n}^{*}=\left\{\left(X_{n 1}, m\left(X_{n 1}\right)\right), \ldots,\left(X_{n N_{n}}, m\left(X_{n N_{n}}\right)\right)\right\},
$$
and each point $\left(X_{n l}, m\left(X_{n l}\right)\right) \in S \times S^{\prime}$ is generated according to the distribution
$$
p_{n}^{*}(C)=\iint_{C} K\left(s, d s^{\prime}\right) p_{n}(d s) .
$$
Since $p_{n}^{*}$ is obviously non-atomic, by definition, this means that $\Pi^{*}$ is a Poisson process on $S \times S^{\prime}$ with the mean measure
$$
\sum_{n \geq 1} \mu_{n}(S) p_{n}^{*}(C)=\sum_{n \geq 1} \iint_{C} K\left(s, d s^{\prime}\right) \mu_{n}(d s)=\iint_{C} K\left(s, d s^{\prime}\right) \mu(d s)
$$
Therefore, the following holds.
Theorem 2.3 (Marking Theorem). The random subset $\Pi^{*}$ in Eq. (2.5) is a Poisson process on $S \times S^{\prime}$ with the mean measure
$$
\begin{equation*}
\mu^{*}(C)=\iint_{C} K\left(s, d s^{\prime}\right) \mu(d s) \tag{2.6}
\end{equation*}
$$
The above results give us several ways to generate a new Poisson process from the old one. However, in each case, the new process is generated in a way that depends
on a particular representation of its mean measure. We will now show that, when the measure $\mu$ is $\sigma$-finite, the random set $\Pi$ can be generated in a way that, in some sense, does not depend on the particular representation (2.1). This point is very important, because, often, given a Poisson process with one representation of its mean measure, we study its properties using another, more convenient, representation. Suppose that $S$ is equal to a disjoint union $\cup_{m \geq 1} S_{m}$ of sets such that $0<\mu\left(S_{m}\right)<\infty$, in which case
$$
\begin{equation*}
\mu=\left.\sum_{n \geq 1} \mu\right|_{S_{m}} \tag{2.7}
\end{equation*}
$$
is another representation of the type Eq. (2.1), where $\left.\mu\right|_{S_{m}}$ is the restriction of $\mu$ to the set $S_{m}$. The following holds.

Theorem 2.4 (Equivalence Theorem). The process $\Pi$ in Eq. (2.3) generated according to the representation (2.1) is statistically indistinguishable from a process generated using the representation (2.7).

More precisely, we will show the following. Let us denote
$$
\begin{equation*}
p_{S_{m}}(B)=\frac{\left.\mu\right|_{S_{m}}(B)}{\left.\mu\right|_{S_{m}}(S)}=\frac{\mu\left(B \cap S_{m}\right)}{\mu\left(S_{m}\right)} . \tag{2.8}
\end{equation*}
$$
We will show that, given the Poisson process $\Pi$ in Eq. (2.3) generated according to the representation (2.1), the cardinalities $N\left(S_{m}\right)=\left|\Pi \cap S_{m}\right|$ are independent random variables with the distributions $\Pi\left(\mu\left(S_{m}\right)\right)$ and, conditionally on $\left(N\left(S_{m}\right)\right)_{m \geq 1}$, each set $\Pi \cap S_{m}$ "looks like" an i.i.d. sample of size $N\left(S_{m}\right)$ from the distribution $p_{S_{m}}$. This means that, if we arrange the points in $\Pi \cap S_{m}$ in a random order, the resulting vector has the same distribution as an i.i.d. sample from the measure $p_{S_{m}}$. Moreover, conditionally on $\left(N\left(S_{m}\right)\right)_{m \geq 1}$, these vectors are independent over $m \geq 1$. This is exactly how one would generate a Poisson process using the representation (2.7). The proof of Theorem 2.4 will be based on the following two properties that usually appear as the definition of a Poisson process on $S$ with the mean measure $\mu$ :
\begin{itemize}
\item[1.] For any $A \in \mathscr{S}$, the cardinality $N(A)=|\Pi \cap A|$ has the Poisson distribution $\Pi(\mu(A))$ with the mean $\mu(A)$.
\item[2.] The cardinalities $N\left(A_{1}\right), \ldots, N\left(A_{k}\right)$ are independent, for any $k \geq 1$ and any disjoint sets $A_{1}, \ldots, A_{k} \in \mathscr{S}$.
\end{itemize}
When $\mu(A)=\infty$, it is understood that $\Pi \cap A$ is countably infinite. Usually, one starts with (i) and (ii) as the definition of a Poisson process and the set $\Pi$ constructed in Eq. (2.3) is used to demonstrate the existence of such processes, which explains the name of the following theorem.

Theorem 2.5 (Existence Theorem). The process $\Pi$ in Eq. (2.3) satisfies the properties (i) and (ii).

Proof. Given $x \geq 0$, let us denote the weights of the Poisson distribution $\Pi(x)$ with the mean $x$ by
$$
\pi_{j}(x)=\Pi(x)(\{j\})=\frac{x^{j}}{j!} e^{-x} .
$$
Consider disjoint sets $A_{1}, \ldots, A_{k}$ and let $A_{0}=\left(\cup_{i \leq k} A_{i}\right)^{c}$ be the complement of their union. Fix $m_{1}, \ldots, m_{k} \geq 0$ and let $m=m_{1}+\cdots+m_{k}$. Given any set $A$, denote $N_{n}(A)=\left|\Pi_{n} \cap A\right|$. With this notation, let us compute the probability of the event
$$
\Omega=\left\{N_{n}\left(A_{1}\right)=m_{1}, \ldots, N_{n}\left(A_{k}\right)=m_{k}\right\} .
$$
Recall that the random variables $\left(X_{n l}\right)_{l \geq 1}$ are i.i.d. with the distribution $p_{n}$ defined in Eq. (2.2) and, therefore, conditionally on $N_{n}$ in Eq. (2.3), the cardinalities $\left(N_{n}\left(A_{l}\right)\right)_{0 \leq l \leq k}$ have multinomial distribution and we can write
$$
\begin{aligned}
\mathbb{P}(\Omega) & =\sum_{j \geq 0} \mathbb{P}\left(\Omega \mid N_{n}=m+j\right) \mathbb{P}\left(N_{n}=m+j\right) \\
& =\sum_{j \geq 0} \mathbb{P}\left(\left\{N_{n}\left(A_{0}\right)=j\right\} \cap \Omega \mid N_{n}=m+j\right) \pi_{m+j}\left(\mu_{n}(S)\right) \\
& =\sum_{j \geq 0} \frac{(m+j)!}{j!m_{1}!\cdots m_{k}!} p_{n}\left(A_{0}\right)^{j} p_{n}\left(A_{1}\right)^{m_{1}} \cdots p_{n}\left(A_{k}\right)^{m_{k}} \frac{\mu_{n}(S)^{m+j}}{(m+j)!} e^{-\mu_{n}(S)} \\
& =\sum_{j \geq 0} \frac{1}{j!m_{1}!\cdots m_{k}!} \mu_{n}\left(A_{0}\right)^{j} \mu_{n}\left(A_{1}\right)^{m_{1}} \cdots \mu_{n}\left(A_{k}\right)^{m_{k}} e^{-\mu_{n}(S)} \\
& =\frac{\mu_{n}\left(A_{1}\right)^{m_{1}}}{m_{1}!} e^{-\mu_{n}\left(A_{1}\right)} \cdots \frac{\mu_{n}\left(A_{k}\right)^{m_{k}}}{m_{k}!} e^{-\mu_{n}\left(A_{k}\right)} .
\end{aligned}
$$
This means that the cardinalities $N_{n}\left(A_{l}\right)$ for $1 \leq l \leq k$ are independent random variables with the distributions $\Pi\left(\mu_{n}\left(A_{l}\right)\right)$. Since all measures $p_{n}$ are non-atomic, $\mathbb{P}\left(X_{n j}=X_{m k}\right)=0$ for any $(n, j) \neq(m, k)$. Therefore, the sets $\Pi_{n}$ are all disjoint with probability one and
$$
N(A)=|\Pi \cap A|=\sum_{n \geq 1}\left|\Pi_{n} \cap A\right|=\sum_{n \geq 1} N_{n}(A) .
$$
First of all, the cardinalities $N\left(A_{1}\right), \ldots, N\left(A_{k}\right)$ are independent, since we showed that $N_{n}\left(A_{1}\right), \ldots, N_{n}\left(A_{k}\right)$ are independent for each $n \geq 1$, and it remains to show that $N(A)$ has the Poisson distribution with the mean $\mu(A)=\sum_{n \geq 1} \mu_{n}(A)$. The partial sum $S_{m}=\sum_{n \leq m} N_{n}(A)$ has the Poisson distribution with the mean $\sum_{n \leq m} \mu_{n}(A)$ and, since $S_{m} \uparrow N(A)$, for any integer $r \geq 0$, the probability $\mathbb{P}(N(A) \leq r)$ equals
$$
\lim _{m \rightarrow \infty} \mathbb{P}\left(S_{m} \leq r\right)=\lim _{m \rightarrow \infty} \sum_{j \leq r} \pi_{j}\left(\sum_{n \leq m} \mu_{n}(A)\right)=\sum_{j \leq r} \pi_{j}(\mu(A)) .
$$
If $\mu(A)<\infty$, this shows that $N(A)$ has the distribution $\Pi(\mu(A))$. If $\mu(A)=\infty$ then $\mathbb{P}(N(A) \leq r)=0$ for all $r \geq 0$, which implies that $N(A)$ is countably infinite. \(\square\)

Proof (Theorem 2.4). First, suppose that $\mu(S)<\infty$ and suppose that the Poisson process $\Pi$ was generated as in Eq. (2.3) using some sequence of measures $\left(\mu_{n}\right)$. By Theorem 2.5, the cardinality $N=N(S)$ has the distribution $\Pi(\mu(S))$. Let us show that, conditionally on the event $\{N=n\}$, the set $\Pi$ "looks like" an i.i.d. sample of size $n$ from the distribution $p(\cdot)=\mu(\cdot) / \mu(S)$ or, more precisely, if we randomly assign labels $\{1, \ldots, n\}$ to the points in $\Pi$, the resulting vector $\left(X_{1}, \ldots, X_{n}\right)$ has the same distribution as an i.i.d. sample from $p$. Let us consider some measurable sets $B_{1}, \ldots, B_{n} \in \mathscr{S}$ and compute
$$
\begin{equation*}
\mathbb{P}_{n}\left(X_{1} \in B_{1}, \ldots, X_{n} \in B_{n}\right)=\mathbb{P}\left(X_{1} \in B_{1}, \ldots, X_{n} \in B_{n} \mid N=n\right), \tag{2.9}
\end{equation*}
$$
where we denoted by $\mathbb{P}_{n}$ the conditional probability given the event $\{N=n\}$. To use Theorem 2.5, we will reduce this case to the case of disjoint sets as follows. Let $A_{1}, \ldots, A_{k}$ be the partition of the space $S$ generated by the sets $B_{1}, \ldots, B_{n}$, obtained by taking intersections of the sets $B_{l}$ or their complements over $l \leq n$. Then, for each $l \leq n$, we can write
$$
I\left(x \in B_{l}\right)=\sum_{j \leq k} \delta_{l j} I\left(x \in A_{j}\right),
$$
where $\delta_{l j}=1$ if $B_{l} \supseteq A_{j}$ and $\delta_{l j}=0$ otherwise. In terms of these sets, Eq. (2.9) can be rewritten as
$$
\begin{align*}
& \mathbb{P}_{n}\left(X_{1} \in B_{1}, \ldots, X_{n} \in B_{n}\right)=\mathbb{E}_{n} \prod_{l \leq n} \sum_{j \leq k} \delta_{l j} I\left(X_{l} \in A_{j}\right) \\
& =\sum_{j_{1}, \ldots, j_{n} \leq k} \delta_{1 j_{1}} \cdots \delta_{n j_{n}} \mathbb{P}_{n}\left(X_{1} \in A_{j_{1}}, \ldots, X_{n} \in A_{j_{n}}\right) . \tag{2.10}
\end{align*}
$$
If we fix $j_{1}, \ldots, j_{n}$ and for $j \leq k$ let $I_{j}=\left\{l \leq n: j_{l}=j\right\}$ then
$$
\mathbb{P}_{n}\left(X_{1} \in A_{j_{1}}, \ldots, X_{n} \in A_{j_{n}}\right)=\mathbb{P}_{n}\left(X_{l} \in A_{j} \text { for all } j \leq k, l \in I_{j}\right) .
$$
If $n_{j}=\left|I_{j}\right|$ then the last event can be expressed in words by saying that, for each $j \leq k$, we observe $n_{j}$ points of the random set $\Pi$ in the set $A_{j}$ and then assign labels in $I_{j}$ to the points $\Pi \cap A_{j}$. By Theorem 2.5, the probability to observe $n_{j}$ points in each set $A_{j}$, given that $N=n$, equals
$$
\begin{aligned}
\mathbb{P}_{n}\left(N\left(A_{j}\right)=n_{j}, j \leq k\right) & =\frac{\mathbb{P}\left(N\left(A_{j}\right)=n_{j}, j \leq k\right)}{\mathbb{P}(N=n)} \\
& =\prod_{j \leq k} \frac{\mu\left(A_{j}\right)^{n_{j}}}{n_{j}!} e^{-\mu\left(A_{j}\right)} / \frac{\mu(S)^{n}}{n!} e^{-\mu(S)},
\end{aligned}
$$
while the probability to randomly assign the labels in $I_{j}$ to the points in $A_{j}$ for all $j \leq k$ is equal to $\prod_{j \leq k} n_{j}!/ n!$. Therefore,
$$
\begin{equation*}
\mathbb{P}_{n}\left(X_{1} \in A_{j_{1}}, \ldots, X_{n} \in A_{j_{n}}\right)=\prod_{j \leq k}\left(\frac{\mu\left(A_{j}\right)}{\mu(S)}\right)^{n_{j}}=\prod_{l \leq n} p\left(A_{j_{l}}\right) . \tag{2.11}
\end{equation*}
$$

If we plug this into Eq. (2.10), we get
$$
\begin{aligned}
\mathbb{P}_{n}\left(X_{1} \in B_{1}, \ldots, X_{n} \in B_{n}\right) & =\sum_{j_{1} \leq k} \delta_{1 j_{1}} p\left(A_{j_{1}}\right) \cdots \sum_{j_{n} \leq k} \delta_{n j_{n}} p\left(A_{j_{n}}\right) \\
& =p\left(B_{1}\right) \cdots p\left(B_{n}\right) .
\end{aligned}
$$
Therefore, conditionally on $\{N=n\}, X_{1}, \ldots, X_{n}$ are i.i.d. with the distribution $p$.
Now, suppose that $\mu$ is $\sigma$-finite and Eq. (2.7) holds. Consider the random sets in Eq. (2.3) and define $N\left(S_{m}\right)=\left|\Pi \cap S_{m}\right|$. By Theorem 2.5, the random variables $\left(N\left(S_{m}\right)\right)_{m \geq 1}$ are independent and have the Poisson distributions $\Pi\left(\mu\left(S_{m}\right)\right)$, and we would like to show that, conditionally on $\left(N\left(S_{m}\right)\right)_{m \geq 1}$, each set $\Pi \cap S_{m}$ can be generated as a sample of size $N\left(S_{m}\right)$ from the distribution $p_{S_{m}}=\left.\mu\right|_{S_{m}}(\cdot) / \mu\left(S_{m}\right)$, independently over $m$. This can be done by considering finitely many $m$ at a time and using exactly the same computation leading to Eq. (2.11) based on the properties proved in Theorem 2.5, with each subset $A \subseteq S_{m}$ producing a factor $p_{S_{m}}(A)$. \(\square\)

\subsection*{2.2 The Poisson-Dirichlet Processes}

In the next section we will study a special class of random measures on a Hilbert space that will be used as an approximation of the asymptotic Gibbs measures in the Sherrington-Kirkpatrick model. The key role in the construction of these measures is played by the following family of Poisson processes that we will study first. Let us consider a parameter $\zeta \in(0,1)$ and let $\Pi$ be a Poisson process on $(0, \infty)$ with the mean measure
$$
\begin{equation*}
\mu(d x)=\zeta x^{-1-\zeta} d x . \tag{2.12}
\end{equation*}
$$
Clearly, the measure $\mu$ is $\sigma$-finite, which can be seen, for example, by considering the partition $(0, \infty)=\cup_{m \geq 1} S_{m}$ with $S_{1}=[1, \infty)$ and $S_{m}=[1 / m, 1 /(m-1))$ for $m \geq 2$, since
$$
\int_{1}^{\infty} \zeta x^{-1-\zeta} d x=1<\infty .
$$
By Theorem 2.4, each cardinality $N\left(S_{m}\right)=\left|\Pi \cap S_{m}\right|$ has the Poisson distribution with the mean $\mu\left(S_{m}\right)$ and, conditionally on $N\left(S_{m}\right)$, the points in $\Pi \cap S_{m}$ are i.i.d. with the distribution $\left.\mu\right|_{S_{m}} / \mu\left(S_{m}\right)$. Therefore, by Wald's identity,
$$
\mathbb{E} \sum_{x \in \Pi \cap S_{m}} x=\mathbb{E} N\left(S_{m}\right) \int_{S_{m}} \frac{x \mu(d x)}{\mu\left(S_{m}\right)}=\int_{S_{m}} x \mu(d x)
$$
and, therefore,
$$
\begin{equation*}
\mathbb{E} \sum_{x \in \Pi} x I(x<1)=\int_{0}^{1} x \mu(d x)=\int_{0}^{1} \zeta x^{-\zeta} d x=\frac{\zeta}{1-\zeta}<\infty . \tag{2.13}
\end{equation*}
$$

This means that the sum $\sum_{x \in \Pi} x I(x<1)$ is finite with probability one and, since there are finitely many points in the set $\Pi \cap[1, \infty)$, the sum $\sum_{x \in \Pi} x$ is also finite with probability one. Since $\mu((0, \infty))=\infty, \Pi$ is countably infinite, and if we let $\left(u_{n}\right)_{n \geq 1}$ be the decreasing enumeration of points in $\Pi$ then
$$
\begin{equation*}
v_{n}=\frac{u_{n}}{\sum_{l \geq 1} u_{l}} \tag{2.14}
\end{equation*}
$$
is well defined. The sequence $\left(v_{n}\right)_{n \geq 1}$ is a random probability distribution on $\mathbb{N}$ and it is called a Poisson-Dirichlet process $P D(\zeta)$ with the parameter $\zeta \in(0,1)$. It is easy to show that all the coordinates in the decreasing enumeration $\left(u_{n}\right)_{n \geq 1}$ are random variables by expressing them in terms of the random variables in Eq. (2.3) that generate $\Pi$. Similarly to Eq. (2.13), one can show the following property of the Poisson process $\Pi$ that will be used a number of times.

Lemma 2.1. Let $\Pi$ be a Poisson process with the mean measure Eq. (2.12). Then
$$
\begin{equation*}
\mathbb{E}\left(\sum_{x \in \Pi} x\right)^{a}<\infty \text { for all } 0<a<\zeta . \tag{2.15}
\end{equation*}
$$

Proof. Since $x^{a} \leq 1+x$ for $x>0$, by Eq. (2.13),
$$
\mathbb{E}\left(\sum_{x \in \Pi} x I(x<1)\right)^{a} \leq 1+\frac{\zeta}{1-\zeta} .
$$

Using that $(x+y)^{a} \leq x^{a}+y^{a}$ we also get, as in Eq. (2.13),
$$
\mathbb{E}\left(\sum_{x \in \Pi} x I(x \geq 1)\right)^{a} \leq \mathbb{E} \sum_{x \in \Pi} x^{a} I(x \geq 1)=\int_{1}^{\infty} \zeta x^{-1-(\zeta-a)} d x<\infty
$$
for $a<\zeta$. Combining these two inequalities proves Eq. (2.15). \(\square\)

Next, we will describe what is, probably, one of the most important properties of the Poisson process with the mean measure Eq. (2.12), which is based on a special homogeneity property of this measure. Let $(S, \mathscr{S})$ be a measurable space and let
$$
\begin{equation*}
(X, Y): \Omega \rightarrow(0, \infty) \times S \tag{2.16}
\end{equation*}
$$
be a pair of random elements defined on some probability space $(\Omega, \mathscr{F}, \operatorname{Pr})$ with values in the product space $(0, \infty) \times S$. Suppose that $\mathbb{E} X^{\zeta}<\infty$ and let us define the probability measure $v_{\zeta}$ on $(S, \mathscr{S})$ by
$$
\begin{equation*}
v_{\zeta}(B)=\frac{\mathbb{E} X^{\zeta} I(Y \in B)}{\mathbb{E} X^{\zeta}} . \tag{2.17}
\end{equation*}
$$
In other words, $\nu_{\zeta}$ is the law of $Y$ on $\mathscr{S}$ under the change of density $X^{\zeta} / \mathbb{E} X^{\zeta}$. Let us consider an i.i.d. sequence $\left(X_{n}, Y_{n}\right)$ of copies of $(X, Y)$ independent of the Poisson
process $\left\{u_{n}: n \geq 1\right\}$. We will think of this sequence as the markings of points in $\Pi$ and, by the Marking Theorem, Theorem 2.3, the set $\left\{\left(u_{n}, X_{n}, Y_{n}\right): n \geq 1\right\}$ is also a Poisson process. The following observation will play a fundamental role.

Theorem 2.6. The Poisson process $\left\{\left(u_{n} X_{n}, Y_{n}\right)\right\}$ has the same mean measure as the process
$$
\begin{equation*}
\left\{\left(\left(\mathbb{E} X^{\zeta}\right)^{1 / \zeta} u_{n}, Y_{n}^{\prime}\right)\right\}, \tag{2.18}
\end{equation*}
$$
where $\left(Y_{n}^{\prime}\right)$ are i.i.d. random variables independent of $\left(u_{n}\right)$, with the distribution $v_{\zeta}$.
Proof. Suppose that $v=\operatorname{Pr} \circ(X, Y)^{-1}$ is the law of $(X, Y)$ on $(0, \infty) \times S$. Then, by the Marking Theorem 2.3, $\left\{\left(u_{n}, X_{n}, Y_{n}\right)\right\}$ is a Poisson process with the mean measure $\mu \otimes v$ on $(0, \infty) \times(0, \infty) \times S$. By the Mapping Theorem, Theorem 2.1, $\left\{\left(u_{n} X_{n}, Y_{n}\right)\right\}$ is a Poisson process with the mean measure given by the image of $\mu \otimes v_{\text {under }}$ the map $(u, x, y) \rightarrow(u x, y)$, if this image measure has no atoms. Let us compute this measure. Given two measurable sets $A \subseteq(0, \infty)$ and $B \subseteq S$, by Fubini's theorem,
$$
\begin{equation*}
\mu \otimes v(u x \in A, y \in B)=\int \mu(u: u X(\omega) \in A) I(Y(\omega) \in B) \operatorname{Pr}(d \omega) . \tag{2.19}
\end{equation*}
$$
For any $x>0$, we have the following homogeneity property:
$$
\begin{align*}
\mu(u: u x \in A) & =\int I(u x \in A) \zeta u^{-1-\zeta} d u \\
& =x^{\zeta} \int I(z \in A) \zeta z^{-1-\zeta} d z=x^{\zeta} \mu(A) \tag{2.20}
\end{align*}
$$
and, by Eqs. (2.19) and (2.17),
$$
\begin{aligned}
\mu \otimes v(u x \in A, y \in B) & =\mu(A) \int X(\omega)^{\zeta} I(Y(\omega) \in B) \operatorname{Pr}(d \omega) \\
& =\mu(A) \mathbb{E} X^{\zeta} I(Y \in B)=\mathbb{E} X^{\zeta} \mu(A) v_{\zeta}(B) .
\end{aligned}
$$
Therefore, we showed that $\left(\mathbb{E} X^{\zeta} \mu\right) \otimes v_{\zeta}$ is the mean measure of the Poisson process $\left\{\left(u_{n} X_{n}, Y_{n}\right)\right\}$, since this measure is obviously nonatomic. By the computation in Eq. (2.20), $\mathbb{E} X^{\zeta} \mu$ is also the mean measure of the process $\left\{\left(\mathbb{E} X^{\zeta}\right)^{1 / \zeta} u_{n}\right\}$ and, therefore, by the Marking Theorem, $\left(\mathbb{E} X^{\zeta} \mu\right) \otimes v_{\zeta}$ is the mean measure of the process (2.18). This finishes the proof. \(\square\)

Let us write down one immediate consequence of Theorem 2.6. In the next section we will prove a generalization of this result in the setting of the RPC, which will yield an important representation of the Parisi formula for the free energy in Chap. 3.

Lemma 2.2. If $\mathbb{E} X^{\zeta}<\infty$ then
$$
\begin{equation*}
\mathbb{E} \log \sum_{n \geq 1} u_{n} X_{n}=\mathbb{E} \log \sum_{n \geq 1} u_{n}+\frac{1}{\zeta} \log \mathbb{E} X^{\zeta} . \tag{2.21}
\end{equation*}
$$

Proof. Clearly, the equality (2.21) follows from Theorem 2.6 if we show that $\log \sum_{n \geq 1} u_{n}$ is integrable. By (2.15), the positive part is obviously integrable. To show that the negative part is integrable, let us bound
$$
\log \sum_{n \geq 1} u_{n} \geq \log u_{1}
$$
and notice that, for $t>0$, the probability $\mathbb{P}\left(\log u_{1} \leq-t\right)$ can be written as
$$
\mathbb{P}\left(u_{1} \leq e^{-t}\right)=\mathbb{P}\left(\Pi \cap\left(e^{-t}, \infty\right)=\emptyset\right)=\exp \left(-e^{\zeta t}\right),
$$
since the cardinality of $\Pi \cap\left(e^{-t}, \infty\right)$ has the Poisson distribution with the mean
$$
\int_{e^{-t}}^{\infty} \zeta x^{-1-\zeta} d x=e^{\zeta t}
$$
This implies that the negative part is integrable, which finishes the proof. \(\square\)

Let us point out a simple consequence of Eq. (2.21) that will be needed in the next section. Suppose that $Z>0$ is another random variable such that $\mathbb{E} Z^{\zeta}<\infty$ and $\left(Z_{n}\right)_{n \geq 1}$ are i.i.d. copies of $Z$, independent of all other random variables. Then,
$$
\begin{equation*}
\mathbb{E} \log \sum_{n \geq 1} u_{n} X_{n} Z_{n}=\mathbb{E} \log \sum_{n \geq 1} u_{n} Z_{n}+\frac{1}{\zeta} \log \mathbb{E} X^{\zeta} . \tag{2.22}
\end{equation*}
$$
To show this, we simply apply Eq. (2.21) to both sides and use that
$$
\frac{1}{\zeta} \log \mathbb{E}(X Z)^{\zeta}=\frac{1}{\zeta} \log \mathbb{E} X^{\zeta}+\frac{1}{\zeta} \log \mathbb{E} Z^{\zeta} .
$$
Next, we will obtain a key invariance property of the Poisson-Dirichlet process that will be based on the following special case of Theorem 2.6. Let $\left(g_{n}\right)$ be a sequence of i.i.d. standard Gaussian random variables and, given $t \in \mathbb{R}$, consider
$$
X_{n}=\exp t\left(g_{n}-t \zeta / 2\right) \text { and } Y_{n}=g_{n}-t \zeta .
$$
Since
$$
\mathbb{E} X^{\zeta}=1 \text { and } \frac{X^{\zeta}}{\mathbb{E} X^{\zeta}}=\exp \left(t \zeta g-\frac{1}{2} t^{2} \zeta^{2}\right),
$$
in this case, Eq. (2.17) becomes
$$
\begin{aligned}
v_{\zeta}(B) & =\mathbb{E} I(g-t \zeta \in B) \exp \left(t \zeta g-\frac{1}{2} t^{2} \zeta^{2}\right) \\
& =\frac{1}{\sqrt{2 \pi}} \int I(x-t \zeta \in B) \exp \left(-\frac{1}{2}(x-t \zeta)^{2}\right) d x=\mathbb{E} I(g \in B),
\end{aligned}
$$
which means that $\nu_{\zeta}=N(0,1)$ is the standard Gaussian distribution on $\mathbb{R}$. Theorem 2.6 implies that the Poisson processes
$$
\begin{equation*}
\left\{\left(u_{n} \exp t\left(g_{n}-t \zeta / 2\right), g_{n}-t \zeta\right)\right\} \text { and }\left\{\left(u_{n}, g_{n}\right)\right\} \tag{2.23}
\end{equation*}
$$
have the same mean measure. We will see below that this property will allow us to characterize the Poisson-Dirichlet process $\left(v_{n}\right)$ in Eq. (2.14). Compared with $\left(u_{n}\right)$, the sequence $\left(u_{n} \exp t\left(g_{n}-t \zeta / 2\right)\right)$ is not necessarily arranged in the decreasing order, but if we let $\pi: \mathbb{N} \rightarrow \mathbb{N}$ be a random permutation such that the sequence $\left(u_{\pi(n)} \exp t\left(g_{\pi(n)}-t \zeta / 2\right)\right)$ is also decreasing then Eq. (2.23) implies that
$$
\begin{equation*}
\left(\left(u_{\pi(n)} \exp t\left(g_{\pi(n)}-t \zeta / 2\right), g_{\pi(n)}-t \zeta\right)\right)_{n \geq 1} \stackrel{d}{=}\left(\left(u_{n}, g_{n}\right)\right)_{n \geq 1} . \tag{2.24}
\end{equation*}
$$
Let us note that $\pi: \mathbb{N} \rightarrow \mathbb{N}$ is a random bijection, since, with probability one, a process with the mean measure Eq. (2.12) has finitely many points on each interval $(\varepsilon, \infty)$ and, therefore, by Eq. (2.23), each $u_{n} \exp t\left(g_{n}-t \zeta / 2\right)$ will have a finite rank after the rearrangement. If, similarly to Eq. (2.14), we define
$$
\begin{equation*}
v_{n}^{t}=\frac{u_{n} \exp t\left(g_{n}-t \zeta / 2\right)}{\sum_{l \geq 1} u_{l} \exp t\left(g_{l}-t \zeta / 2\right)}=\frac{v_{n} \exp t g_{n}}{\sum_{l \geq 1} v_{l} \exp t g_{l}}, \tag{2.25}
\end{equation*}
$$
then Eq. (2.24) implies the Bolthausen-Sznitman invariance property for the Poisson-Dirichlet process $P D(\zeta)$,
$$
\begin{equation*}
\left(\left(v_{\pi(n)}^{t}, g_{\pi(n)}-t \zeta\right)\right)_{n \geq 1} \stackrel{d}{=}\left(\left(v_{n}, g_{n}\right)\right)_{n \geq 1} . \tag{2.26}
\end{equation*}
$$
We will show that this invariance property, indeed, characterizes the Poisson-Dirichlet process $\left(v_{n}\right)$. However, in anticipation of a more complex situation considered in the next section and in order to make a connection to random measures on a Hilbert space, it will be instructive to associate $\left(v_{n}\right)$ with a random measure $G$ supported on some fixed orthonormal sequence $\left(e_{n}\right)$ in a Hilbert space $H$ by letting
$$
\begin{equation*}
G\left(e_{n}\right)=v_{n} . \tag{2.27}
\end{equation*}
$$
We will also view the i.i.d. standard Gaussian sequence $\left(g_{n}\right)$ as a Gaussian process ( $g\left(e_{n}\right)$ ) indexed by the sequence ( $e_{n}$ ) with the covariance matrix given by the Gram matrix
$$
\begin{equation*}
\mathbb{E} g\left(e_{n}\right) g\left(e_{m}\right)=e_{n} \cdot e_{m}=\delta_{n m} . \tag{2.28}
\end{equation*}
$$
Of course, the geometric structure of the measure $G$ is very simple and all the information is contained in the weights $\left(v_{n}\right)$. We can think of the sequence in Eq. (2.25) as the weights of another random measure $G_{t}$ obtained from $G$ by the random change of density proportional to $\exp t g\left(e_{n}\right)$,
$$
\begin{equation*}
G_{t}\left(e_{n}\right)=\frac{G\left(e_{n}\right) \exp \operatorname{tg}\left(e_{n}\right)}{\sum_{l \geq 1} G\left(e_{l}\right) \exp \operatorname{tg}\left(e_{l}\right)}=v_{n}^{t} . \tag{2.29}
\end{equation*}
$$

By Eq. (2.26), the weights of this new random measure after the rearrangement in the decreasing order are equal in distribution to the weights of $G$ also arranged in the decreasing order. This does not mean that the random measures $G$ and $G_{t}$ on the Hilbert space $H$ are equal in distribution exactly because $G\left(e_{n}\right)$ were arranged in the decreasing order from the beginning while $G_{t}\left(e_{n}\right)$ were not. However, notice that they are equal in distribution up to a random orthogonal transformation on $H$ which sends $e_{\pi(n)}$ to $e_{n}$ since this would again assign the $n$th largest weight in $G_{t}$ to $e_{n}$. Let us write down what the invariance (2.26) means for these measures. Let us denote by $\left(\sigma^{l}\right)_{l \geq 1}$ an i.i.d. sample either from the measure $G$ or $G_{t}$ and let
$$
\begin{equation*}
R_{l, l^{\prime}}=\sigma^{l} \cdot \sigma^{l^{\prime}}=I\left(\sigma^{l}=\sigma^{l^{\prime}}\right) \tag{2.30}
\end{equation*}
$$
be the scalar product, or overlap, of $\sigma^{l}$ and $\sigma^{l^{\prime}}$. Again, because of the trivial geometric structure of $G$, the overlap simply describes whether two points are equal or not. Let us denote by $\langle\cdot\rangle$ the average with respect to the product measure $G^{\otimes \infty}$, which means that for any $n \geq 1$ and any (possibly random) function $f=f\left(\sigma^{1}, \ldots, \sigma^{n}\right)$,
$$
\begin{equation*}
\langle f\rangle=\sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(e_{j_{1}}, \ldots, e_{j_{n}}\right) G\left(e_{j_{1}}\right) \cdots G\left(e_{j_{n}}\right) . \tag{2.31}
\end{equation*}
$$
Similarly, let us denote by $\langle\cdot\rangle_{t}$ the average with respect to $G_{t}^{\otimes \infty}$,
$$
\begin{equation*}
\langle f\rangle_{t}=\sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(e_{j_{1}}, \ldots, e_{j_{n}}\right) G_{t}\left(e_{j_{1}}\right) \cdots G_{t}\left(e_{j_{n}}\right) . \tag{2.32}
\end{equation*}
$$
Then the invariance property in Eq. (2.26) implies the following.
Lemma 2.3. For any $n \geq 1$, any integers $k_{1}, \ldots, k_{n} \geq 0$, and any bounded function $f$ of the overlaps $R^{n}:=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$,
$$
\begin{equation*}
\mathbb{E}\left\langle f\left(R^{n}\right) \prod_{l \leq n}\left(g\left(\sigma^{l}\right)-t \zeta\right)^{k_{l}}\right\rangle_{t}=\mathbb{E}\left\langle f\left(R^{n}\right) \prod_{l \leq n} g\left(\sigma^{l}\right)^{k_{l}}\right\rangle . \tag{2.33}
\end{equation*}
$$
In fact, Eq. (2.33) is nothing but an artificial reformulation of the invariance property (2.26) in terms of the measure $G$. The geometric nature of $G$ as a measure on a Hilbert space also allows us to include the information about the overlaps $\left(R_{l, l^{\prime}}\right)$ in Eq. (2.30) in a rather trivial way. In the next section we will increase the complexity and the corresponding result will become less trivial and much more interesting.

Proof. This should be almost obvious from the invariance property (2.26) by writing down the following formal computation:
$$
\begin{aligned}
& \mathbb{E} \sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(\left(e_{j_{l}} \cdot e_{j_{l^{\prime}}}\right)\right) \prod_{l \leq n}\left(g\left(e_{j_{l}}\right)-t \zeta\right)^{k_{l}} G_{t}\left(e_{j_{l}}\right) \\
& \quad=\mathbb{E} \sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(\left(e_{\pi\left(j_{l}\right)} \cdot e_{\pi\left(j_{l^{\prime}}\right)}\right)\right) \prod_{l \leq n}\left(g\left(e_{\pi\left(j_{l}\right)}\right)-t \zeta\right)^{k_{l}} G_{t}\left(e_{\pi\left(j_{l}\right)}\right)
\end{aligned}
$$
$$
\begin{aligned}
& =\mathbb{E} \sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(\left(e_{j_{l}} \cdot e_{j_{l^{\prime}}}\right)\right) \prod_{l \leq n}\left(g\left(e_{\pi\left(j_{l}\right)}\right)-t \zeta\right)^{k_{l}} G_{t}\left(e_{\pi\left(j_{l}\right)}\right) \\
& =\mathbb{E} \sum_{j_{1}, \ldots, j_{n} \geq 1} f\left(\left(e_{j_{l}} \cdot e_{j_{l^{\prime}}}\right)\right) \prod_{l \leq n} g\left(e_{j_{l}}\right)^{k_{l}} G\left(e_{j_{l}}\right) .
\end{aligned}
$$
The first equality holds because the permutation $\pi$ is a bijection, in the second equality we used that $e_{j} \cdot e_{j^{\prime}}=e_{\pi(j)} \cdot e_{\pi\left(j^{\prime}\right)}$ and, finally, the last equality follows from Eq. (2.26). Of course, we implicitly used the fact that all the series are absolutely summable and that we can interchange the expected value with the sum in order to apply the invariance property (2.26) term by term. This is, indeed, the case, since $f$ is bounded and
$$
\mathbb{E} \prod_{l \leq n}\left|g\left(e_{\pi\left(j_{l}\right)}\right)-t \zeta\right|^{k_{l}} G_{t}\left(e_{\pi\left(j_{l}\right)}\right)=\mathbb{E} \prod_{l \leq n}\left|g\left(e_{j_{l}}\right)\right|^{k_{l}} G\left(e_{j_{l}}\right) \leq c \mathbb{E} \prod_{l \leq n} G\left(e_{j_{l}}\right)
$$
for some constant $c=c\left(k_{1}, \ldots, k_{n}\right)$, where the equality follows from Eq. (2.26) and the inequality follows by bounding the expectation in the Gaussian random variables ( $g\left(e_{l}\right)$ ) using, for example, Hölder's inequality. \(\square\)

Let us now set $k_{1}=1$ and $k_{2}=\ldots=k_{n}=0$. In this case, the right-hand side of Eq. (2.33) is zero by averaging $g\left(\sigma^{1}\right)$ first (since the measure does not depend on the Gaussian sequence) and the left-hand side can be computed using the Gaussian integration by parts formula in Lemma 1.2. Using the fact that, by Eqs. (2.28) and (2.30), $\mathbb{E} g\left(\sigma^{l}\right) g\left(\sigma^{l^{\prime}}\right)=R_{l, l^{\prime}}$,
$$
\begin{aligned}
\mathbb{E}\left\langle f\left(R^{n}\right)\left(g\left(\sigma^{1}\right)-t \zeta\right)\right\rangle_{t} & =t \mathbb{E}\left\langle f\left(R^{n}\right)\left(\sum_{l=1}^{n} R_{1, l}-\zeta-n R_{1, n+1}\right)\right\rangle_{t} \\
& =t \mathbb{E}\left\langle f\left(R^{n}\right)\left(\sum_{l=1}^{n} R_{1, l}-\zeta-n R_{1, n+1}\right)\right\rangle,
\end{aligned}
$$
where in the second line we replaced the average with respect to $G_{t}$ by the average with respect to $G$ using Eq. (2.33) with all $k_{l}=0$ or, in other words, using that, by Eq. (2.26), the weights $\left(v_{\pi(n)}^{t}\right)$ and $\left(v_{n}\right)$ are equal in distribution. Equating this to zero and using that $R_{1,1}=1$, we get
$$
\mathbb{E}\left\langle f\left(R^{n}\right) R_{1, n+1}\right\rangle=\frac{1-\zeta}{n} \mathbb{E}\left\langle f\left(R^{n}\right)\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f\left(R^{n}\right) R_{1, l}\right\rangle .
$$
In particular, recalling Eq. (2.30), the choice of $n=1$ and $f=1$ gives that
$$
\begin{equation*}
\mathbb{E}\left\langle R_{1,2}\right\rangle=\mathbb{E}\left\langle I\left(\sigma^{1}=\sigma^{2}\right)\right\rangle=\mathbb{E} \sum_{j \geq 1} v_{j}^{2}=1-\zeta . \tag{2.34}
\end{equation*}
$$

Substituting $\mathbb{E}\left\langle R_{1,2}\right\rangle$ for $1-\zeta$ in the above equation, we proved that the overlaps Eq. (2.30) of the sample from the measure $G$ defined in Eq. (2.27) satisfy the Ghirlanda-Guerra identities.

Theorem 2.7. For any $n \geq 1$ and any function $f$ of the overlaps $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$,
$$
\begin{equation*}
\mathbb{E}\left\langle f R_{1, n+1}\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}\right\rangle . \tag{2.35}
\end{equation*}
$$
Equation (2.35) is the first appearance of the Ghirlanda-Guerra identities that will play a central role in the Sherrington-Kirkpatrick model. In this setting, they are sometimes called the Ghirlanda-Guerra identities for the Poisson-Dirichlet process $P D(\zeta)$. We will see that even in more complicated situations these identities contain almost all of the information about a random measure on a Hilbert space that satisfies them. Here, the structure of the measure is very simple, since $G$ is supported on an orthonormal sequence $\left(e_{n}\right)$, so we only need to show that the identities uniquely determine the distribution of the weights $v_{n}=G\left(e_{n}\right)$. Since the identities (2.35) themselves do not depend on the parameter $\zeta$, we need to specify $\zeta$ via Eq. (2.34).

Theorem 2.8. If Eqs. (2.34) and (2.35) hold then the decreasing enumeration of the weights $\left(v_{n}\right)_{n \geq 1}$ of the measure $G$ is a Poisson-Dirichlet process $P D(\zeta)$.

We will prove this by showing that the identities (2.34) and (2.35) uniquely determine all the quantities
$$
\begin{equation*}
S\left(n_{1}, \ldots, n_{k}\right)=\mathbb{E} \sum_{j \geq 1} v_{j}^{n_{1}} \cdots \sum_{j \geq 1} v_{j}^{n_{k}}, \tag{2.36}
\end{equation*}
$$
for all $k \geq 1$ and all $n_{1}, \ldots, n_{k} \geq 1$. To see this, let us express Eq. (2.36) in terms of the overlaps. Let $n=n_{1}+\ldots+n_{k}$ and let us partition the set $\{1, \ldots, n\}$ into some subsets $\left(I_{j}\right)_{j \leq k}$ with the cardinalities $\left(n_{j}\right)_{j \leq k}$. For $l, l^{\prime} \leq n$, let us write $l \sim l^{\prime}$ if and only if $l$ and $l^{\prime}$ belong to the same set $I_{j}$ and let
$$
f\left(R^{n}\right)=\prod_{1 \leq l \sim l^{\prime} \leq n} I\left(\sigma^{l}=\sigma^{l^{\prime}}\right)
$$
be the indicator of the event that any two replicas with indices in the same partition set are equal. With this choice of $f$, it is obvious that
$$
\begin{equation*}
S\left(n_{1}, \ldots, n_{k}\right)=\mathbb{E}\left\langle f\left(R^{n}\right)\right\rangle . \tag{2.37}
\end{equation*}
$$
Without loss of generality, let us assume that $1 \in I_{1}$, in which case, similarly,
$$
\begin{equation*}
\mathbb{E}\left\langle f R_{1, n+1}\right\rangle=\mathbb{E}\left\langle f I\left(\sigma^{1}=\sigma^{n+1}\right)\right\rangle=S\left(n_{1}+1, \ldots, n_{k}\right) . \tag{2.38}
\end{equation*}
$$
On the other hand, Eqs. (2.34) and (2.35) imply that
$$
\mathbb{E}\left\langle f R_{1, n+1}\right\rangle=\frac{1-\zeta}{n} \mathbb{E}\langle f\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}\right\rangle .
$$

Now, notice that $f R_{1, l}=f$ if $l \in I_{1}$ and there are $n_{1}-1$ such $l$ between 2 and $n$. On the other hand, if $l$ is one of the $n_{j}$ indices in $I_{j}$ for $j \geq 2$ then multiplying $f$ by $R_{1, l}$ merges the set $I_{j}$ with the set $I_{1}$ in a sense that $f R_{1, l}$ is defined just as $f$ only with these two subsets merged into one to form a new partition of $\{1, \ldots, n\}$. Combining these observations with Eqs. (2.37) and (2.38), we obtain Talagrand's identities for the Poisson-Dirichlet process $P D(\zeta)$,
$$
\begin{equation*}
S\left(n_{1}+1, \ldots, n_{k}\right)=\frac{n_{1}-\zeta}{n} S\left(n_{1}, \ldots, n_{k}\right)+\sum_{j=2}^{k} \frac{n_{j}}{n} S\left(n_{2}, \ldots, n_{j}+n_{1}, \ldots, n_{k}\right) . \tag{2.39}
\end{equation*}
$$
Notice that the sum of the coordinates in each term on the right-hand side has been reduced by one compared to the left-hand side. Moreover, since $\sum_{j} v_{j}=1$, we can always omit any coordinate $n_{l}=1$ in the definition of $S\left(n_{1}, \ldots, n_{k}\right)$ in Eq. (2.36). Thus, using Eq. (2.39) recursively, we can express all the quantities $S\left(n_{1}, \ldots, n_{k}\right)$ in Eq. (2.36) in terms of $S(2)$, which is equal to $1-\zeta$ by Eq. (2.34). Once we know all these quantities, Theorem 2.8 is intuitively clear from the following simple consideration. Given a polynomial $P$ of one real variable, let us denote
$$
m(P)=\sum_{j \geq 1} P\left(v_{j}\right) v_{j} .
$$
Then, the quantities (2.36) determine all the joint moments
$$
\mathbb{E} m\left(P_{1}\right)^{n_{1}} \cdots m\left(P_{k}\right)^{n_{k}}
$$
for any polynomials $P_{1}, \ldots, P_{k}$, which means that they determine the joint distribution of the sequence $\left(m\left(P_{k}\right)\right)_{k \geq 1}$ for any countable collection of polynomials dense in $C\left([0,1],\|\cdot\|_{\infty}\right)$, for example, all polynomials with rational coefficients. Given the sequence $\left(m\left(P_{k}\right)\right)_{k \geq 1}$, we can reconstruct $\sum_{j \geq 1} v_{j} I\left(a<v_{j} \leq b\right)$ for any $a, b \in[0,1]$ and then reconstruct the sequence $\left(v_{j}\right)$, thus, showing that each $v_{j}$ is measurable with respect to the $\sigma$-algebra generated by $\left(m\left(P_{k}\right)\right)_{k \geq 1}$ and their joint distribution is determined by the quantities (2.36). Let us now make this intuition into a rigorous argument.

Proof (Theorem 2.8). Of course, we can think of the sequence of weights $\left(v_{j}\right)$ of the measure $G$ as an element of the compact product space $[0,1]^{\mathbb{N}}$ with the product topology, or even as an element of the compact subset $V$ of this space given by
$$
V=\left\{\left(x_{j}\right)_{j \geq 1}: \sum_{j \geq 1} x_{j} \leq 1,\left(x_{j}\right) \text { is nonincreasing }\right\} .
$$
For $n \geq 2$, let us define the function $p_{n}: V \rightarrow \mathbb{R}$ by $p_{n}\left(\left(x_{j}\right)\right)=\sum_{j \geq 1} x_{j}^{n}$. It is easy to see that all these functions are continuous on $V$ as uniform limits of continuous functions, since
$$
\left|p_{n}\left(\left(x_{j}\right)\right)-\sum_{j<m} x_{j}^{n}\right| \leq x_{m}^{n-1} \sum_{j \geq m} x_{j} \leq x_{m}^{n-1} \leq m^{-(n-1)} .
$$
(We excluded the value $n=1$ because $p_{1}$ is not continuous with respect to the product topology.) Let $\mathscr{P}$ be the family of functions on $V$ given by finite linear combinations of constants and products $p_{n_{1}} \cdots p_{n_{k}}$ for any $k \geq 1$ and $n_{1}, \ldots, n_{k} \geq 2$. Since $\mathscr{P}$ is closed under multiplication and linear combinations, it forms an algebra of continuous functions on the compact set $V$. If we can show that $\mathscr{P}$ separates points then, by the Stone-Weierstrass theorem, we can approximate any continuous function on $V$ uniformly by the functions in $\mathscr{P}$. In particular, since the projections $\pi\left(\left(x_{j}\right)\right)=x_{j}$ are continuous on $V$, this will imply that the distribution of $\left(v_{j}\right)$ is determined by the quantities in Eq. (2.36) and finish the proof. It remains to show that $\mathscr{P}$ separates points. If the sequences $\left(x_{j}\right)$ and $\left(y_{j}\right)$ in $V$ are different then the measures
$$
\mu_{x}=\sum_{j \geq 1} x_{j}^{2} \delta_{x_{j}} \text { and } \mu_{y}=\sum_{j \geq 1} y_{j}^{2} \delta_{y_{j}}
$$
on [0, 1] are also different, since for each nonzero value $x_{j}$, we can count the multiplicity of $x_{j}$ in the sequence $\left(x_{j}\right)$ by $\mu_{x}\left(x_{j}\right) / x_{j}^{2}$. Therefore, we can find a polynomial $P$ such that
$$
\sum_{j \geq 1} x_{j}^{2} P\left(x_{j}\right)=\int P d \mu_{x} \neq \int P d \mu_{y}=\sum_{j \geq 1} y_{j}^{2} P\left(y_{j}\right)
$$
and, since $\sum_{j \geq 1} x_{j}^{2} P\left(x_{j}\right)$ is in $\mathscr{P}$, this proves that $\mathscr{P}$ separates points. \(\square\)

\subsection*{2.3 The Ruelle Probability Cascades}

Using the Poisson processes introduced in the previous section, in this section we will construct a class of random measures on a separable Hilbert space $H$ that are supported on certain ultrametric sets rather than an orthonormal sequence. The points and weights of these measures will be indexed by $\mathbb{N}^{r}$ for some fixed $r \geq 1$. It will be very convenient to think of $\mathbb{N}^{r}$ as the set of leaves of a rooted tree with the vertex set
$$
\begin{equation*}
\mathscr{A}=\mathbb{N}^{0} \cup \mathbb{N} \cup \mathbb{N}^{2} \cup \ldots \cup \mathbb{N}^{r}, \tag{2.40}
\end{equation*}
$$
where $\mathbb{N}^{0}=\{\emptyset\}, \emptyset$ is the root of the tree, and each vertex $\alpha=\left(n_{1}, \ldots, n_{p}\right) \in \mathbb{N}^{p}$ for $p \leq r-1$ has children
$$
\alpha n:=\left(n_{1}, \ldots, n_{p}, n\right) \in \mathbb{N}^{p+1}
$$
for all $n \in \mathbb{N}$. Therefore, each vertex $\alpha$ is connected to the root $\emptyset$ by the path
$$
\emptyset \rightarrow n_{1} \rightarrow\left(n_{1}, n_{2}\right) \rightarrow \cdots \rightarrow\left(n_{1}, \ldots, n_{p}\right)=\alpha .
$$
We will denote all the vertices in this path by (the root is not included)
$$
\begin{equation*}
p(\alpha)=\left\{n_{1},\left(n_{1}, n_{2}\right), \ldots,\left(n_{1}, \ldots, n_{p}\right)\right\} . \tag{2.41}
\end{equation*}
$$

The identification of the index set $\mathbb{N}^{r}$ with the leaves of this infinitary tree is very important, because, even though the points in the support of the random measure we will construct will be indexed by $\alpha \in \mathbb{N}^{r}$, the construction itself will involve random variables indexed by vertices of the entire tree. In addition to fixing some $r \geq 1$, let us fix two sequences of parameters,
$$
\begin{equation*}
0<\zeta_{0}<\ldots<\zeta_{r-1}<1 \tag{2.42}
\end{equation*}
$$
and
$$
\begin{equation*}
0=q_{0}<q_{1}<\ldots<q_{r}<\infty . \tag{2.43}
\end{equation*}
$$
For each vertex $\alpha \in \mathscr{A}$, let us denote by $|\alpha|$ its distance from the root of the tree $\emptyset$, or, equivalently, the number of coordinates in $\alpha$, i.e., $\alpha \in \mathbb{N}^{|\alpha|}$. For each $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$, let $\Pi_{\alpha}$ be a Poisson process with the mean measure Eq. (2.12) with $\zeta=\zeta_{|\alpha|}$, and let us generate these processes independently for all such $\alpha$. As in the previous section, we are going to arrange all the points in $\Pi_{\alpha}$ in the decreasing order,
$$
\begin{equation*}
u_{\alpha 1}>u_{\alpha 2}>\ldots>u_{\alpha n}>\ldots, \tag{2.44}
\end{equation*}
$$
and enumerate them using the children $(\alpha n)_{n \geq 1}$ of the vertex $\alpha$. In other words, parent vertices $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$ enumerate independent Poisson processes $\Pi_{\alpha}$ and child vertices $\alpha n \in \mathscr{A} \backslash \mathbb{N}^{0}$ enumerate individual points $u_{\alpha n}$. Of course, we will not always denote child vertices by $\alpha n$, explicitly referring to their parent vertices $\alpha$, so the notation $u_{\alpha}$ will also be used for individual points for $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$. Given a vertex $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$ and the path $p(\alpha)$ in Eq. (2.41), we define
$$
\begin{equation*}
w_{\alpha}=\prod_{\beta \in p(\alpha)} u_{\beta} . \tag{2.45}
\end{equation*}
$$
Finally, for the leaf vertices $\alpha \in \mathbb{N}^{r}$ we define
$$
\begin{equation*}
v_{\alpha}=\frac{w_{\alpha}}{\sum_{\beta \in \mathbb{N}^{r}} w_{\beta}} . \tag{2.46}
\end{equation*}
$$
The sequence $\left(v_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ will represent the weights of a random measure on a Hilbert space, but, of course, we will first need to show the following.

Lemma 2.4. With probability one, the sum $\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha}<\infty$ and, hence, the sequence (2.46) is well defined.

Proof. The case $r=1$ was considered in the previous section, so we assume that $r \geq 2$. First of all, if for each parent vertex $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$ we denote
$$
\begin{equation*}
U_{\alpha}=\sum_{n \in \mathbb{N}} u_{\alpha n}=\sum_{x \in \Pi_{\alpha}} x, \tag{2.47}
\end{equation*}
$$
then, using that $w_{\alpha n}=w_{\alpha} u_{\alpha n}$ by the definition (2.45), we can write
$$
\begin{equation*}
\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha}=\sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} U_{\alpha}=\sum_{\alpha \in \mathbb{N}^{r-2}} w_{\alpha} \sum_{n \in \mathbb{N}} u_{\alpha n} U_{\alpha n} . \tag{2.48}
\end{equation*}
$$

For a fixed $\alpha \in \mathbb{N}^{r-2}$, the random variables $\left(U_{\alpha n}\right)_{n \geq 1}$ are i.i.d., since the Poisson processes $\Pi_{\alpha n}$ for $n \geq 1$ are independent and have the same mean measure Eq. (2.12) corresponding to the parameter $\zeta=\zeta_{r-1}$. By Theorem 2.6,
$$
\begin{equation*}
\sum_{n \in \mathbb{N}} u_{\alpha n} U_{\alpha n} \stackrel{d}{=} c \sum_{n \in \mathbb{N}} u_{\alpha n}=c U_{\alpha}, \tag{2.49}
\end{equation*}
$$
where $c=\left(\mathbb{E} U_{\alpha 1}^{\zeta_{r-2}}\right)^{1 / \zeta_{r-2}}$. Equation (2.15) implies that
$$
\mathbb{E} U_{\alpha 1}^{\zeta_{r-2}}=\mathbb{E}\left(\sum_{x \in \Pi_{\alpha 1}} x\right)^{\zeta_{r-2}}<\infty,
$$
since $\zeta_{r-2}<\zeta_{r-1}$ and, moreover, this quantity is the same for all $\alpha \in \mathbb{N}^{r-2}$. Since both sides of Eq. (2.49) are i.i.d. over $\alpha \in \mathbb{N}^{r-2}$ and independent of $\left(w_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-2}}$, Eqs. (2.48) and (2.49) imply that the sum $\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha}$ is finite with probability one if and only if the sum
$$
\sum_{\alpha \in \mathbb{N}^{r-2}} w_{\alpha} U_{\alpha}=\sum_{\alpha \in \mathbb{N}^{r-2}} w_{\alpha} \sum_{n \in \mathbb{N}} u_{\alpha n}=\sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha}
$$
is finite with probability one. We can proceed by induction on $r$ to conclude that all these sums are finite with probability one. \(\square\)

Before we introduce the main object of this section, we will describe one useful generalization of Lemma 2.2 for the sequence $\left(v_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$, which will be used in the next chapter to represent the Parisi formula for the free energy in terms of the RPC defined below. Consider i.i.d. random variables $\left(\omega_{p}\right)_{1 \leq p \leq r}$ that have the uniform distribution on $[0,1]$ and some function
$$
\begin{equation*}
X_{r}=X_{r}\left(\omega_{1}, \ldots, \omega_{r}\right), \tag{2.50}
\end{equation*}
$$
which satisfies $\mathbb{E} \exp \zeta_{r-1} X_{r}<\infty$. Let us define recursively for $0 \leq l \leq r-1$,
$$
\begin{equation*}
X_{l}=X_{l}\left(\omega_{1}, \ldots, \omega_{l}\right)=\frac{1}{\zeta_{l}} \log \mathbb{E}_{l} \exp \zeta_{l} X_{l+1} \tag{2.51}
\end{equation*}
$$
where $\mathbb{E}_{l}$ denotes the expectation with respect to $\omega_{l+1}$. In particular, $X_{0}$ is non-random. By Hölder's inequality, $\exp \zeta_{r-1} X_{l} \leq \mathbb{E}_{l} \exp \zeta_{r-1} X_{l+1}$ and, therefore,
$$
\mathbb{E} \exp \zeta_{r-1} X_{l} \leq \mathbb{E} \exp \zeta_{r-1} X_{r}<\infty,
$$
which means that the sequence $\left(X_{l}\right)$ is well defined. Now, consider a sequence $\left(\omega_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ of i.i.d. random variables with the uniform distribution on [0, 1]. Then the following holds.

Theorem 2.9. If $X_{0}$ is defined via the recursive construction (2.51) then
$$
\begin{equation*}
X_{0}=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp X_{r}\left(\left(\omega_{\beta}\right)_{\beta \in p(\alpha)}\right) . \tag{2.52}
\end{equation*}
$$
Proof. Let us denote $\Omega_{\alpha}=\left(\omega_{\beta}\right)_{\beta \in p(\alpha)}=\left(\omega_{n_{1}}, \ldots, \omega_{\left(n_{1}, \ldots, n_{p}\right)}\right)$ if $\alpha=\left(n_{1}, \ldots, n_{p}\right)$. Recalling the definition (2.46), in order to prove Eq. (2.52), it is enough to show that
$$
\begin{equation*}
\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} \exp X_{r}\left(\Omega_{\alpha}\right)=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha}+X_{0} \tag{2.53}
\end{equation*}
$$
and that both sides are well defined. To set up the induction on $r$, we will consider a slightly more general situation. Let $Z>0$ be a random variable such that $\mathbb{E} Z^{\zeta_{r-1}}<\infty$ and let $\left(Z_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ be a sequence of i.i.d. copies of $Z$ independent of all other random variables. Then, we will show that
$$
\begin{equation*}
\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} Z_{\alpha} \exp X_{r}\left(\Omega_{\alpha}\right)=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} Z_{\alpha}+X_{0} . \tag{2.54}
\end{equation*}
$$
The case $r=1$ was proved in Eq. (2.22) and we will proceed by induction on $r$. If we write $\Omega_{\alpha n}=\left(\Omega_{\alpha}, \omega_{\alpha n}\right)$, then, similarly to Eq. (2.48),
$$
\begin{equation*}
\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} Z_{\alpha} \exp X_{r}\left(\Omega_{\alpha}\right)=\sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} \sum_{n \geq 1} u_{\alpha n} Z_{\alpha n} \exp X_{r}\left(\Omega_{\alpha}, \omega_{\alpha n}\right) . \tag{2.55}
\end{equation*}
$$
Let $\mathscr{F}_{r-1}$ be the $\sigma$-algebra generated by $\left(w_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$ and $\left(\Omega_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$. For each $\alpha \in \mathbb{N}^{r-1}$, the random variables $\left(u_{\alpha n}\right)_{n \geq 1},\left(Z_{\alpha n}\right)_{n \geq 1}$, and $\left(\omega_{\alpha n}\right)_{n \geq 1}$ are independent of $\mathscr{F}_{r-1}$ and, therefore, if we denote $c=\left(\mathbb{E} Z^{\zeta_{r-1}}\right)^{1 / \zeta_{r-1}}$ and observe that, by the recursive definition (2.51),
$$
\begin{equation*}
\mathbb{E}\left(\left(Z_{\alpha n} \exp X_{r}\left(\Omega_{\alpha}, \omega_{\alpha n}\right)\right)^{\zeta_{r-1}} \mid \mathscr{F}_{r-1}\right)^{1 / \zeta_{r-1}}=c \exp X_{r-1}\left(\Omega_{\alpha}\right), \tag{2.56}
\end{equation*}
$$
then Theorem 2.6 implies that, conditionally on $\mathscr{F}_{r-1}$,
$$
\begin{align*}
\sum_{n \geq 1} u_{\alpha n} Z_{\alpha n} \exp X_{r}\left(\Omega_{\alpha}, \omega_{\alpha n}\right) & \stackrel{d}{=} c \exp X_{r-1}\left(\Omega_{\alpha}\right) \sum_{n \geq 1} u_{\alpha n} \\
& =c U_{\alpha} \exp X_{r-1}\left(\Omega_{\alpha}\right) \tag{2.57}
\end{align*}
$$
where we again used the notation (2.47). Since, conditionally on $\mathscr{F}_{r-1}$, both sides of Eq. (2.57) are, obviously, independent over $\alpha \in \mathbb{N}^{r-1}$, Eq. (2.55) implies that, conditionally on $\mathscr{F}_{r-1}$,
$$
\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} Z_{\alpha} \exp X_{r}\left(\Omega_{\alpha}\right) \stackrel{d}{=} c \sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} U_{\alpha} \exp X_{r-1}\left(\Omega_{\alpha}\right) .
$$
This, of course, implies that the same equality in distribution holds unconditionally. Similarly, one can show that
$$
\sum_{\alpha \in \mathbb{N}^{r}} w_{\alpha} Z_{\alpha} \stackrel{d}{=} c \sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} U_{\alpha},
$$
and, therefore, in order to prove Eq. (2.54), it is enough to show that
$$
\begin{equation*}
\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} U_{\alpha} \exp X_{r-1}\left(\Omega_{\alpha}\right)=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha} U_{\alpha}+X_{0} . \tag{2.58}
\end{equation*}
$$
Since the random variables $\left(U_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$ are i.i.d. and independent of all other random variables in Eq. (2.58) and, by (2.15),
$$
\mathbb{E} U_{\alpha}^{\zeta_{r-2}}=\mathbb{E}\left(\sum_{n \geq 1} u_{\alpha n}\right)^{\zeta_{r-2}}<\infty,
$$
Eq. (2.58) is of the same type as (2.54) with $r$ replaced by $r-1$ and $\left(Z_{\alpha}\right)$ replaced by $\left(U_{\alpha}\right)$, which means that we can conclude by induction on $r$ that Eq. (2.58) holds. This finishes the proof. \(\square\)

Theorem 2.9 will sometimes be applied in the following way. We can use each random variable $\omega_{l}$ in (2.50) to generate $N$ independent copies $\omega_{l, i}$ from the uniform distribution on $[0,1]$ and replace $X_{r}$ by the sum $\sum_{i \leq N} X_{r, i}$ of $N$ independent copies
$$
X_{r, i}=X_{r}\left(\omega_{1, i}, \ldots, \omega_{r, i}\right) .
$$
By induction, Eq. (2.51) implies that each $X_{l}$ is then replaced by the sum
$$
\begin{equation*}
\frac{1}{\zeta_{l}} \log \mathbb{E}_{l} \exp \zeta_{l} \sum_{i=1}^{N} X_{l+1, i}=\sum_{i=1}^{N} \frac{1}{\zeta_{l}} \log \mathbb{E}_{l} \exp \zeta_{l} X_{l+1, i}=\sum_{i=1}^{N} X_{l, i} \tag{2.59}
\end{equation*}
$$
of $N$ independent copies and, in the end, $X_{0}$ is replaced by $N X_{0}$. Similarly, if for $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$ we use each random variable $\omega_{\alpha}$ to generate $N$ independent copies $\omega_{\alpha, i}$, Theorem 2.9 implies that
$$
\begin{equation*}
X_{0}=\frac{1}{N} \mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp \sum_{i=1}^{N} X_{r}\left(\left(\omega_{\beta, i}\right)_{\beta \in p(\alpha)}\right) . \tag{2.60}
\end{equation*}
$$

Next, we will construct a random measure on a separable Hilbert space $H$ using the weights $\left(v_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ in Eq. (2.46) as follows. Let $e_{\alpha}$ for $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$ be a sequence of orthonormal vectors in $H$. Given this sequence, we consider a set of points $h_{\alpha} \in H$ indexed by $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$,
$$
\begin{equation*}
h_{\alpha}=\sum_{\beta \in p(\alpha)} e_{\beta}\left(q_{|\beta|}-q_{|\beta|-1}\right)^{1 / 2}, \tag{2.61}
\end{equation*}
$$
where the parameters $\left(q_{p}\right)_{0 \leq p \leq r}$ were introduced in Eq. (2.43). Finally, we define a random measure $G$ on the Hilbert space $H$ by
$$
\begin{equation*}
G\left(h_{\alpha}\right)=v_{\alpha} \text { for } \alpha \in \mathbb{N}^{r} . \tag{2.62}
\end{equation*}
$$

We will call the measure $G$ the Ruelle probability cascade (or RPC for short) associated to the parameters (2.42) and (2.43). The dependence of the measure $G$ on the orthonormal sequence $\left(e_{\alpha}\right)$ will be kept implicit, since, in some sense, we will be interested in this measure only up to orthogonal transformations. In fact, our main interest will be in the distribution of the scalar products of points sampled from $G$, which, obviously, does not depend on the choice of $\left(e_{\alpha}\right)$. From the definition (2.61), it is evident that the scalar product $h_{\alpha} \cdot h_{\beta}$ between any two points in the support of $G$ depends only on the number of common vertices in the paths from the root $\emptyset$ to the leaves $\alpha, \beta \in \mathbb{N}^{r}$ that will be denoted by
$$
\begin{equation*}
\alpha \wedge \beta=|p(\alpha) \cap p(\beta)| . \tag{2.63}
\end{equation*}
$$
With this notation, Eq. (2.61) implies that $h_{\alpha} \cdot h_{\beta}=q_{\alpha \wedge \beta}$. Now, if we take three leaves $\alpha, \beta, \gamma \in \mathbb{N}^{r}$ then their paths satisfy
$$
\beta \wedge \gamma \geq \min (\alpha \wedge \beta, \alpha \wedge \gamma),
$$
since the vertices shared by the path $p(\alpha)$ with both paths $p(\beta)$ and $p(\gamma)$ will also be shared by $p(\beta)$ and $p(\gamma)$ and, therefore,
$$
\begin{equation*}
h_{\beta} \cdot h_{\gamma} \geq \min \left(h_{\alpha} \cdot h_{\beta}, h_{\alpha} \cdot h_{\gamma}\right) . \tag{2.64}
\end{equation*}
$$
Using that $h_{\alpha} \cdot h_{\alpha}=q_{r}$ and $\left\|h_{\alpha}-h_{\beta}\right\|^{2}=2\left(q_{r}-h_{\alpha} \cdot h_{\beta}\right)$, this property can be written in terms of the distances between points as
$$
\begin{equation*}
\left.\left\|h_{\beta}-h_{\gamma}\right\| \leq \max \left(\left\|h_{\alpha}-h_{\beta}\right\|, \| h_{\alpha}-h_{\gamma}\right) \|\right) . \tag{2.65}
\end{equation*}
$$
This means that the distances between points in the support of the measure $G$ satisfy the strong triangle or ultrametric inequality or, in other words, the support of $G$ is ultrametric in the Hilbert space $H$. As in the case of Poisson-Dirichlet processes, we will be interested in the invariance properties of the measure $G$ and, in particular, the Bolthausen-Sznitman invariance property and the Ghirlanda-Guerra identities in the setting of the RPC. In the subsequent sections, we will try to understand to what extent these invariance properties determine the measure $G$.

In the case of the RPC, before we study the analogue of the Bolthausen-Sznitman invariance property (2.26), it will be convenient to first state the analogue of Lemma 2.3, which expresses this invariance property in terms of the distribution of scalar products, or overlaps, of the sample from the measure $G$ under some random changes of density. Let $\left(\eta_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ be a sequence of i.i.d. standard Gaussian random variables and, recalling Eq. (2.61), we define a family of Gaussian random variables indexed by $\left(h_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$,
$$
\begin{equation*}
g\left(h_{\alpha}\right)=\sum_{\beta \in p(\alpha)} \eta_{\beta}\left(q_{|\beta|}-q_{|\beta|-1}\right)^{1 / 2} \tag{2.66}
\end{equation*}
$$

It is obvious that the covariance of this Gaussian process is given by
$$
\begin{equation*}
\mathbb{E} g\left(h_{\alpha}\right) g\left(h_{\beta}\right)=q_{\alpha \wedge \beta}=h_{\alpha} \cdot h_{\beta}, \tag{2.67}
\end{equation*}
$$
which is analogous to Eq. (2.28). Given the measure $G$ in Eq. (2.62) and $t \geq 0$, let us define a measure $G_{t}$ by the random change of density,
$$
\begin{equation*}
G_{t}\left(h_{\alpha}\right)=\frac{G\left(h_{\alpha}\right) \exp \operatorname{tg}\left(h_{\alpha}\right)}{\sum_{\beta \in \mathbb{N}^{r}} G\left(h_{\beta}\right) \exp \operatorname{tg}\left(h_{\beta}\right)} . \tag{2.68}
\end{equation*}
$$
As in the previous section, let us denote by $\left(\sigma^{l}\right)_{l \geq 1}$ an i.i.d. sample either from the measure $G$ or $G_{t}$ and let
$$
\begin{equation*}
R_{l, l^{\prime}}=\sigma^{l} \cdot \sigma^{l^{\prime}} \tag{2.69}
\end{equation*}
$$
be the scalar product, or overlap, of $\sigma^{l}$ and $\sigma^{l^{\prime}}$. Let us denote by $\langle\cdot\rangle$ the average with respect to the product measure $G^{\otimes \infty}$, which means that for any $n \geq 1$ and any (possibly random) function $f=f\left(\sigma^{1}, \ldots, \sigma^{n}\right)$,
$$
\begin{equation*}
\langle f\rangle=\sum_{\alpha_{1}, \ldots, \alpha_{n} \in \mathbb{N}^{r}} f\left(h_{\alpha_{1}}, \ldots, h_{\alpha_{n}}\right) G\left(h_{\alpha_{1}}\right) \cdots G\left(h_{\alpha_{n}}\right) . \tag{2.70}
\end{equation*}
$$
Similarly, let us denote by $\langle\cdot\rangle_{t}$ the average with respect to $G_{t}^{\otimes \infty}$,
$$
\begin{equation*}
\langle f\rangle_{t}=\sum_{\alpha_{1}, \ldots, \alpha_{n} \in \mathbb{N}^{r}} f\left(h_{\alpha_{1}}, \ldots, h_{\alpha_{n}}\right) G_{t}\left(h_{\alpha_{1}}\right) \cdots G_{t}\left(h_{\alpha_{n}}\right) . \tag{2.71}
\end{equation*}
$$
Let us denote
$$
\begin{equation*}
b=\sum_{p=0}^{r-1}\left(q_{p+1}-q_{p}\right) \zeta_{p} . \tag{2.72}
\end{equation*}
$$
Then the following generalization of Lemma 2.3 holds.
Lemma 2.5. For any $n \geq 1$, any integers $k_{1}, \ldots, k_{n} \geq 0$ and any bounded function $f$ of the overlaps $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$,
$$
\begin{equation*}
\mathbb{E}\left\langle f\left(R^{n}\right) \prod_{l \leq n}\left(g\left(\sigma^{l}\right)-t b\right)^{k_{l}}\right\rangle_{t}=\mathbb{E}\left\langle f\left(R^{n}\right) \prod_{l \leq n} g\left(\sigma^{l}\right)^{k_{l}}\right\rangle . \tag{2.73}
\end{equation*}
$$
This coincides with Lemma 2.3 if we take $r=1, q_{1}=1$, and $\zeta_{0}=\zeta$, and the proof will also be based on the property of Poisson processes described in Theorem 2.6. However, before we explain this, let us observe that Eq. (2.73) implies the Ghirlanda-Guerra identities for the overlaps, almost exactly as in the previous section. Again, let us set $k_{1}=1$ and $k_{2}=\ldots=k_{n}=0$. The right-hand side of Eq. (2.73) is equal to zero by averaging $g\left(\sigma^{1}\right)$ first and the left-hand side, again, can be computed using the Gaussian integration by parts formula in Lemma 1.2 and the fact that, by Eqs. (2.67) and (2.69), $\mathbb{E} g\left(\sigma^{l}\right) g\left(\sigma^{l^{\prime}}\right)=R_{l, l^{\prime}}$,
$$
\begin{aligned}
\mathbb{E}\left\langle f\left(R^{n}\right)\left(g\left(\sigma^{1}\right)-t b\right)\right\rangle_{t} & =t \mathbb{E}\left\langle f\left(R^{n}\right)\left(\sum_{l=1}^{n} R_{1, l}-b-n R_{1, n+1}\right)\right\rangle_{t} \\
& =t \mathbb{E}\left\langle f\left(R^{n}\right)\left(\sum_{l=1}^{n} R_{1, l}-b-n R_{1, n+1}\right)\right\rangle .
\end{aligned}
$$
In the second line we replaced the average with respect to $G_{t}$ by the average with respect to $G$ using Eq. (2.73) with all $k_{l}=0$. Equating this to zero and using that the self-overlap $R_{1,1}=q_{r}$ gives
$$
\mathbb{E}\left\langle f\left(R^{n}\right) R_{1, n+1}\right\rangle=\frac{q_{r}-b}{n} \mathbb{E}\left\langle f\left(R^{n}\right)\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f\left(R^{n}\right) R_{1, l}\right\rangle .
$$
In particular, the choice of $n=1$ and $f=1$ gives that
$$
\begin{equation*}
\mathbb{E}\left\langle R_{1,2}\right\rangle=q_{r}-b=\sum_{p=1}^{r} q_{p}\left(\zeta_{p}-\zeta_{p-1}\right), \tag{2.74}
\end{equation*}
$$
with the convention that $\zeta_{r}=1$. Substituting $\mathbb{E}\left\langle R_{1,2}\right\rangle$ for $q_{r}-b$ in the above equation proves the Ghirlanda-Guerra identities,
$$
\begin{equation*}
\mathbb{E}\left\langle f R_{1, n+1}\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}\right\rangle, \tag{2.75}
\end{equation*}
$$
for any $n \geq 1$ and any function $f$ of the overlaps $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$. However, compared to the previous section, where the overlaps could take only two values 0 and 1, we can now do something a bit more general. Let us consider any integer $s \geq 1$ and consider a family of Gaussian random variables indexed by $\left(h_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$,
$$
\begin{equation*}
g_{s}\left(h_{\alpha}\right)=\sum_{\beta \in p(\alpha)} \eta_{\beta}\left(q_{|\beta|}^{s}-q_{|\beta|-1}^{s}\right)^{1 / 2}, \tag{2.76}
\end{equation*}
$$
with the covariance given by
$$
\begin{equation*}
\mathbb{E} g_{s}\left(h_{\alpha}\right) g_{s}\left(h_{\beta}\right)=q_{\alpha \wedge \beta}^{s}=\left(h_{\alpha} \cdot h_{\beta}\right)^{s} . \tag{2.77}
\end{equation*}
$$
Working with this Gaussian family instead of Eq. (2.66) and redefining Eq. (2.72) by
$$
b_{s}=\sum_{p=0}^{r-1}\left(q_{p+1}^{s}-q_{p}^{s}\right) \zeta_{p},
$$
one can show using exactly the same argument that the overlaps Eq. (2.69) of the sample from the measure $G$ defined in Eq. (2.62) satisfy
$$
\begin{equation*}
\mathbb{E}\left\langle f R_{1, n+1}^{s}\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}^{s}\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{s}\right\rangle \tag{2.78}
\end{equation*}
$$
for all integer $s \geq 1$, and the Eq. (2.74) now becomess
$$
\begin{equation*}
\mathbb{E}\left\langle R_{1,2}^{s}\right\rangle=\sum_{p=1}^{r} q_{p}^{s}\left(\zeta_{p}-\zeta_{p-1}\right) \tag{2.79}
\end{equation*}
$$
The identity (2.78), obviously, holds for $s=0$ and, since the overlap takes finitely many values $q_{0}, q_{1}, \ldots, q_{r}$, we can write any function of the overlap as a polynomial. This implies a more general form of the Ghirlanda-Guerra identities.

Theorem 2.10. For any $n \geq 1$, any function $f$ of the overlaps $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$ and any function $\psi: \mathbb{R} \rightarrow \mathbb{R}$,
$$
\begin{equation*}
\mathbb{E}\left\langle f \psi\left(R_{1, n+1}\right)\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle\psi\left(R_{1,2}\right)\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f \psi\left(R_{1, l}\right)\right\rangle . \tag{2.80}
\end{equation*}
$$
Moreover, Eq. (2.79), which holds for all $s \geq 1$, implies that
$$
\begin{equation*}
\mathbb{E}\left\langle\psi\left(R_{1,2}\right)\right\rangle=\sum_{p=0}^{r} \psi\left(q_{p}\right)\left(\zeta_{p}-\zeta_{p-1}\right), \tag{2.81}
\end{equation*}
$$
with the convention that $\zeta_{-1}=0$ and $\zeta_{r}=1$. In particular,
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R_{1,2}=q_{p}\right)\right\rangle=\zeta_{p}-\zeta_{p-1} \text { for } p=0, \ldots, r . \tag{2.82}
\end{equation*}
$$
This gives a new meaning to the sequences (2.42) and (2.43) as the parameters that encode the distribution of the overlap $R_{1,2}$ under the measure $\mathbb{E} G^{\otimes 2}$, which takes into account both the randomness of the measure $G$ and sampling $\left(\sigma^{l}\right)$ from $G$. The distribution function $\zeta$ corresponding to Eq. (2.82),
$$
\begin{equation*}
\zeta\left(\left\{q_{p}\right\}\right)=\zeta_{p}-\zeta_{p-1}, \tag{2.83}
\end{equation*}
$$
is called the functional order parameter (f.o.p.), since we can think of $\zeta$ as one parameter that encodes all the parameters of the RPC. We will call the random measure $G$ in Eq. (2.62) the Ruelle probability cascade corresponding to the functional order parameter $\zeta$ if the parameters in Eqs. (2.42) and (2.43) agree with Eq. (2.83). We will show in the subsequent sections that the Ghirlanda-Guerra identities, in some sense, completely determine the measure $G$ provided that we know the distribution (2.82) of one overlap $R_{1,2}$.

At this moment, however, let us return to Lemma 2.5 and explain the main idea behind it, namely, the Bolthausen-Sznitman invariance property in the setting of the RPC, which appeared in Eq. (2.26) in the case of the Poisson-Dirichlet process. Another generalization of this property will be proved in Theorem 4.4 in Chap. 4.

Theorem 2.11. There exists a random bijection $\pi: \mathbb{N}^{r} \rightarrow \mathbb{N}^{r}$, which preserves the number of common vertices (2.63), $\pi(\alpha) \wedge \pi(\beta)=\alpha \wedge \beta$, such that
$$
\begin{equation*}
\left(\left(G_{t}\left(h_{\pi(\alpha)}\right), g\left(h_{\pi(\alpha)}\right)-t b\right)\right)_{\alpha \in \mathbb{N}^{r}} \stackrel{d}{=}\left(\left(G\left(h_{\alpha}\right), g\left(h_{\alpha}\right)\right)\right)_{\alpha \in \mathbb{N}^{r}} . \tag{2.84}
\end{equation*}
$$
First, let us notice that Theorem 2.11 implies Lemma 2.5.
Proof (Lemma 2.5). The proof that Eq. (2.84) implies Lemma 2.5 is identical to the proof of Lemma 2.3 from Eq. (2.26), using that the permutation $\pi$ is a bijection on $\mathbb{N}^{r}$ and that $h_{\alpha} \cdot h_{\beta}=q_{\alpha \wedge \beta}=q_{\pi(\alpha) \wedge \pi(\beta)}=h_{\pi(\alpha)} \cdot h_{\pi(\beta)}$. \(\square\)

Proof (Theorem 2.11). We will need a slightly more general version of Eq. (2.23), which states that if $\left(g_{n}\right)$ is an i.i.d. sequence of Gaussian random variables with the variance $\delta$ then the Poisson processes
$$
\begin{equation*}
\left\{\left(u_{n} \exp t\left(g_{n}-t \delta \zeta / 2\right), g_{n}-t \delta \zeta\right)\right\} \text { and }\left\{\left(u_{n}, g_{n}\right)\right\} \tag{2.85}
\end{equation*}
$$
have the same mean measure. Of course, this follows from Eq. (2.23) by rescaling, or one can simply repeat the same proof. For $\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}$, let
$$
\begin{equation*}
g_{\alpha}=\eta_{\alpha}\left(q_{|\alpha|}-q_{|\alpha|-1}\right)^{1 / 2} \tag{2.86}
\end{equation*}
$$
be a sequence of independent Gaussian random variables with the variances
$$
\begin{equation*}
\delta_{|\alpha|-1}:=q_{|\alpha|}-q_{|\alpha|-1} \tag{2.87}
\end{equation*}
$$
that depend on the distance $|\alpha|$ of the vertex $\alpha$ from the root of the tree. Since for a fixed $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}, \Pi_{\alpha}=\left\{u_{\alpha n}: n \geq 1\right\}$ is a Poisson process with the mean measure Eq. (2.12) with $\zeta=\zeta_{|\alpha|}$, Eq. (2.85) implies that the Poisson processes
$$
\begin{equation*}
\left\{\left(u_{\alpha n} \exp t\left(g_{\alpha n}-t \delta_{|\alpha|} \zeta_{|\alpha|} / 2\right), g_{\alpha n}-t \delta_{|\alpha|} \zeta_{|\alpha|}\right)\right\} \text { and }\left\{\left(u_{\alpha n}, g_{\alpha n}\right)\right\} \tag{2.88}
\end{equation*}
$$
have the same mean measure. Similarly to Eq. (2.24), if we define a random bijection $\pi_{\alpha}: \mathbb{N} \rightarrow \mathbb{N}$ that sorts the first process in the decreasing order of the first coordinate then the sequences $S_{\alpha}=\left(\left(u_{\alpha n}, g_{\alpha n}\right)\right)_{n \geq 1}$ and
$$
\begin{equation*}
S_{\alpha}^{\prime}=\left(\left(u_{\alpha \pi_{\alpha}(n)} \exp t\left(g_{\alpha \pi_{\alpha}(n)}-t \delta_{|\alpha|} \zeta_{|\alpha|} / 2\right), g_{\alpha \pi_{\alpha}(n)}-t \delta_{|\alpha|} \zeta_{|\alpha|}\right)\right)_{n \geq 1} \tag{2.89}
\end{equation*}
$$
are equal in distribution, $S_{\alpha}^{\prime} \stackrel{d}{=} S_{\alpha}$. So far, we have simply restated the Bolthausen-Sznitman invariance property for each Poisson process $\Pi_{\alpha}$ and made the dependence of all the variables on $\alpha$ explicit. Since the processes $\Pi_{\alpha}$ are independent of each other, the permutations $\pi_{\alpha}$ and sequences $S_{\alpha}, S_{\alpha}^{\prime}$ are also independent for all $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$; everything is defined locally. Therefore,
$$
\begin{equation*}
\left(S_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}} \stackrel{d}{=}\left(S_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}} . \tag{2.90}
\end{equation*}
$$

Now, we are going to combine these sequences in a way that implies Eq. (2.84). The right-hand side of Eq. (2.84) can be expressed in terms of the random variables
$$
\begin{equation*}
w_{\alpha}=\prod_{\beta \in p(\alpha)} u_{\beta} \text { and } g\left(h_{\alpha}\right)=\sum_{\beta \in p(\alpha)} g_{\beta} \tag{2.91}
\end{equation*}
$$
for $\alpha \in \mathbb{N}^{r}$ and, in some sense, all we need to do is to replace the pairs $\left(u_{\beta}, g_{\beta}\right)$ by the corresponding pairs on the left-hand side of Eq. (2.90). However, since local permutations do not preserve the global structure of the tree, we have to take care when we define the global permutation $\pi$ to ensure that $\pi(\alpha) \wedge \pi(\beta)=\alpha \wedge \beta$. To achieve this, we will combine local permutations $\left(\pi_{\alpha}\right)$ into a global permutation $\pi: \mathscr{A} \rightarrow \mathscr{A}$ of all vertices of the tree as follows:
\begin{itemize}
\item[(i)] The permutation $\pi$ fixes the root of the tree, $\pi(\emptyset)=\emptyset$.
\item[(ii)] Recursively, given $\pi(\alpha)$, we define $\pi(\alpha n)=\pi(\alpha) \pi_{\pi(\alpha)}(n)$.
\end{itemize}

In other words, if $\alpha$ is mapped into $\pi(\alpha)$, then its children $\alpha n$ are mapped into children of $\pi(\alpha)$, i.e. the permutation $\pi$ preserves the parent-child relationship. In particular, it preserves paths, $p(\pi(\alpha))=\pi(p(\alpha))$, where by $\pi(p(\alpha))$ we mean the permutation applied to each vertex in the path $p(\alpha)$. Moreover, the permutation $\pi$ restricted to the vertices at a given distance from the root, $|\alpha|=p$, is a random bijection of $\mathbb{N}^{p}$ into itself, which easily follows from (ii) by induction on $p$. Let us show that the recursive nature of the permutation $\pi$ has the following consequence,
$$
\begin{equation*}
\left(S_{\pi(\alpha)}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}} \stackrel{d}{=}\left(S_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}} . \tag{2.92}
\end{equation*}
$$
This also follows easily from the definition (i) and (ii) above by showing that
$$
\left(S_{\pi(\alpha)}^{\prime}\right)_{|\alpha| \leq p} \stackrel{d}{=}\left(S_{\alpha}\right)_{|\alpha| \leq p},
$$
by induction on $p \leq r-1$. By (i) and Eq. (2.90), this holds for $p=0$. To make an induction step, let us denote by $\mathscr{F}_{p}$ the $\sigma$-algebra generated by the processes $\Pi_{\alpha}$ for $|\alpha| \leq p$ and let us notice that, by (ii), the permutation $\pi$ on the vertices $\mathbb{N}^{p+1}$ is defined completely in terms of these processes. Therefore, conditionally on $\mathscr{F}_{p}$, the permutation $\pi$ restricted to the vertices at the distance $|\alpha|=p+1$ from the root is a nonrandom bijection of $\mathbb{N}^{p+1}$ into itself. On the other hand, it is obvious that the sequences $\left(S_{\alpha}\right)$ and $\left(S_{\alpha}^{\prime}\right)$ for $|\alpha|=p+1$ are i.i.d. and independent of $\mathscr{F}_{p}$. Together with Eq. (2.90) these observations imply that, conditionally on $\mathscr{F}_{p}$,
$$
\left(S_{\pi(\alpha)}^{\prime}\right)_{|\alpha|=p+1} \stackrel{d}{=}\left(S_{\alpha}\right)_{|\alpha|=p+1},
$$
since on the left-hand side, we simply reordered an i.i.d. sequence by some nonrandom permutation. Since the distribution of these sequences does not depend on the condition $\mathscr{F}_{p}$, this completes the proof of the induction step. Let us notice that the definition of $S_{\alpha}^{\prime}$ in Eq. (2.89) and (ii) imply that
$$
S_{\pi(\alpha)}^{\prime}=\left(\left(u_{\pi(\alpha n)} \exp t\left(g_{\pi(\alpha n)}-t \delta_{|\alpha|} \zeta_{|\alpha|} / 2\right), g_{\pi(\alpha n)}-t \delta_{|\alpha|} \zeta_{|\alpha|}\right)\right)_{n \geq 1},
$$
and Eq. (2.92) can be expressed in terms of individual coordinates by saying that
$$
\begin{equation*}
\left(\left(u_{\pi(\alpha)} \exp t\left(g_{\pi(\alpha)}-t \delta_{|\alpha|-1} \zeta_{|\alpha|-1} / 2\right), g_{\pi(\alpha)}-t \delta_{|\alpha|-1} \zeta_{|\alpha|-1}\right)\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \tag{2.93}
\end{equation*}
$$
and $\left(\left(u_{\alpha}, g_{\alpha}\right)\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ are equal in distribution. This is the analogue of Eq. (2.24) in the setting of the Poisson-Dirichlet processes. Now, we are going to match pairs $\left(u_{\beta}, g_{\beta}\right.$ ) in Eq. (2.91) with the corresponding pairs in (2.93). Since the permutation $\pi$ preserves paths, $p(\pi(\alpha))=\pi(p(\alpha))$, for each leaf vertex $\alpha \in \mathbb{N}^{r}$,
$$
\begin{aligned}
\sum_{\beta \in p(\alpha)}\left(g_{\pi(\beta)}-t \delta_{|\beta|-1} \zeta_{|\beta|-1}\right) & =\sum_{\beta \in p(\pi(\alpha))}\left(g_{\beta}-t \delta_{|\beta|-1} \zeta_{|\beta|-1}\right), \\
\prod_{\beta \in p(\alpha)} u_{\pi(\beta)} \exp t\left(g_{\pi(\beta)}-t \delta_{|\beta|-1} \zeta_{|\beta|-1} / 2\right) & =\prod_{\beta \in p(\pi(\alpha))} u_{\beta} \exp t\left(g_{\beta}-t \delta_{|\beta|-1} \zeta_{|\beta|-1} / 2\right),
\end{aligned}
$$
which are equal to $g\left(h_{\pi(\alpha)}\right)-t b$ and $w_{\pi(\alpha)} \exp t\left(g\left(h_{\pi(\alpha)}\right)-t b / 2\right)$ correspondingly, by Eqs. (2.66), (2.72), (2.86), and (2.87). Then, equality in distribution in Eq. (2.93) implies
$$
\begin{equation*}
\left(\left(w_{\pi(\alpha)} \exp t\left(g\left(h_{\pi(\alpha)}\right)-t b / 2\right), g\left(h_{\pi(\alpha)}\right)-t b\right)\right)_{\alpha \in \mathbb{N}^{r}} \stackrel{d}{=}\left(\left(w_{\alpha}, g\left(h_{\alpha}\right)\right)\right)_{\alpha \in \mathbb{N}^{r}} . \tag{2.94}
\end{equation*}
$$
Now, combining the definitions in Eqs. (2.46), (2.62), and (2.68), we can write
$$
\frac{w_{\pi(\alpha)} \exp t\left(g\left(h_{\pi(\alpha)}\right)-t b / 2\right)}{\sum_{\beta \in \mathbb{N}^{r}} w_{\pi(\beta)} \exp t\left(g\left(h_{\pi(\beta)}\right)-t b / 2\right)}=\frac{v_{\pi(\alpha)} \exp \operatorname{tg}\left(h_{\pi(\alpha)}\right)}{\sum_{\beta \in \mathbb{N}^{r}} v_{\pi(\beta)} \exp \operatorname{tg}\left(h_{\pi(\beta)}\right)}=G_{t}\left(h_{\pi(\alpha)}\right),
$$
and from this it is clear that Eq. (2.94) implies Eq. (2.84). The number of common vertices (2.63) is preserved, $\pi(\alpha) \wedge \pi(\beta)=\alpha \wedge \beta$, because the permutation $\pi$ preserves the parent-child relationship. \(\square\)

Before we move on to study the implications of the invariance properties, let us describe another interesting property of the RPC, which represents one step in the construction of a discrete Bolthausen-Sznitman coalescent. It is also based on the property of Poisson processes proved in Theorem 2.6. This will not be used in the sequel. Suppose that we observe the measure $G$, defined in Eq. (2.62), up to orthogonal transformations and without reference to the index set $\mathbb{N}^{r}$. This means that we observe the sequence of weights of this measure arranged in the decreasing order, say $(v(l))_{l \geq 1}$, and if $(h(l))_{l \geq 1}$ is the sequence of points in the support of the measure $G$ corresponding to these weights, then we observe the Gram matrix of their scalar products $Q=\left(h(l) \cdot h\left(l^{\prime}\right)\right)_{l, l^{\prime} \geq 1}$. The following holds.

Theorem 2.12. The sequence $(v(l))_{l \geq 1}$ is the Poisson-Dirichlet process $P D\left(\zeta_{r-1}\right)$ independent of the Gram matrix $Q$, which can be generated by
$$
\begin{equation*}
\left(X_{l} \cdot X_{l^{\prime}}+\delta_{l, l^{\prime}}\left(q_{r}-q_{r-1}\right)\right)_{l, l^{\prime} \geq 1}, \tag{2.95}
\end{equation*}
$$
where $\left(X_{l}\right)_{l \geq 1}$ is an i.i.d. sequence from some random measure $G^{\prime}$ on $H$.

Let us begin with the following observation. Given Eq. (2.42), consider a sequence of parameters,
$$
\begin{equation*}
0<\frac{\zeta_{0}}{\zeta_{r-1}}<\ldots<\frac{\zeta_{r-2}}{\zeta_{r-1}}<1, \tag{2.96}
\end{equation*}
$$
and, recalling Eq. (2.45), consider a sequence of random variables indexed by $\alpha \in \mathbb{N}^{r-1}$,
$$
\begin{equation*}
\lambda_{\alpha}=\frac{w_{\alpha}^{\zeta_{r-1}}}{\sum_{\beta \in \mathbb{N}^{r-1}} w_{\beta}^{\zeta_{r-1}}} \tag{2.97}
\end{equation*}
$$
As a part of the next result, we will see that this sequence is well defined.
Lemma 2.6. The sequence $\left(\lambda_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$ in Eq. (2.97) is a sequence of weights of the Ruelle probability cascade corresponding to the parameters (2.96).

Proof. If $\Pi$ is a Poisson process with the mean measure in Eq. (2.12) then the Poisson process
$$
\begin{equation*}
\left\{x^{\zeta^{\prime}}: x \in \Pi\right\} \text { has the mean measure } \frac{\zeta}{\zeta^{\prime}} x^{-1-\zeta / \zeta^{\prime}} d x \tag{2.98}
\end{equation*}
$$
on $(0, \infty)$. This follows from the Mapping Theorem 2.1, since, given a set $A \subseteq(0, \infty)$,
$$
\mu\left(x: x^{\zeta^{\prime}} \in A\right)=\int I\left(x^{\zeta^{\prime}} \in A\right) \zeta x^{-1-\zeta} d x=\int_{A} \frac{\zeta}{\zeta^{\prime}} x^{-1-\zeta / \zeta^{\prime}} d x
$$
Notice that, when $\zeta<\zeta^{\prime}$, this mean measure is of the same type as Eq. (2.12), with $\zeta$ in (2.12) now replaced by $\zeta / \zeta^{\prime}$. For $\alpha \in \mathbb{N}^{r-1}$, let us write
$$
w_{\alpha}^{\zeta_{r-1}}=\prod_{\beta \in p(\alpha)} u_{\beta}^{\zeta_{r-1}}
$$
and observe that, by Eq. (2.98), these random variables are defined in exactly the same way as Eq. (2.45), only in terms of the Poisson processes with the mean measures $\left(\zeta_{p} / \zeta_{r-1}\right) x^{-1-\zeta_{p} / \zeta_{r-1}} d x$ instead of $\zeta_{p} x^{-1-\zeta_{p}} d x$ for $p \leq r-2$. Comparing Eq. (2.97) with Eq. (2.46) finishes the proof. \(\square\)

Proof (Theorem 2.12). Until the very end of the proof, let us fix all the random variables $w_{\alpha}$ in Eq. (2.45) for $\alpha \in \mathbb{N}^{r-1}$ and consider the random measure $G$ in Eq. (2.62) conditionally on these random variables. Recall the definition (2.44) and, for each $\alpha \in \mathbb{N}^{r-1}$, consider the set
$$
\Pi_{\alpha}^{+}=\left\{\left(w_{\alpha} u_{\alpha n}, \alpha\right): u_{\alpha n} \in \Pi_{\alpha}\right\} \subseteq(0, \infty) \times \mathbb{N}^{r-1} .
$$
Even though for a fixed $\alpha \in \mathbb{N}^{r-1}$ all the second coordinates are equal to $\alpha$, we would like to think of $\Pi_{\alpha}^{+}$as a random set on the product space $(0, \infty) \times \mathbb{N}^{r-1}$. By the definition (2.45), the quantity $w_{\alpha} u_{\alpha n}=w_{\alpha n}$ is simply a coordinate of the process
$w$ indexed by the leaf vertex $\alpha n$, separated into a fixed nonrandom factor $w_{\alpha}$ and a random factor $u_{\alpha n}$. If we denote by $\mu$ the mean measure of $\Pi_{\alpha}$ given by (2.12) with $\zeta=\zeta_{r-1}$ then, as in the proof of Theorem 2.6, by Eq. (2.20) and the Marking Theorem, $\Pi_{\alpha}^{+}$is a Poisson process with the mean measure $\left(w_{\alpha}\right)^{\zeta_{r-1}} \mu \otimes \delta_{\alpha}$, where $\delta_{\alpha}$ is the Dirac measure at $\alpha$. By the Superposition Theorem 2.2, their union
$$
\begin{equation*}
\Pi^{+}=\bigcup_{\alpha \in \mathbb{N}^{r-1}} \Pi_{\alpha}^{+}=\left\{\left(w_{\alpha} u_{\alpha n}, \alpha\right): \alpha \in \mathbb{N}^{r-1}, n \in \mathbb{N}\right\} \tag{2.99}
\end{equation*}
$$
is a Poisson process with the mean measure
$$
\begin{equation*}
\chi=\sum_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha}^{\zeta_{r-1}} \mu \otimes \delta_{\alpha} . \tag{2.100}
\end{equation*}
$$
By Lemma 2.6, with probability one, $\lambda:=\Sigma_{\alpha \in \mathbb{N}^{r-1}} w_{\alpha}^{\zeta_{r-1}}<\infty$, and if we recall Eq. (2.97) and define a probability measure $\Lambda$ on $\mathbb{N}^{r-1}$ by $\Lambda(\alpha)=\lambda_{\alpha}$ then the measure $\chi$ in Eq. (2.100) can be rewritten as
$$
\begin{equation*}
\chi=\sum_{\alpha \in \mathbb{N}^{r-1}} \lambda \mu \otimes \lambda_{\alpha} \delta_{\alpha}=\lambda \mu \otimes \Lambda . \tag{2.101}
\end{equation*}
$$
Let us reindex the Poisson process in Eq. (2.99),
$$
\begin{equation*}
\Pi^{+}=\{(w(l), \alpha(l)): l \geq 1\}, \tag{2.102}
\end{equation*}
$$
so that the first coordinates $(w(l))_{l \geq 1}$ are now arranged in the decreasing order. Then, the weights $(v(l))_{l \geq 1}$ of the measure $G$ arranged in the decreasing order are precisely
$$
\begin{equation*}
v(l)=\frac{w(l)}{\sum_{j \geq 1} w(j)} . \tag{2.103}
\end{equation*}
$$
Moreover, by the definition (2.61), for any two parent vertices $\alpha, \beta \in \mathbb{N}^{r-1}$,
$$
h_{\alpha n} \cdot h_{\beta m}=h_{\alpha} \cdot h_{\beta}+\left(q_{r}-q_{r-1}\right) I(\alpha n=\beta m),
$$
and, since $\alpha(l) \in \mathbb{N}^{r-1}$ in Eq. (2.102) represents the parent vertex corresponding to the weight $v(l)$, we also have
$$
\begin{equation*}
Q=\left(h(l) \cdot h\left(l^{\prime}\right)\right)_{l, l^{\prime} \geq 1}=\left(h_{\alpha(l)} \cdot h_{\alpha\left(l^{\prime}\right)}+\delta_{l, l^{\prime}}\left(q_{r}-q_{r-1}\right)\right)_{l, l^{\prime} \geq 1} . \tag{2.104}
\end{equation*}
$$
By the Marking Theorem 2.3, the representation (2.101) of the mean measure of the Poisson process (2.102) implies that we can think of $(\alpha(l))_{l \geq 1}$ as independent markings, with the distribution $\Lambda$, of the points of the Poisson process $\{w(l): l \geq 1\}$ with the mean measure $\lambda \mu$. First of all, since $\mu$ is the measure Eq. (2.12) with $\zeta=\zeta_{r-1}$, by the computation (2.20), the process $\left\{\lambda^{-1 / \zeta_{r-1}} w(l): l \geq 1\right\}$ has the mean measure $\mu$ and, therefore, by the definition (2.14), the weights $(v(l))$ in Eq. (2.103) have the Poisson-Dirichlet distribution $P D\left(\zeta_{r-1}\right)$. Moreover, it is clear that the matrix $Q$ in Eq. (2.104) is independent of the weights $(v(l))$, since the markings $(\alpha(l))$ in

Eq. (2.102) are independent of $(w(l))$. Finally, if we define
$$
G^{\prime}\left(h_{\alpha}\right)=\Lambda(\alpha)=\lambda_{\alpha} \text { for } \alpha \in \mathbb{N}^{r-1},
$$
then we can think of $\left(h_{\alpha(l)}\right)_{l \geq 1}$ as an i.i.d. sample from $G^{\prime}$. So far, all of the above was proved conditionally on $\left(w_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$, but, since the distribution $P D\left(\zeta_{r-1}\right)$ of the weights $(v(l))$ does not depend on the conditioning, they are independent of the matrix $Q$ and of the sequence $\left(w_{\alpha}\right)_{\alpha \in \mathbb{N}^{r-1}}$. This finishes the proof. \(\square\)

\subsection*{2.4 A Characterization by Invariance}

The Ghirlanda-Guerra identities (2.80) were first discovered in the setting of the Sherrington-Kirkpatrick and mixed $p$-spin models and in the next chapter we will show that the asymptotic Gibbs measures in these models satisfy these identities. A natural question arises, what can one say about a random measure on a Hilbert space that satisfies the Ghirlanda-Guerra identities? We will answer this question in the remainder of the chapter and show that if the Ghirlanda-Guerra identities hold then the measure $G$ is determined up to an orthogonal transformation by the functional order parameter, the distribution of the overlap $R_{1,2}$ under $\mathbb{E} G^{\otimes 2}$.

Any transformation $G \circ U^{-1}$ of the measure $G$ by an orthogonal operator $U$ on a Hilbert space $H$, obviously, does not affect the distribution of the Gram matrix $R=\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)$ of an i.i.d. sample $\left(\sigma^{l}\right)$ from this measure and, since by their nature the Ghirlanda-Guerra identities express a property of the distribution of the matrix $R$ under $\mathbb{E} G^{\otimes \infty}$, they cannot distinguish two measures that differ by an orthogonal transformation. On the other hand, we showed in Lemma 1.7 that one can reconstruct the measure $G$ from the Gram matrix $R$ up to orthogonal transformations, which means that our ultimate goal would be to uniquely determine the distribution of the array $R$ in terms of the distribution of one element $R_{1,2}$. This goal also fits well with the discussion in Sect. 1.3, where we explained that the question of understanding the structure of the Gibbs measure $G_{N}$ in the SK model can be identified with the problem of describing the distribution of the overlap matrix $R$ under $\mathbb{E} G_{N}^{\otimes \infty}$. Now, if we assume that the Ghirlanda-Guerra identities hold, what is the connection between the distribution of the overlap matrix $R$ and the RPC studied in the previous section? In the case when the distribution of one element $R_{1,2}$ is discrete, as in Eq. (2.82), and if, indeed, it uniquely determines the distribution of the entire matrix $R$ then this matrix can be generated by the Ruelle probability cascade with the corresponding parameters, by Theorem 2.10. In the case when the distribution of $R_{1,2}$ is not discrete, we will show later in this section that the Gram matrix can be approximated by discrete matrices generated by the RPC.

Let $G$ be a random measure on a Hilbert space $H$ and let us denote by $\langle\cdot\rangle$ the average with respect to $G^{\otimes \infty}$. As before, let $\left(\sigma^{l}\right)$ be an i.i.d. sample from the measure $G$ and let
$$
\begin{equation*}
R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}=\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)_{l, l^{\prime} \geq 1} \tag{2.105}
\end{equation*}
$$
be the Gram matrix, also called the overlap matrix, of the sequence $\left(\sigma^{l}\right)$. Suppose that, for any $n \geq 1$ and any bounded measurable functions $f=f\left(\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime} \leq n}\right)$ and $\psi: \mathbb{R} \rightarrow \mathbb{R}$, the Ghirlanda-Guerra identities hold:
$$
\begin{equation*}
\mathbb{E}\left\langle f \psi\left(R_{1, n+1}\right)\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle\psi\left(R_{1,2}\right)\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f \psi\left(R_{1, l}\right)\right\rangle . \tag{2.106}
\end{equation*}
$$
It is important to point out that i.i.d. replicas $\left(\sigma^{l}\right)$ play interchangeable roles and the index 1 in $R_{1, n+1}$ can be replaced by any index $1 \leq j \leq n$, in which case the sum on the right-hand side will be over $1 \leq l \leq n$ such that $l \neq j$. This obvious observation will be used implicitly many times below. Let us also emphasize that in Eq. (2.106) we consider functions $f$ that depend only on the off-diagonal elements $R_{l, l^{\prime}}$ for $l \neq l^{\prime}$ and do not depend on the self-overlaps $R_{l, l}$. In the case of the RPC, the self-overlaps were constant by construction, so this distinction would not make any difference. In other cases, we sometimes do not know a priori that the self-overlaps are constant and the Ghirlanda-Guerra identities will involve only the overlaps $R_{l, l^{\prime}}$ for $l \neq l^{\prime}$. We will show in Theorem 2.15 below that, a posteriori, the Ghirlanda-Guerra identities imply that the self-overlaps are constant, so the distinction turns out to be temporary. Let us denote by $\zeta$ the distribution of the overlap $R_{1,2}$ under the measure $\mathbb{E} G^{\otimes 2}$,
$$
\begin{equation*}
\zeta(A)=\mathbb{E}\left\langle I\left(R_{1,2} \in A\right)\right\rangle \tag{2.107}
\end{equation*}
$$
for any measurable set $A$ on $\mathbb{R}$. In all applications, random measures $G$ will have bounded support in $H$ so, without loss of generality, we will assume that
$$
\begin{equation*}
G(\sigma:\|\sigma\| \leq 1)=1 \tag{2.108}
\end{equation*}
$$
with probability one, in which case the overlaps $R_{l, l^{\prime}} \in[-1,1]$. The main result of this section is the following.

Theorem 2.13. Suppose that the Ghirlanda-Guerra identities (2.106) hold. Then the distribution of the entire overlap matrix $R=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ under $\mathbb{E} G^{\otimes \infty}$ is uniquely determined by $\zeta$ in Eq. (2.107).

The main difficulty in the proof of Theorem 2.13 will be to show that the structure of the support of the measure $G$ is similar to the structure of the RPC, namely, that it is tree-like or ultrametric, as in Eq. (2.64). In the setting of the Sherrington-Kirkpatrick model this is known as the Parisi ultrametricity conjecture.

Theorem 2.14. Suppose that the Ghirlanda-Guerra identities (2.106) hold. Then, the overlap matrix $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ is ultrametric,
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R_{1,2} \geq \min \left(R_{1,3}, R_{2,3}\right)\right)\right\rangle=1 . \tag{2.109}
\end{equation*}
$$
Again, the replicas play interchangeable roles, so indices 1,2 , and 3 can be replaced by indices $l_{1}, l_{2}$, and $l_{3}$. We will postpone the proof of this theorem until the next section and focus on the proof of Theorem 2.13 under the assumption that Eq. (2.109) holds. However, we will begin with two observations that do not require the use of ultrametricity. The first observation shows that the Ghirlanda-Guerra identities determine the self-overlaps $R_{l, l}$ and they are, indeed, constant.

Theorem 2.15. Suppose that the Ghirlanda-Guerra identities (2.106) hold. If $q^{*}$ is the largest point in the support of $\zeta$, then, with probability one, $G\left(\|\sigma\|^{2}=q^{*}\right)=1$.

Because of this observation, the diagonal elements are nonrandom, $R_{l, l}=q^{*}$, and, if we wish, we can include them in the statement of the Ghirlanda-Guerra identities. The proof of Theorem 2.15 will be based on one elementary calculation.

Lemma 2.7. Consider a measurable set $A \subseteq \mathbb{R}$. With probability one over the choice of $G$ :
\begin{itemize}
\item[(a)] If $\zeta(A)>0$ then for $G$-almost all $\sigma^{1}, G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \in A\right)>0$.
\item[(b)] If $\zeta(A)=0$ then for $G$-almost all $\sigma^{1}, G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \in A\right)=0$.
\end{itemize}

Proof. (a) Suppose that $a=\zeta\left(A^{c}\right)<1$. First of all, using the Ghirlanda-Guerra identities (2.106), one can write,
$$
\begin{aligned}
\mathbb{E}\left\langle I\left(R_{1, l} \in A^{c}, 2 \leq l \leq n+1\right)\right\rangle & =\mathbb{E}\left\langle I\left(R_{1, l} \in A^{c}, 2 \leq l \leq n\right) I\left(R_{1, n+1} \in A^{c}\right)\right\rangle \\
& =\frac{n-1+a}{n} \mathbb{E}\left\langle I\left(R_{1, l} \in A^{c}, 2 \leq l \leq n\right)\right\rangle .
\end{aligned}
$$
Repeating the same computation, one can show by induction on $n$ that this equals
$$
\frac{(n-1+a) \cdots(1+a) a}{n!}=\frac{a(1+a)}{n}\left(1+\frac{a}{2}\right) \cdots\left(1+\frac{a}{n-1}\right) .
$$
Using the inequality $1+x \leq e^{x}$, it is now easy to see that
$$
\mathbb{E}\left\langle I\left(R_{1, l} \in A^{c}, 2 \leq l \leq n+1\right)\right\rangle \leq \frac{a(1+a)}{n} e^{a \log n}=\frac{a(1+a)}{n^{1-a}} .
$$
If we rewrite the left-hand side using Fubini's theorem then, since $a<1$, letting $n \rightarrow \infty$ implies that
$$
\lim _{n \rightarrow \infty} \mathbb{E} \int G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \in A^{c}\right)^{n} d G\left(\sigma^{1}\right)=0
$$

This would lead to contradiction if we assume that $G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \in A^{c}\right)=1$ with positive probability over the choice of $G$ and the choice of $\sigma^{1}$, which proves part (a). Part (b) simply follows by Fubini's theorem. \(\square\)

Proof (Theorem 2.15). Since $q^{*}$ is the largest point in the support of $\zeta$,
$$
\zeta\left(\left(q^{*}, \infty\right)\right)=0 \text { and } \zeta\left(\left[q^{*}-n^{-1}, q^{*}\right]\right)>0 \text { for all } n \geq 1 \text {. }
$$
Using Lemma 2.7, we get that with probability one, for $G$-almost all $\sigma^{1}$,
$$
\begin{equation*}
G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \leq q^{*}\right)=1 \tag{2.110}
\end{equation*}
$$
and, for all $n \geq 1$,
$$
\begin{equation*}
G\left(\sigma^{2}: \sigma^{1} \cdot \sigma^{2} \geq q^{*}-n^{-1}\right)>0 . \tag{2.111}
\end{equation*}
$$
The equality in Eq. (2.110) implies that $G\left(\|\sigma\|^{2} \leq q^{*}\right)=1$. Otherwise, there exists $\sigma \in H$ with $\|\sigma\|^{2}>q^{*}$ such that $G\left(B_{\varepsilon}(\sigma)\right)>0$ for any $\varepsilon>0$, where $B_{\varepsilon}(\sigma)$ is the ball of radius $\varepsilon$ centered at $\sigma$. Taking $\varepsilon>0$ small enough, so that $\sigma^{1} \cdot \sigma^{2}>q^{*}$ for all $\sigma^{1}, \sigma^{2} \in B_{\varepsilon}(\sigma)$ contradicts Eq. (2.110).

Next, let us show that $G\left(\|\sigma\|^{2}<q^{*}\right)=0$. Otherwise, $G\left(\|\sigma\|^{2}<q^{*}-\varepsilon\right)>0$ for some small enough $\varepsilon>0$, while for all $\sigma^{1} \in\left\{\|\sigma\|^{2}<q^{*}-\varepsilon\right\}$ and $\sigma^{2} \in\left\{\|\sigma\|^{2} \leq q^{*}\right\}$ we have
$$
\sigma^{1} \cdot \sigma^{2}<\sqrt{q^{*}\left(q^{*}-\varepsilon\right)}<q^{*}-n^{-1}
$$
for some large enough $n \geq 1$. Since we already proved that $G\left(\|\sigma\|^{2} \leq q^{*}\right)=1$, this contradicts the fact that Eq. (2.111) holds for all $n \geq 1$. \(\square\)

In the setting of the RPC, the overlap $R_{1,2}$ could take only non-negative values, by construction. Our second observation shows that this is a necessary condition for the Ghirlanda-Guerra identities to hold, which is known as the Talagrand positivity principle.

Theorem 2.16. Suppose that the Ghirlanda-Guerra identities (2.106) hold. Then the overlap is non-negative, $\zeta([0, \infty))=1$.

Proof. Given a set $A$, consider the event $A_{n}=\left\{R_{l, l^{\prime}} \in A: l \neq l^{\prime} \leq n\right\}$ and notice that
$$
\begin{equation*}
I_{A_{n+1}}=I_{A_{n}} \prod_{l \leq n}\left(1-I\left(R_{l, n+1} \notin A\right)\right) \geq I_{A_{n}}-\sum_{l \leq n} I_{A_{n}} I\left(R_{l, n+1} \notin A\right) . \tag{2.112}
\end{equation*}
$$
For each $l \leq n$, the Ghirlanda-Guerra identities (2.106) imply that
$$
\mathbb{E}\left\langle I_{A_{n}} I\left(R_{l, n+1} \notin A\right)\right\rangle=\frac{\zeta\left(A^{c}\right)}{n} \mathbb{E}\left\langle I_{A_{n}}\right\rangle,
$$
and together with Eq. (2.112) this gives
$$
\mathbb{E}\left\langle I_{A_{n+1}}\right\rangle \geq \mathbb{E}\left\langle I_{A_{n}}\right\rangle-\zeta\left(A^{c}\right) \mathbb{E}\left\langle I_{A_{n}}\right\rangle=\zeta(A) \mathbb{E}\left\langle I_{A_{n}}\right\rangle \geq \zeta(A)^{n},
$$
by induction on $n$. Therefore, if $\zeta(A)>0$, for any $n \geq 1$, with positive probability over the choice of $G$, one can find $n$ points $\sigma^{1}, \ldots, \sigma^{n}$ in the support of $G$ such that their overlaps $R_{l, l^{\prime}} \in A$. If $A=(-\infty,-\varepsilon]$ for some $\varepsilon>0$, this would imply that
$$
0 \leq\left\|\sum_{l \leq n} \sigma^{l}\right\|^{2}=\sum_{l, l^{\prime} \leq n} R_{l, l^{\prime}} \leq n q^{*}-n(n-1) \varepsilon<0
$$
for large $n$, and we can conclude that $\zeta((-\infty,-\varepsilon])=0$ for all $\varepsilon>0$. \(\square\)

Proof (of Theorem 2.13 assuming Theorem 2.14). By Theorem 2.15, the diagonal elements $R_{l, l}$ are determined by $\zeta$ and we only need to consider the off-diagonal elements. By Talagrand's positivity principle in Theorem 2.16, we can assume that all the overlaps are non-negative. Let us begin with the discrete case and suppose for a moment that the overlaps take only finitely many values
$$
\begin{equation*}
0=q_{0}<q_{1}<\ldots<q_{r-1}<q_{r}=1, \tag{2.113}
\end{equation*}
$$
with probabilities
$$
\begin{equation*}
\zeta\left(\left\{q_{p}\right\}\right)=\mathbb{E}\left\langle I\left(R_{1,2}=q_{p}\right)\right\rangle=\delta_{p} \tag{2.114}
\end{equation*}
$$
for $p=0, \ldots, r$ and some $\delta_{p} \geq 0$ such that $\sum_{p=0}^{r} \delta_{p}=1$. Some $\delta_{p}$ here can be equal to zero, which is the reason we set $q_{r}=1$ in Eq. (2.113), because we are free to include it. In this case, we only need to show how to compute the probability of a particular configuration of finitely many overlaps,
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R_{l, l^{\prime}}=q_{l, l^{\prime}}: l \neq l^{\prime} \leq n+1\right)\right\rangle, \tag{2.115}
\end{equation*}
$$
for any $n \geq 1$ and any $q_{l, l^{\prime}} \in\left\{q_{0}, \ldots, q_{r}\right\}$. Let us find the largest elements among $q_{l, l^{\prime}}$ for $l \neq l^{\prime}$ and, without loss of generality, suppose that $q_{1, n+1}$ is one of them. Because of the ultrametricity property Eq. (2.109), we only have to consider $\left(q_{l, l^{\prime}}\right)$ that have this property, since, otherwise, Eq. (2.115) is equal to zero. In particular, since $q_{1, n+1}$ is the largest, for $2 \leq l \leq n$,
$$
q_{1, l} \geq \min \left(q_{1, n+1}, q_{l, n+1}\right)=q_{l, n+1} \text { and } q_{l, n+1} \geq \min \left(q_{1, n+1}, q_{1, l}\right)=q_{1, l},
$$
which implies that $q_{1, l}=q_{l, n+1}$. Hence, if the overlap $R_{1, n+1}=q_{1, n+1}$, then, for all $2 \leq l \leq n, R_{1, l}=q_{1, l}$ automatically implies that $R_{l, n+1}=q_{1, l}$ and Eq. (2.115) equals
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R_{l, l^{\prime}}=q_{l, l^{\prime}}: l, l^{\prime} \leq n\right) I\left(R_{1, n+1}=q_{1, n+1}\right)\right\rangle . \tag{2.116}
\end{equation*}
$$
By the Ghirlanda-Guerra identities (2.106) and (2.114), this is equal to
$$
\begin{align*}
& \frac{1}{n} \zeta\left(\left\{q_{1, n+1}\right\}\right) \mathbb{E}\left\langle I\left(R_{l, l^{\prime}}=q_{l, l^{\prime}}: l, l^{\prime} \leq n\right)\right\rangle  \tag{2.117}\\
& +\frac{1}{n} \sum_{l=2}^{n} I\left(q_{1, l}=q_{1, n+1}\right) \mathbb{E}\left\langle I\left(R_{l, l^{\prime}}=q_{l, l^{\prime}}: l, l^{\prime} \leq n\right)\right\rangle .
\end{align*}
$$

We can continue this computation recursively over $n$ and, in the end, Eq. (2.115) will be expressed completely in terms of the distribution of one overlap Eq. (2.114). The general case follows by approximation.

Given $r \geq 1$, let us consider a sequence of points as in Eq. (2.113) and a function $\kappa(q)$ on $[0,1]$ such that
$$
\begin{equation*}
\kappa(q)=q_{p} \text { if } q_{p} \leq q<q_{p+1} \tag{2.118}
\end{equation*}
$$
for $p=0, \ldots, r-1$ and $\kappa\left(q_{r}\right)=q_{r}=1$. Notice that, for $0 \leq q \leq 1$,
$$
\begin{equation*}
|\kappa(q)-q| \leq \Delta_{r}:=\max _{1 \leq p \leq r}\left(q_{p}-q_{p-1}\right) . \tag{2.119}
\end{equation*}
$$
We will show that the discrete approximation
$$
\begin{equation*}
R^{\kappa}=\left(\kappa\left(R_{l, l^{\prime}}\right)\right)_{l, l^{\prime} \geq 1} \tag{2.120}
\end{equation*}
$$
of the matrix $R=\left(R_{l, l^{\prime}}\right)$ satisfies all the properties needed to apply the first part of the proof and, therefore, its distribution is uniquely determined by $\zeta$. First of all, since the function $\kappa$ is non-decreasing, Eq. (2.109) obviously implies that $R^{\kappa}$ is also ultrametric. Moreover, Eq. (2.109) implies that, for any $q$, the inequality $q \leq$ $R_{l, l^{\prime}}$ defines an equivalence relation $l \sim l^{\prime}$, since $q \leq R_{l_{1}, l_{2}}$ and $q \leq R_{l_{1}, l_{3}}$ imply that $q \leq R_{l_{2}, l_{3}}$. Therefore, the array $\left(I\left(q \leq R_{l, l^{\prime}}\right)\right)_{l, l^{\prime} \geq 1}$ is non-negative definite, since it is block-diagonal with blocks consisting of all elements equal to one. This implies that $R^{K}$ is non-negative definite, since it can be written as a convex combination of such arrays,
$$
\begin{equation*}
\kappa\left(R_{l, l^{\prime}}\right)=\sum_{p=1}^{r}\left(q_{p}-q_{p-1}\right) I\left(q_{p} \leq R_{l, l^{\prime}}\right) . \tag{2.121}
\end{equation*}
$$
It is obvious that $R^{K}$ is weakly exchangeable under $\mathbb{E} G^{\otimes \infty}$, as in Eq. (1.78), and the Dovbysh-Sudakov representation, Theorem 1.7, yields that (we use here that the diagonal elements of $R^{\kappa}$ are equal to $\kappa\left(q^{*}\right)$ )
$$
\begin{equation*}
R^{\kappa} \stackrel{d}{=} Q^{\kappa}=\left(\rho^{l} \cdot \rho^{l^{\prime}}+\delta_{l, l^{\prime}}\left(\kappa\left(q^{*}\right)-\left\|\rho^{l}\right\|^{2}\right)\right)_{l, l^{\prime} \geq 1}, \tag{2.122}
\end{equation*}
$$
where $\left(\rho^{l}\right)$ is an i.i.d. sample from some random measure $G^{\prime}$ on $\ell^{2}$. Let us denote by $\langle\cdot\rangle^{\prime}$ the average with respect to $G^{\prime \otimes \infty}$ and, for any function $f$ of the overlaps $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$, let us denote $f_{\kappa}\left(\left(R_{l, l^{\prime}}\right)\right)=f\left(\left(\kappa\left(R_{l, l^{\prime}}\right)\right)\right)$. Since
$$
\mathbb{E}\left\langle f\left(\left(Q_{l, l^{\prime}}^{\kappa}\right)\right)\right\rangle^{\prime}=\mathbb{E}\left\langle f\left(\left(\kappa\left(R_{l, l^{\prime}}\right)\right)\right)\right\rangle=\mathbb{E}\left\langle f_{\kappa}\left(\left(R_{l, l^{\prime}}\right)\right)\right\rangle,
$$
the Ghirlanda-Guerra identities (2.106) for the measure $G$ imply that the measure $G^{\prime}$ also satisfies these identities. The discrete case considered in the first part of the proof implies that the distribution of $Q^{K}$, and $R^{K}$, is uniquely determined by the distribution of one element $\kappa\left(R_{1,2}\right)$, which is given by the image measure $\zeta \circ \kappa^{-1}$.

If we choose sequences (2.113) in such a way that $\lim _{r \rightarrow \infty} \Delta_{r}=0$ then, by Eq. (2.119), $R^{\kappa}$ converges to $R$ almost surely and in distribution, which means that the distribution of $R$ is also uniquely determined by $\zeta$. \(\square\)

In Theorem 2.13, the distribution $\zeta$ of one overlap in Eq. (2.107) was determined by the random measure $G$. The question is, given a probability distribution $\zeta$ on [0, 1], can we find a random measure on a separable Hilbert space $H$, which satisfies the Ghirlanda-Guerra identities and such that the distribution of one overlap is equal to $\zeta$ ? We already know that if $\zeta$ is concentrated on finitely many points in [0, 1] and $\zeta(\{0\})>0$ then $\zeta$ is a functional order parameter of some Ruelle probability cascade $G$ as in Eq. (2.83) and, by Theorem 2.10, $G$ satisfies the Ghirlanda-Guerra identities (the reason why we require that $\zeta(\{0\})>0$ is because in our construction of the RPC the overlap distribution in Eq. (2.82) always had a positive weight $\zeta_{0}$ at 0 ). As a consequence, we can show the following.

Theorem 2.17. For every probability distribution $\zeta$ on $[0,1]$ there exists a random measure $G$ on a separable Hilbert space $H$, which satisfies the Ghirlanda-Guerra identities (2.106) and such that Eq. (2.107) holds. Moreover, the distribution of $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ in Eq. (2.105) is continuous with respect to the weak convergence of $\zeta$.

By Theorem 2.15, the diagonal elements $R_{l, l}$ are, obviously, not continuous with respect to the weak convergence of $\zeta$, since it is easy to see that the largest point in the support of $\zeta$ is not continuous with respect to this convergence.

Proof. Suppose that the distributions $\zeta^{n}$ are such that the corresponding random measures $G^{n}$ exist, and suppose that $\zeta^{n} \rightarrow \zeta^{*}$ weakly. Let us show that, in this case, the distribution of $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ under $\mathbb{E}\left(G^{n}\right)^{\otimes \infty}$ converges. Let us consider a limit of these distributions over some subsequence and let us choose a further subsubsequence along which the entire array $R$ (including the diagonal elements) converges in distribution to some array $R^{*}$. The array $R^{*}$ is a Gram-de Finetti array, namely, positive definite and weakly exchangeable, as in Eq. (1.74), since it obviously inherits these properties from $R$. Therefore, by the Dovbysh-Sudakov representation in Theorem 1.7, we can assume that the off-diagonal elements of $R^{*}$ are generated by
$$
\left(R_{l, l^{\prime}}^{*}\right)_{l \neq l^{\prime}}=\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)_{l \neq l^{\prime}}
$$
where $\left(\sigma^{l}\right)$ is an i.i.d. sample from some random measure $G^{*}$ on the unit ball of a separable Hilbert space. Since we assumed that the measures $G^{n}$ satisfy the Ghirlanda-Guerra identities, obviously, the measure $G^{*}$ also satisfies the Ghirlanda-Guerra identities. Then, by Theorem 2.13, the distribution of $\left(R_{l, l^{\prime}}^{*}\right)_{l \neq l^{\prime}}$ is uniquely determined by the distribution $\zeta^{*}$ of one overlap $R_{1,2}^{*}$ and, therefore, all limits over subsequences coincide and the distribution of $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ under $\mathbb{E}\left(G^{n}\right)^{\otimes \infty}$ converges. Since the functional order parameters of the RPC form a dense subset of all probability distributions on [0, 1], we demonstrated the existence of a random measure $G^{*}$ for any distribution $\zeta^{*}$ on $[0,1]$, as well as the continuity of the distribution of $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ with respect to weak convergence of $\zeta$. \(\square\)

Remark 2.1. The above proof explains the fundamental connection between RPC and the overlap matrix (2.105) generated by a random measure $G$ that satisfies the Ghirlanda-Guerra identities, which we will now recapitulate for future reference. Given the distribution $\zeta$ of the overlap $R_{1,2}$ under $\mathbb{E} G^{\otimes 2}$ in Eq. (2.107), let $\zeta^{n}$ be any sequence of probability distributions such that $\zeta^{n} \rightarrow \zeta$ weakly and such that each $\zeta^{n}$ is concentrated on finitely many points in $[0,1]$ and $\zeta^{n}(\{0\})>0$. Let $G^{n}$ be the Ruelle probability cascade corresponding to the functional order parameter $\zeta^{n}$. Then, by Theorem 2.17, the overlap array $\left(R_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ generated by $G^{n}$ converges in distribution to the overlap array generated by $G$. As for the diagonal elements $R_{l, l}$, we have some freedom of choosing the largest point in the support of each $\zeta^{n}$ without affecting the weak convergence $\zeta^{n} \rightarrow \zeta$. For example, we can choose it to be equal to the largest point $q^{*}$ in the support of $\zeta$, in which case $R_{l, l}=q^{*}$ and the entire array $\left(R_{l, l^{\prime}}\right)$ converges in distribution. However, as we will see in the proof of the Parisi formula, sometimes it will be convenient to make a different choice, for example, $R_{l, l}=1$, which can always be achieved by assigning a small weight $\zeta^{n}(\{1\})$ to the point 1, if necessary. Such approximation of the overlap array (2.105) by Gram matrices of i.i.d samples from the RPC, under the Ghirlanda-Guerra identities, will play a central role in the analysis of the Sherrington-Kirkpatrick model and mixed $p$-spin models.

\subsection*{2.5 Invariance and Ultrametricity}

In this section we will prove Theorem 2.14 and show that the Ghirlanda-Guerra identities imply ultrametricity of the overlaps. The main idea behind the proof is that, due to the Ghirlanda-Guerra identities, the distribution of the overlaps $\left(R_{l, l^{\prime}}\right)$ is invariant under a large family of changes of density and, as we will show, this invariance property contains a lot of information about the geometric structure of the random measure $G$. The invariance property can be stated as follows. Given $n \geq 1$, we consider $n$ bounded measurable functions $f_{1}, \ldots, f_{n}: \mathbb{R} \rightarrow \mathbb{R}$ and let
$$
\begin{equation*}
F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)=f_{1}\left(\sigma \cdot \sigma^{1}\right)+\ldots+f_{n}\left(\sigma \cdot \sigma^{n}\right) . \tag{2.123}
\end{equation*}
$$
For $1 \leq l \leq n$, we define
$$
\begin{equation*}
F_{l}\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)=F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)-f_{l}\left(\sigma \cdot \sigma^{l}\right)+\mathbb{E}\left\langle f_{l}\left(R_{1,2}\right)\right\rangle, \tag{2.124}
\end{equation*}
$$
and, for $l \geq n+1$, we define
$$
\begin{equation*}
F_{l}\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)=F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right) . \tag{2.125}
\end{equation*}
$$
The definition (2.125) for $l \geq n+1$ will not be used in the statement, but will appear in the proof of the following invariance property.

Theorem 2.18. Suppose the Ghirlanda-Guerra identities (2.106) hold and let $\Phi$ be a bounded measurable function of $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$. Then,
$$
\begin{equation*}
\mathbb{E}\langle\Phi\rangle=\mathbb{E}\left\langle\frac{\Phi \exp \sum_{l=1}^{n} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n}}\right\rangle, \tag{2.126}
\end{equation*}
$$
where the average $\langle\cdot\rangle_{-}$with respect to $G$ in the denominator is in $\sigma$ only for fixed $\sigma^{1}, \ldots, \sigma^{n}$, and the outside average $\langle\cdot\rangle$ of the ratio is in $\sigma^{1}, \ldots, \sigma^{n}$.

When $n=1$, it is understood that $\Phi$ is a constant. Notice that one can easily recover the original Ghirlanda-Guerra identities from Eq. (2.126) by taking $f_{1}=t \psi$ and $f_{2}=\ldots=f_{n}=0$ and computing the derivative at $t=0$. The motivation behind Theorem 2.18 is not obvious, but, with some effort, one can obtain Eq. (2.126) from the Bolthausen-Sznitman invariance property in Theorem 2.11. Using the Ghirlanda-Guerra identities, the proof of Eq. (2.126) is rather straightforward.

Proof (Theorem 2.18). Without loss of generality, let us assume that $|\Phi| \leq 1$ and suppose that $\left|f_{l}\right| \leq L$ for all $l \leq n$ for some large enough $L$. For $t \geq 0$, let us define
$$
\begin{equation*}
\varphi(t)=\mathbb{E}\left\langle\frac{\Phi \exp \sum_{l=1}^{n} t F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp t F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n}}\right\rangle . \tag{2.127}
\end{equation*}
$$
We will show that the Ghirlanda-Guerra identities (2.106) imply that the function $\varphi(t)$ is constant for all $t \geq 0$, proving the statement of the theorem, $\varphi(0)=\varphi(1)$. If for $k \geq 1$ we denote
$$
D_{n+k}=\sum_{l=1}^{n+k-1} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)-(n+k-1) F_{n+k}\left(\sigma^{n+k}, \sigma^{1}, \ldots, \sigma^{n}\right),
$$
then, recalling Eq. (2.125) and using that the average $\langle\cdot\rangle_{-}$is in $\sigma$ only, one can easily check, by induction on $k$, that
$$
\varphi^{(k)}(t)=\mathbb{E}\left\langle\frac{\Phi D_{n+1} \cdots D_{n+k} \exp \sum_{l=1}^{n+k} t F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp t F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n+k}}\right\rangle .
$$
Next, we will show that $\varphi^{(k)}(0)=0$. If we introduce the notation
$$
\Phi^{\prime}=\Phi D_{n+1} \cdots D_{n+k-1},
$$
then $\Phi^{\prime}$ is a function of the overlaps $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n+k-1}$ and $\varphi^{(k)}(0)$ equals
$$
\begin{aligned}
& \mathbb{E}\left\langle\Phi^{\prime}\left(\sum_{l=1}^{n+k-1} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)-(n+k-1) F_{n+k}\left(\sigma^{n+k}, \sigma^{1}, \ldots, \sigma^{n}\right)\right)\right\rangle \\
& \quad=\sum_{j=1}^{n} \mathbb{E}\left\langle\Phi^{\prime}\left(\sum_{l \neq j, l=1}^{n+k-1} f_{j}\left(R_{j, l}\right)+\mathbb{E}\left\langle f_{j}\left(R_{1,2}\right)\right\rangle-(n+k-1) f_{j}\left(R_{j, n+k}\right)\right)\right\rangle=0,
\end{aligned}
$$
by the Ghirlanda-Guerra identities (2.106) applied to each term $j$. Furthermore, since $|\Phi| \leq 1,\left|F_{l}\right| \leq L n$, and $\left|D_{n+k}\right| \leq 2 L(n+k-1) n$, we can bound
$$
\begin{aligned}
\left|\varphi^{(k)}(t)\right| & \leq\left(\prod_{l=1}^{k} 2 L(n+l-1) n\right) \mathbb{E}\left\langle\frac{\exp \sum_{l=1}^{n+k} t F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp t F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n+k}}\right\rangle \\
& =\left(\prod_{l=1}^{k} 2 L(n+l-1) n\right) \mathbb{E}\left\langle\frac{\exp \sum_{l=1}^{n} t F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp t F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n}}\right\rangle,
\end{aligned}
$$
where the equality follows from the fact that the denominator depends only on the first $n$ coordinates and, recalling Eq. (2.125), the average of the numerator in $\sigma^{l}$ for each $n<l \leq n+k$ will cancel exactly one factor in the denominator. Moreover, if we consider an arbitrary $T>0$, using that $\left|F_{l}\right| \leq L n$, the last ratio can be bounded by $\exp \left(2 L T n^{2}\right)$ for $0 \leq t \leq T$ and, therefore,
$$
\max _{0 \leq t \leq T}\left|\varphi^{(k)}(t)\right| \leq \exp \left(2 L T n^{2}\right) \frac{(n+k-1)!}{(n-1)!}(2 L n)^{k} .
$$
Since we proved above that $\varphi^{(k)}(0)=0$ for all $k \geq 1$, using Taylor's expansion, we can write
$$
|\varphi(t)-\varphi(0)| \leq \max _{0 \leq s \leq t} \frac{\left|\varphi^{(k)}(s)\right|}{k!} t^{k} \leq \exp \left(2 L T n^{2}\right) \frac{(n+k-1)!}{k!(n-1)!}(2 L n t)^{k} .
$$
Letting $k \rightarrow \infty$ proves that $\varphi(t)=\varphi(0)$ for $0 \leq t<(2 L n)^{-1}$. This implies that for any $t_{0}<(2 L n)^{-1}$ we have $\varphi^{(k)}\left(t_{0}\right)=0$ for all $k \geq 1$ and, again, by Taylor's expansion for $t_{0} \leq t \leq T$,
$$
\begin{aligned}
\left|\varphi(t)-\varphi\left(t_{0}\right)\right| & \leq \max _{t_{0} \leq s \leq t} \frac{\left|\varphi^{(k)}(s)\right|}{k!}\left(t-t_{0}\right)^{k} \\
& \leq \exp \left(2 L T n^{2}\right) \frac{(n+k-1)!}{k!(n-1)!}\left(2 L n\left(t-t_{0}\right)\right)^{k} .
\end{aligned}
$$
Letting $k \rightarrow \infty$ proves that $\varphi(t)=\varphi(0)$ for $0 \leq t<2(2 L n)^{-1}$. We can proceed in the same fashion to prove this equality for all $t<T$ and note that $T$ was arbitrary. \(\square\)

Let us write down a formal generalization of Theorem 2.18 on which the proof of ultrametricity will be based. Consider a finite index set $\mathscr{A}$. Given $n \geq 1$ and $\sigma^{1}, \ldots, \sigma^{n} \in H$, let $\left(B_{\alpha}\right)_{\alpha \in \mathscr{A}}$ be some partition of the Hilbert space $H$ such that, for each $\alpha \in \mathscr{A}$, the indicator $I_{B_{\alpha}}(\sigma)=I\left(\sigma \in B_{\alpha}\right)$ is a measurable function of $R^{n}=$ $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$ and $\left(\sigma \cdot \sigma^{l}\right)_{l \leq n}$. In other words, the sets in the partition are expressed in terms of some conditions on the scalar products between $\sigma, \sigma^{1}, \ldots, \sigma^{n}$. Let
$$
\begin{equation*}
W_{\alpha}=W_{\alpha}\left(\sigma^{1}, \ldots, \sigma^{n}\right)=G\left(B_{\alpha}\right) \tag{2.128}
\end{equation*}
$$
be the weights of the sets in this partition with respect to the measure $G$. Let us define a map $T$ by
$$
\begin{equation*}
W=\left(W_{\alpha}\right)_{\alpha \in \mathscr{A}} \rightarrow T(W)=\left(\frac{\left\langle I_{B_{\alpha}}(\sigma) \exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}}{\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}}\right)_{\alpha \in \mathscr{A}} . \tag{2.129}
\end{equation*}
$$
Then the following holds.
Theorem 2.19. Suppose that the Ghirlanda-Guerra identities (2.106) hold. Then, for any bounded measurable function $\varphi: \mathbb{R}^{n \times n} \times \mathbb{R}^{|\mathscr{A}|} \rightarrow \mathbb{R}$,
$$
\begin{equation*}
\mathbb{E}\left\langle\varphi\left(R^{n}, W\right)\right\rangle=\mathbb{E}\left\langle\frac{\varphi\left(R^{n}, T(W)\right) \exp \sum_{l=1}^{n} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n}}\right\rangle . \tag{2.130}
\end{equation*}
$$
Proof. Let $n_{\alpha} \geq 0$ be some integers for $\alpha \in \mathscr{A}$ and let $m=n+\sum_{\alpha \in \mathscr{A}} n_{\alpha}$. Let $\left(S_{\alpha}\right)_{\alpha \in \mathscr{A}}$ be any partition of $\{n+1, \ldots, m\}$ such that the cardinalities $\left|S_{\alpha}\right|=n_{\alpha}$. Consider a continuous function $\Phi=\Phi\left(R^{n}\right)$ of the overlaps of $n$ replicas and let
$$
\Phi^{\prime}=\Phi\left(R^{n}\right) \prod_{\alpha \in \mathscr{A}} \varphi_{\alpha}, \text { where } \varphi_{\alpha}=I\left(\sigma^{l} \in B_{\alpha}, \forall l \in S_{\alpha}\right) .
$$
We will apply Theorem 2.18 to the function $\Phi^{\prime}$, but since it now depends on $m$ coordinates, we have to choose $m$ bounded measurable functions $f_{1}, \ldots, f_{m}$ in the definition (2.123). We will choose the first $n$ functions to be arbitrary and we let $f_{n+1}=\ldots=f_{m}=0$. First of all, integrating out the coordinates $\left(\sigma^{l}\right)_{l>n}$, the left-hand side of Eq. (2.126) can be written as
$$
\begin{equation*}
\mathbb{E}\left\langle\Phi^{\prime}\right\rangle=\mathbb{E}\left\langle\Phi\left(R^{n}\right) \prod_{\alpha \in \mathscr{A}} \varphi_{\alpha}\right\rangle=\mathbb{E}\left\langle\Phi\left(R^{n}\right) \prod_{\alpha \in \mathscr{A}} W_{\alpha}^{n_{\alpha}}\left(\sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle, \tag{2.131}
\end{equation*}
$$
where $W_{\alpha}$ 's were defined in Eq. (2.128). Let us now compute the right-hand side of Eq. (2.126). Since $f_{n+1}=\ldots=f_{m}=0$, the coordinates $\sigma^{n+1}, \ldots, \sigma^{m}$ are not present in all the functions defined in Eqs. (2.123)-(2.125) and we will continue to write them as functions of $\sigma, \sigma^{1}, \ldots, \sigma^{n}$ only. Then, it is easy to see that the denominator on the right-hand side of Eq. (2.126) is equal to $\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{m}$ and the sum in the numerator equals
$$
\sum_{l=1}^{n} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)+\sum_{l=n+1}^{m} F\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right) .
$$
Since the function $\Phi$ and the denominator do not depend on $\left(\sigma^{l}\right)_{l>n}$, integrating the numerator in the coordinate $\sigma^{l}$ for $l \in S_{\alpha}$ produces a factor
$$
\left\langle I_{B_{\alpha}}(\sigma) \exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-} .
$$
For each $\alpha \in \mathscr{A}$, we have $\left|S_{\alpha}\right|=n_{\alpha}$ such coordinates and, therefore, the right-hand side of Eq. (2.126) is equal to
$$
\mathbb{E}\left\langle\frac{\Phi\left(R^{n}\right) \exp \sum_{l=1}^{n} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right)}{\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}^{n}} \prod_{\alpha \in \mathscr{A}}\left(\frac{\left\langle I_{B_{\alpha}} \exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}}{\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-}}\right)^{n_{\alpha}}\right\rangle .
$$
Comparing this with Eq. (2.131) and recalling the notation (2.129) proves Eq. (2.130) for
$$
\varphi\left(R^{n}, W\right)=\Phi\left(R^{n}\right) \prod_{\alpha \in \mathscr{A}} W_{\alpha}^{n_{\alpha}} .
$$
The general case then follows by approximation. First, we can approximate a continuous function $\phi$ on $[0,1]^{|\mathscr{A}|}$ by polynomials to obtain Eq. (2.130) for products $\Phi\left(R^{n}\right) \phi(W)$. This, of course, implies the result for continuous functions $\varphi\left(R^{n}, W\right)$ and then for arbitrary bounded measurable functions. \(\square\)

Let us recall that, by Theorem 2.15, the measure $G$ is concentrated on the sphere $\|\sigma\|^{2}=q^{*}$ and from now on all $\sigma$ 's will be on this sphere. Because of this, whenever we write that the scalar product $\sigma^{1} \cdot \sigma^{2} \geq q$ is larger than some number, this means that the points $\sigma^{1}, \sigma^{2}$ are within some distance from each other and, vice versa, if we write that the scalar product $\sigma^{1} \cdot \sigma^{2} \leq q$ is smaller than some number, this means that the points $\sigma^{1}, \sigma^{2}$ are separated by a certain distance (this relationship will be very helpful in visualizing the geometric picture since everything will be written in terms of scalar products). Consider a symmetric non-negative definite matrix
$$
\begin{equation*}
A=\left(a_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n} \tag{2.132}
\end{equation*}
$$
such that $a_{l, l}=q^{*}$ for $l \leq n$. Given $\varepsilon>0$, we will write $x \approx a$ to denote that $a-\varepsilon<$ $x<a+\varepsilon$ and $R^{n} \approx A$ to denote that $R_{l, l^{\prime}} \approx a_{l, l^{\prime}}$ for all $l \neq l^{\prime} \leq n$ and, for simplicity of notation, we will keep the dependence of $\approx$ on $\varepsilon$ implicit. Below, the matrix $A$ will be used to describe a set of constraints such that the overlaps in $R^{n}$ can take values close to $A$,
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R^{n} \approx A\right)\right\rangle>0, \tag{2.133}
\end{equation*}
$$
for a given $\varepsilon>0$. Let us consider the quantity
$$
\begin{equation*}
a_{n}^{*}=\max \left(a_{1, n}, \ldots, a_{n-1, n}\right), \tag{2.134}
\end{equation*}
$$
which describes the constraint on the overlap corresponding to the closest replica among $\sigma^{1}, \ldots, \sigma^{n-1}$ to the last replica $\sigma^{n}$. We will only need to consider the case when $a_{n}^{*}<q^{*}$, because, otherwise, the closest replica essentially coincides with $\sigma^{n}$. The following is a key step in the proof of Theorem 2.14.

Theorem 2.20. Suppose that the Ghirlanda-Guerra identities (2.106) hold. Given $\varepsilon>0$, if the matrix $A$ satisfies Eq. (2.133) and $a_{n}^{*}+\varepsilon<q^{*}$ then
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R^{n} \approx A, R_{l, n+1} \approx a_{l, n} \text { for } l \leq n-1, R_{n, n+1}<a_{n}^{*}+\varepsilon\right)\right\rangle>0 . \tag{2.135}
\end{equation*}
$$

Remark 2.2. This result will be used in the following way. Suppose that $a_{n}^{*}<q^{*}$ and the matrix $A$ is in the support of the distribution of $R^{n}$ under $\mathbb{E} G^{\otimes \infty}$, which means that Eq. (2.133) holds for all $\varepsilon>0$. Since $a_{n}^{*}+\varepsilon<q^{*}$ for small $\varepsilon>0$, Eq. (2.135) holds for all $\varepsilon>0$. Therefore, the support of the distribution of $R^{n+1}$ under $\mathbb{E} G^{\otimes \infty}$ intersects the event in Eq. (2.135) for every $\varepsilon>0$ and, hence, it contains a point in the set
$$
\begin{equation*}
\left\{R^{n+1}: R^{n}=A, R_{l, n+1}=a_{l, n} \text { for } l \leq n-1, R_{n, n+1} \leq a_{n}^{*}\right\}, \tag{2.136}
\end{equation*}
$$
since the support is compact.
The motivation for this property becomes clear if we recall how the support of the RPC was constructed in Eq. (2.61). If we take $n$ points in the support indexed by $\alpha_{1}, \ldots, \alpha_{n} \in \mathbb{N}^{r}$, the point closest to $h_{\alpha_{n}}$ will correspond to the largest value of $\alpha_{l} \wedge \alpha_{n}$ defined in Eq. (2.63), because $h_{\alpha_{l}} \cdot h_{\alpha_{n}}=q_{\alpha_{l} \wedge \alpha_{n}}$. Suppose that $\alpha_{1} \wedge \alpha_{n}$ is one of the largest values. Obviously, we can always find another index $\alpha_{n+1} \in \mathbb{N}^{r}$ such that
$$
\alpha_{n} \wedge \alpha_{n+1}=\alpha_{1} \wedge \alpha_{n} \text { and } \alpha_{l} \wedge \alpha_{n+1}=\alpha_{l} \wedge \alpha_{n} \text { for } l=1, \ldots, n-1 .
$$
This means that the points $h_{\alpha_{n+1}}$ and $h_{\alpha_{n}}$ are at exactly the same distances from all the other points and, moreover, they are not too close to each other, since $h_{\alpha_{n+1}}$ is at the same distance from $h_{\alpha_{n}}$ as the closest of the other points, in this case, $h_{\alpha_{1}}$. One can think of $h_{\alpha_{n+1}}$ as a duplicate of $h_{\alpha_{n}}$ and, in some sense, it is a non-trivial duplicate, since they are not too close to each other. This is exactly the property expressed in Eq. (2.136), only with positive probability rather than always. In the previous section we explained that, under the ultrametricity assumption, the overlap array can be approximated in distribution by an array generated by the RPC and, since we are trying to prove ultrametricity, we should expect that the property (2.136) holds. On the other hand, it is very easy to see that the possibility of "duplicating a point" characterizes ultrametricity in the sense that this property can hold only if the support of the measure $G$ is ultrametric. Let us explain this first assuming the validity of Theorem 2.20.

Proof (Theorem 2.14). The proof is by contradiction. Suppose that Eq. (2.109) is violated, in which case there exist $a<b \leq c<q^{*}$ such that the matrix
$$
\left(\begin{array}{ccc}
q^{*} & a & b  \tag{2.137}\\
a & q^{*} & c \\
b & c & q^{*}
\end{array}\right)
$$
is in the support of the distribution of $R^{3}$ under $\mathbb{E} G^{\otimes \infty}$, so it satisfies Eq. (2.133) for every $\varepsilon>0$. In this case, Theorem 2.20 implies the following. Given any $n_{1}, n_{2}, n_{3} \geq$ 1 and $n=n_{1}+n_{2}+n_{3}$, we can find a matrix $A$ in the support of the distribution of $R^{n}$ under $\mathbb{E} G^{\otimes \infty}$ such that for some partition of indices $\{1, \ldots, n\}=I_{1} \cup I_{2} \cup I_{3}$ with $\left|I_{j}\right|=n_{j}$, we have $j \in I_{j}$ for $j \leq 3$ and
\begin{itemize}
\item[(a)] $a_{l, l^{\prime}} \leq c$ for all $l \neq l^{\prime} \leq n$
\item[(b)] $a_{l, l^{\prime}}=a$ if $l \in I_{1}, l^{\prime} \in I_{2}, a_{l, l^{\prime}}=b$ if $l \in I_{1}, l^{\prime} \in I_{3}$ and $a_{l, l^{\prime}}=c$ if $l \in I_{2}, l^{\prime} \in I_{3}$
\end{itemize}

This can be proved by induction on $n_{1}, n_{2}, n_{3}$. First of all, by the choice of the matrix (2.137), this holds for $n_{1}=n_{2}=n_{3}=1$. Assuming that the claim holds for some $n_{1}, n_{2}$, and $n_{3}$ with the matrix $A$, let us show how one can increase any of the $n_{j}$ 's by one. For example, let us assume for simplicity of notation that $n \in I_{3}$ and show that the claim holds with $n_{3}+1$. Since $a_{n}^{*} \leq c<q^{*}$, we can use the remark below Theorem 2.20 to find a matrix $A^{\prime}$ in the support of the distribution of $R^{n+1}$ under $\mathbb{E} G^{\otimes \infty}$ that belongs to the set (2.136). Hence,
$$
a_{l, l^{\prime}}^{\prime} \leq c \text { for all } l \neq l^{\prime} \leq n+1 \text { and } a_{l, n+1}^{\prime}=a_{l, n} \text { for } l \leq n-1,
$$
so, in particular,
$$
a_{l, n+1}^{\prime}=b \text { for } l \in I_{1} \text { and } a_{l, n+1}^{\prime}=c \text { for } l \in I_{2},
$$
which means that $A^{\prime}$ satisfies the conditions (a), (b) with $I_{3}$ replaced by $I_{3} \cup\{n+1\}$. In a similar fashion, one can increase the cardinality of $I_{1}$ and $I_{2}$ which completes the induction. Now, let $n_{1}=n_{2}=n_{3}=m$, find the matrix $A$ as above and find $\sigma^{1}, \ldots, \sigma^{n}$ on the sphere of radius $\sqrt{q^{*}}$ such that $R_{l, l^{\prime}}=\sigma^{l} \cdot \sigma^{l^{\prime}}=a_{l, l^{\prime}}$ for all $l, l^{\prime} \leq n$. Let $\bar{\sigma}^{j}$ be the barycenter of the set $\left\{\sigma^{l}: l \in I_{j}\right\}$. The condition (a) implies that
$$
\left\|\bar{\sigma}^{j}\right\|^{2}=\frac{1}{m^{2}} \sum_{l \in I_{j}}\left\|\sigma^{l}\right\|^{2}+\frac{1}{m^{2}} \sum_{l \neq l^{\prime} \in I_{j}} R_{l, l^{\prime}} \leq \frac{m q^{*}+m(m-1) c}{m^{2}},
$$
and the condition (b) implies that
$$
\begin{equation*}
\bar{\sigma}^{1} \cdot \bar{\sigma}^{2}=a, \bar{\sigma}^{1} \cdot \bar{\sigma}^{3}=b \text { and } \bar{\sigma}^{2} \cdot \bar{\sigma}^{3}=c . \tag{2.138}
\end{equation*}
$$
Therefore,
$$
\left\|\bar{\sigma}^{2}-\bar{\sigma}^{3}\right\|^{2}=\left\|\bar{\sigma}^{2}\right\|^{2}+\left\|\bar{\sigma}^{3}\right\|^{2}-2 \bar{\sigma}^{2} \cdot \bar{\sigma}^{3} \leq \frac{2\left(q^{*}-c\right)}{m}
$$
and $0<b-a=\bar{\sigma}^{1} \cdot \bar{\sigma}^{3}-\bar{\sigma}^{1} \cdot \bar{\sigma}^{2} \leq K m^{-1 / 2}$. We arrive at contradiction by letting $m \rightarrow \infty$, which finishes the proof. \(\square\)

It remains to prove Theorem 2.20. As we mentioned above, the proof will be based on the invariance property in the form of Theorem 2.19. We will see that, in some sense, the invariance places strong constraints on the support of the measure $G$, which force the distribution of the overlaps to satisfy the duplication property (2.135).

Proof (Theorem 2.20). We will prove Eq. (2.135) by contradiction, so suppose that the left-hand side is equal to zero. We will apply Theorem 2.19 with $\mathscr{A}=\{1,2\}$ and the partition
$$
B_{1}=\left\{\sigma: \sigma \cdot \sigma^{n} \geq a_{n}^{*}+\varepsilon\right\}, B_{2}=B_{1}^{c} .
$$
Since we assume that $a_{n}^{*}+\varepsilon<q^{*}$, the set $B_{1}$ contains a small neighborhood of $\sigma^{n}$ on the sphere of radius $\sqrt{q^{*}}$ and, on the event $\left\{R^{n} \approx A\right\}$, its complement $B_{2}$ contains small neighborhoods of $\sigma^{1}, \ldots, \sigma^{n-1}$, since $R_{l, n}<a_{l, n}+\varepsilon \leq a_{n}^{*}+\varepsilon$. Therefore, for $\sigma^{1}, \ldots, \sigma^{n}$ in the support of $G$, on the event $\left\{R^{n} \approx A\right\}$, the weights
$$
W_{1}=G\left(B_{1}\right) \text { and } W_{2}=G\left(B_{2}\right)=1-W_{1}
$$
are strictly positive. Then, Eq. (2.133) implies that we can find $0<p<p^{\prime}<1$ and small $\delta>0$ such that
$$
\begin{equation*}
\mathbb{E}\left\langle I\left(R^{n} \approx A, W_{1} \in\left(p, p^{\prime}\right)\right)\right\rangle \geq \delta . \tag{2.139}
\end{equation*}
$$
Let us apply Theorem 2.19 with the above partition, the choice of
$$
\begin{equation*}
\varphi\left(R^{n}, W\right)=I\left(R^{n} \approx A, W_{1} \in\left(p, p^{\prime}\right)\right) \tag{2.140}
\end{equation*}
$$
and the choice of functions $f_{1}=\ldots=f_{n-1}=0$ and $f_{n}(x)=t I\left(x \geq a_{n}^{*}+\varepsilon\right)$ for $t \in \mathbb{R}$. The sum in the numerator on the right-hand side of Eq. (2.130) will become
$$
\begin{aligned}
\sum_{l=1}^{n} F_{l}\left(\sigma^{l}, \sigma^{1}, \ldots, \sigma^{n}\right) & =\sum_{l=1}^{n-1} t I\left(R_{l, n} \geq a_{n}^{*}+\varepsilon\right)+t \mathbb{E}\left\langle I\left(R_{1,2} \geq a_{n}^{*}+\varepsilon\right)\right\rangle \\
& =t \mathbb{E}\left\langle I\left(R_{1,2} \geq a_{n}^{*}+\varepsilon\right)\right\rangle=: t \gamma,
\end{aligned}
$$
since, again, on the event $\left\{R^{n} \approx A\right\}$, the overlaps $R_{l, n}<a_{l, n}+\varepsilon \leq a_{n}^{*}+\varepsilon$ for all $l \leq n-1$ and the denominator will become
$$
\begin{align*}
\left\langle\exp F\left(\sigma, \sigma^{1}, \ldots, \sigma^{n}\right)\right\rangle_{-} & =\left\langle\exp t I\left(\sigma \cdot \sigma^{n} \geq a_{n}^{*}+\varepsilon\right)\right\rangle_{-} \\
& =G\left(B_{1}\right) e^{t}+G\left(B_{2}\right)=W_{1} e^{t}+1-W_{1} . \tag{2.141}
\end{align*}
$$
If we denote $W=\left(W_{1}, W_{2}\right)$ and $\Delta_{t}(W)=W_{1} e^{t}+1-W_{1}$ then the map $T(W)$ in the Eq. (2.129) becomes, in this case,
$$
\begin{equation*}
T_{t}(W)=\left(\frac{W_{1} e^{t}}{\Delta_{t}(W)}, \frac{1-W_{1}}{\Delta_{t}(W)}\right) . \tag{2.142}
\end{equation*}
$$
Since $\Delta_{t}(W) \geq 1$ for $t \geq 0$, Eqs. (2.130) and (2.139) imply
$$
\begin{align*}
\delta & \leq \mathbb{E}\left\langle\frac{I\left(R^{n} \approx A,\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)\right) e^{t \gamma}}{\Delta_{t}(W)^{n}}\right\rangle \\
& \leq \mathbb{E}\left\langle I\left(R^{n} \approx A,\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)\right) e^{t \gamma}\right\rangle . \tag{2.143}
\end{align*}
$$

In the average $\langle\cdot\rangle$ on the right-hand side let us fix $\sigma^{1}, \ldots, \sigma^{n-1}$ and consider the average with respect to $\sigma^{n}$ first. Clearly, on the event $\left\{R^{n} \approx A\right\}$, such average will be taken over the set
$$
\begin{equation*}
\Omega\left(\sigma^{1}, \ldots, \sigma^{n-1}\right)=\left\{\sigma: \sigma \cdot \sigma^{l} \approx a_{l, n} \text { for } l \leq n-1\right\} . \tag{2.144}
\end{equation*}
$$
Let us make the following crucial observation about the diameter of this set on the support of $G$. Suppose that with positive probability over the choice of the measure $G$ and replicas $\sigma^{1}, \ldots, \sigma^{n-1}$ from $G$ satisfying the constraints in $A$, i.e., $R_{l, l^{\prime}} \approx a_{l, l^{\prime}}$ for $l, l^{\prime} \leq n-1$, we can find two points $\sigma^{\prime}$ and $\sigma^{\prime \prime}$ in the support of $G$ that belong to the set $\Omega\left(\sigma^{1}, \ldots, \sigma^{n-1}\right)$ and such that $\sigma^{\prime} \cdot \sigma^{\prime \prime}<a_{n}^{*}+\varepsilon$. This would then imply Eq. (2.135), since for $\left(\sigma^{n}, \sigma^{n+1}\right)$ in a small neighborhood of $\left(\sigma^{\prime}, \sigma^{\prime \prime}\right)$, the vector $\left(\sigma^{1}, \ldots, \sigma^{n}, \sigma^{n+1}\right)$ would belong to the event
$$
\left\{R^{n} \approx A, R_{l, n+1} \approx a_{l, n} \text { for } l \leq n-1, R_{n, n+1}<a_{n}^{*}+\varepsilon\right\}
$$
on the left-hand side of Eq. (2.135). Since we assume that the left-hand side of (2.135) is equal to zero, we must have that, for almost all choices of the measure $G$ and replicas $\sigma^{1}, \ldots, \sigma^{n-1}$ satisfying the constraints in $A$, any two points $\sigma^{\prime}, \sigma^{\prime \prime}$ in the support of $G$ that belong to the set $\Omega\left(\sigma^{1}, \ldots, \sigma^{n-1}\right)$ satisfy $\sigma^{\prime} \cdot \sigma^{\prime \prime} \geq a_{n}^{*}+\varepsilon$. Now, let us also recall that in Eq. (2.143) we are averaging over $\sigma^{n}$ that satisfy the condition $\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)$. This means that if we fix any such $\sigma^{\prime}$ in the support of $G$ that satisfies this condition and belongs to the set Eq. (2.144) then the Gibbs average in $\sigma^{n}$ will be taken over its neighborhood
$$
B_{1}=B_{1}\left(\sigma^{\prime}\right)=\left\{\sigma^{\prime \prime}: \sigma^{\prime} \cdot \sigma^{\prime \prime} \geq a_{n}^{*}+\varepsilon\right\}
$$
of measure $W_{1}=W_{1}\left(\sigma^{\prime}\right)=G\left(B_{1}\left(\sigma^{\prime}\right)\right)$ that satisfies $\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)$. It is easy to check that the inverse of the map in Eq. (2.142) is $T_{t}^{-1}=T_{-t}$ and, using this for $\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)$, implies that
$$
W_{1}\left(\sigma^{\prime}\right) \in\left\{\frac{q e^{-t}}{q e^{-t}+1-q}: q \in\left(p, p^{\prime}\right)\right\}
$$
and, therefore, $W_{1}\left(\sigma^{\prime}\right) \leq\left(1-p^{\prime}\right)^{-1} e^{-t}$. This means that the average on the right-hand side of Eq. (2.143) over $\sigma^{n}$ for fixed $\sigma^{1}, \ldots, \sigma^{n-1}$ is bounded by $\left(1-p^{\prime}\right)^{-1} e^{-t} e^{t \gamma}$ and, thus, for $t \geq 0$,
$$
0<\delta \leq \mathbb{E}\left\langle I\left(R^{n} \approx A,\left(T_{t}(W)\right)_{1} \in\left(p, p^{\prime}\right)\right) e^{t \gamma}\right\rangle \leq\left(1-p^{\prime}\right)^{-1} e^{-t(1-\gamma)} .
$$
Since $A$ satisfies Eq. (2.133), $1-\gamma=\mathbb{E}\left\langle I\left(R_{1,2}<a_{n}^{*}+\varepsilon\right)\right\rangle>0$, and letting $t \rightarrow+\infty$ we arrive at contradiction. \(\square\)

\section*{Chapter 3 \\ The Parisi Formula}

The main goal of this chapter is to prove the celebrated Parisi formula for the free energy in the mixed $p$-spin models. The Ruelle probability cascades studied in the previous chapter will be used in a number of different ways, but their most important role will be as an approximation of the asymptotic Gibbs measures that generate the overlap matrix in the thermodynamic limit. As we explained in Sect.2.4, a link between the Gibbs measure and the Ruelle probability cascades can be established using the Ghirlanda-Guerra identities and in this chapter we will show how these identities arise in the setting of the mixed $p$-spin models. In addition, the proof of the Parisi formula will be based on several other essential ideas, such as the Talagrand positivity principle, the Guerra replica symmetry breaking interpolation, and the Aizenman-Sims-Starr scheme.

\subsection*{3.1 Overview of the Parisi Formula}

In this chapter we will study the mixed $p$-spin model introduced in Eq. (1.12). Let us remind for convenience that its Hamiltonian
$$
\begin{equation*}
H_{N}(\sigma)=\sum_{p \geq 1} \beta_{p} H_{N, p}(\sigma) \tag{3.1}
\end{equation*}
$$
is defined by a linear combination of pure $p$-spin Hamiltonians
$$
\begin{equation*}
H_{N, p}(\sigma)=\frac{1}{N^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1} \ldots i_{p}} \sigma_{i_{1}} \cdots \sigma_{i_{p}}, \tag{3.2}
\end{equation*}
$$
where the random variables $\left(g_{i_{1} \ldots i_{p}}\right)$ are independent for all $p \geq 1$ and all $\left(i_{1}, \ldots, i_{p}\right)$ and have the standard Gaussian distribution. Thus, the Hamiltonian $H_{N}(\sigma)$ in Eq. (3.1) is a Gaussian process with the covariance
$$
\begin{equation*}
\mathbb{E} H_{N}\left(\sigma^{1}\right) H_{N}\left(\sigma^{2}\right)=N \xi\left(R_{1,2}\right), \tag{3.3}
\end{equation*}
$$
where the function
$$
\begin{equation*}
\xi(x)=\sum_{p \geq 1} \beta_{p}^{2} x^{p} . \tag{3.4}
\end{equation*}
$$
Let us introduce a related function that will be used throughout this chapter,
$$
\begin{equation*}
\theta(x)=x \xi^{\prime}(x)-\xi(x)=\sum_{p \geq 1}(p-1) \beta_{p}^{2} x^{p} . \tag{3.5}
\end{equation*}
$$
We remind that the coefficients $\left(\beta_{p}\right)$ are assumed to decrease fast enough to ensure that the process is well defined when the sum includes infinitely many terms. Let us begin by formulating the Parisi formula for the free energy in the mixed $p$-spin model that will be proved in this chapter. We will first give the standard formulation and then describe an equivalent representation in terms of the Ruelle probability cascades. Because of this connection, we will use some of the notation from the previous chapter. As in Eqs. (2.42) and (2.43), given $r \geq 1$, we consider two sequences of parameters,
$$
\begin{equation*}
0<\zeta_{0}<\ldots<\zeta_{r-1}<1 \tag{3.6}
\end{equation*}
$$
and
$$
\begin{equation*}
0=q_{0}<q_{1}<\ldots<q_{r}=1, \tag{3.7}
\end{equation*}
$$
only now we set $q_{r}=1$. We mentioned in Eq. (2.83) that these two sequences can be identified with the distribution function given by
$$
\begin{equation*}
\zeta\left(\left\{q_{p}\right\}\right)=\zeta_{p}-\zeta_{p-1}, \tag{3.8}
\end{equation*}
$$
for $p=0, \ldots, r$, with the convention that $\zeta_{-1}=0, \zeta_{r}=1$. The distribution function $\zeta$ is called the functional order parameter (f.o.p.). Let us consider i.i.d. standard Gaussian random variables $\left(\eta_{p}\right)_{0 \leq p \leq r}$ and define
$$
\begin{equation*}
X_{r}=\log 2 \operatorname{ch}\left(\eta_{0} \xi^{\prime}(0)^{1 / 2}+\sum_{1 \leq p \leq r} \eta_{p}\left(\xi^{\prime}\left(q_{p}\right)-\xi^{\prime}\left(q_{p-1}\right)\right)^{1 / 2}\right) . \tag{3.9}
\end{equation*}
$$
Notice that $\xi^{\prime}(0) \neq 0$ if and only if $\beta_{1} \neq 0$ in Eq. (3.1). Recursively over $0 \leq l \leq$ $r-1$, we define
$$
\begin{equation*}
X_{l}=\frac{1}{\zeta_{l}} \log \mathbb{E}_{l} \exp \zeta_{l} X_{l+1}, \tag{3.10}
\end{equation*}
$$
where $\mathbb{E}_{l}$ denotes the expectation with respect to $\eta_{l+1}$ only. Notice that $X_{0}$ is a function of $\eta_{0}$. Finally, we define the so-called Parisi functional by
$$
\begin{equation*}
\mathscr{P}(\zeta)=\mathbb{E} X_{0}-\frac{1}{2} \sum_{0 \leq p \leq r-1} \zeta_{p}\left(\theta\left(q_{p+1}\right)-\theta\left(q_{p}\right)\right) . \tag{3.11}
\end{equation*}
$$

The main goal of this chapter is to prove the following formula for the free energy in the mixed $p$-spin models.

Theorem 3.1 (The Parisi Formula). The limit of the free energy equals
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma)=\inf _{\zeta} \mathscr{P}(\zeta) . \tag{3.12}
\end{equation*}
$$
The infimum is taken over all distribution functions of the type (3.8) or, in other words, over all $r \geq 1$ and sequences (3.6) and (3.7). We remind that, as in Eq. (1.16), we did not include the inverse temperature parameter $\beta$ in the free energy in Eq. (3.12), since we can think of it as a factor in the parameters $\left(\beta_{p}\right)$ in Eq. (3.1). It is customary to relax the definition (3.6) to allow non-strict inequalities $0 \leq \zeta_{0}$ and $\zeta_{r-1} \leq 1$ and, if $\zeta_{0}=0$, to interpret Eq. (3.10) for $l=0$ as $X_{0}=\mathbb{E}_{0} X_{1}$ which corresponds to the limit $\zeta_{0} \downarrow 0$. Including these cases, obviously, does not affect the infimum of $\mathscr{P}(\zeta)$ on the right-hand side of Eq.(3.12), so we can assume Eq. (3.6). Next, we will explain a formal connection of the Parisi formula to the Ruelle probability cascades by showing how the functional $\mathscr{P}(\zeta)$ in Eq. (3.11) can be represented in terms of the cascade corresponding to the parameters (3.6) and (3.7).

The recursive construction (3.10) should look familiar, since we have seen a similar construction in Eq. (2.51) and Theorem 2.9. Clearly, the uniform random variables $\left(\omega_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ in Theorem 2.9 can be used to generate any other random variables and here we will use them to generate the following Gaussian sequences. As in Eq. (2.76), let $\left(\eta_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ be a sequence of i.i.d. standard Gaussian random variables indexed by all non-root vertices of the tree $\mathscr{A}$ in Eq. (2.40) and let $\eta_{0}$ be another independent standard Gaussian random variable. Given a nondecreasing function $\psi:[0, \infty) \rightarrow[0, \infty)$, consider a family of Gaussian random variables
$$
\begin{equation*}
g_{\psi}\left(h_{\alpha}\right)=\eta_{0} \psi(0)^{1 / 2}+\sum_{\beta \in p(\alpha)} \eta_{\beta}\left(\psi\left(q_{|\beta|}\right)-\psi\left(q_{|\beta|-1}\right)\right)^{1 / 2}, \tag{3.13}
\end{equation*}
$$
indexed by the sequence of vectors $\left(h_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ defined in Eq. (2.61). Recall that $p(\alpha)$ denotes the path (2.41) from the root $\emptyset$ of the tree $\mathscr{A}$ to the vertex $\alpha$ and $|\beta|$ is the distance of the vertex $\beta$ from the root. Similarly to Eq. (2.67), the covariance of the Gaussian process (3.13) is given by
$$
\begin{equation*}
\mathbb{E} g_{\psi}\left(h_{\alpha}\right) g_{\psi}\left(h_{\beta}\right)=\psi\left(h_{\alpha} \cdot h_{\beta}\right) . \tag{3.14}
\end{equation*}
$$
Below, we will use this process for $\psi=\xi^{\prime}$ and $\psi=\theta$, and the first term $\eta_{0} \psi(0)^{1 / 2}$ in Eq. (3.13) was specifically included to cover the case when $\xi^{\prime}(0) \neq 0$. Let us recall the sequence $\left(v_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ defined in Eq. (2.46), which describes the weights of the Ruelle probability cascade in Eq. (2.62) corresponding to the parameters (3.6) and (3.7). Theorem 2.9 implies the following representation.

Lemma 3.1. The Parisi functional $\mathscr{P}(\zeta)$ in Eq. (3.11) can be represented as
$$
\begin{equation*}
\mathscr{P}(\zeta)=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} 2 \operatorname{ch} g_{\xi^{\prime}}\left(h_{\alpha}\right)-\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp g_{\theta}\left(h_{\alpha}\right) . \tag{3.15}
\end{equation*}
$$
Proof. We will apply Theorem 2.9 separately to the first and second term in Eq. (3.15). For the first term, let us fix $\eta_{0}$ in Eqs. (3.9) and (3.13) and, for a moment, think of the function $X_{r}=X_{r}\left(\eta_{1}, \ldots, \eta_{r}\right)$ as a function of $\eta_{1}, \ldots, \eta_{r}$ only. Then, the recursive constructions (3.10) and (2.51) are identical and, using Theorem 2.9 conditionally on $\eta_{0}$ and then averaging in $\eta_{0}$, imply that
$$
\begin{aligned}
\mathbb{E} X_{0} & =\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp \log 2 \operatorname{ch} g_{\xi^{\prime}}\left(h_{\alpha}\right) \\
& =\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} 2 \operatorname{ch} g_{\xi^{\prime}}\left(h_{\alpha}\right) .
\end{aligned}
$$
For the second term in Eq. (3.15), since $\theta(0)=0$, we need to show that the recursive construction (2.51), applied now to the function
$$
X_{r}=X_{r}\left(\eta_{1}, \ldots, \eta_{r}\right)=\sum_{1 \leq p \leq r} \eta_{p}\left(\theta\left(q_{p}\right)-\theta\left(q_{p-1}\right)\right)^{1 / 2},
$$
will produce the second term in Eq. (3.11). Equation (2.51) for $l=r-1$ implies that (notice that $\mathbb{E}_{r-1}$ is now the expectation with respect to $\eta_{r}$ only)
$$
\begin{aligned}
X_{r-1}\left(\eta_{1}, \ldots, \eta_{r-1}\right)= & \sum_{1 \leq p \leq r-1} \eta_{p}\left(\theta\left(q_{p}\right)-\theta\left(q_{p-1}\right)\right)^{1 / 2} \\
& +\frac{1}{2} \zeta_{r-1}\left(\theta\left(q_{r}\right)-\theta\left(q_{r-1}\right)\right) .
\end{aligned}
$$
The second term is constant and we observe that a constant added to Eq. (2.50), $X_{r}+c$, propagates through Eq. (2.51) and we end up with $X_{0}+c$. Therefore, we can proceed by induction on $r$ to conclude that the second terms in Eqs. (3.15) and (3.11) are equal. \(\square\)

The right-hand side of Eq. (3.15) is reminiscent of the Aizenman-Sims-Starr representation in Eq. (1.58), especially, if we write Eq. (3.15) as
$$
\begin{equation*}
\mathscr{P}(\zeta)=\mathbb{E} \log \left\langle 2 \operatorname{ch} g_{\xi^{\prime}}(\sigma)\right\rangle-\mathbb{E} \log \left\langle\exp g_{\theta}(\sigma)\right\rangle, \tag{3.16}
\end{equation*}
$$
where $\langle\cdot\rangle$ is the average with respect to the random measure $G$ defined in Eq. (2.62) by $G\left(h_{\alpha}\right)=v_{\alpha}$. For simplicity of notation, in Chap. 1 we considered the Aizenman-Sims-Starr scheme only for the classical Sherrington-Kirkpatrick model, for which $\xi(x)=\beta^{2} x^{2}, \xi^{\prime}(x)=2 \beta^{2} x$, and $\theta(x)=\beta^{2} x^{2}$. If we compare the covariance of the Gaussian process (3.13) in Eq. (3.14) for $\psi=\xi^{\prime}$ and $\psi=\theta$ with the covariance (1.59) of the Gaussian processes $\left(z_{N}(\sigma)\right)$ and $\left(y_{N}(\sigma)\right)$ that appear in the Aizenman-Sims-Starr representation, the similarity between Eqs. (3.16) and (1.58)
is quite complete. Of course, as we mentioned a number of times before, this is not a coincidence, but rather a consequence of the main result of the last chapter. Once we prove that the Gibbs measure in the mixed $p$-spin model asymptotically satisfies the Ghirlanda-Guerra identities, Theorem 2.13 and the discussion after its proof will imply that, in some sense, the Gibbs measure looks like the Ruelle probability cascades.

\subsection*{3.2 The Ghirlanda-Guerra Identities}

In this section, we will see how the Ghirlanda-Guerra identities that appeared in the last chapter in the setting of the Ruelle probability cascades arise in the setting of the mixed $p$-spin models. As we mentioned before, these identities were first discovered by Ghirlanda and Guerra in the setting of the mixed $p$-spin models, where, as we will see below, they follow from some general principle of the concentration of the Hamiltonian that holds under mild assumptions and can be proved in a wide variety of situations. Originally, this concentration principle was proved on average over the parameters $\left(\beta_{p}\right)$ in Eq. (3.1) in the mixed $p$-spin model, but later on it was realized that the core idea is widely applicable if we utilize the mixed $p$-spin Hamiltonian in the role of a perturbation Hamiltonian. Namely, for all $p \geq 1$, let us consider
$$
\begin{equation*}
g_{p}(\sigma)=\frac{1}{N^{p / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1} \ldots i_{p}}^{\prime} \sigma_{i_{1}} \ldots \sigma_{i_{p}}, \tag{3.17}
\end{equation*}
$$
where the coefficients $\left(g_{i_{1} \ldots i_{p}}^{\prime}\right)$ are again i.i.d. standard Gaussian random variables independent of all the random variables in Eq. (3.1), and define
$$
\begin{equation*}
g(\sigma)=\sum_{p \geq 1} 2^{-p} x_{p} g_{p}(\sigma) \tag{3.18}
\end{equation*}
$$
for some parameters $\left(x_{p}\right)_{p \geq 1}$ that will always belong to the interval $x_{p} \in[0,3]$ for all $p \geq 1$. For simplicity of notation, we will keep the dependence of $g(\sigma)$ on $N$ implicit. This Gaussian process is of the same nature as the mixed $p$-spin Hamiltonian Eq. (3.1) except for a different normalization in Eq. (3.17), which implies that
$$
\begin{equation*}
\mathbb{E} g\left(\sigma^{1}\right) g\left(\sigma^{2}\right)=\sum_{p \geq 1} 4^{-p} x_{p}^{2} R_{1,2}^{p} . \tag{3.19}
\end{equation*}
$$
In other words, $g(\sigma)$ is of a smaller (constant) order than $H_{N}(\sigma)$ because of the additional factor $N^{-1 / 2}$. Given an arbitrary Hamiltonian $H(\sigma)$ on $\Sigma_{N}$, either random or nonrandom, let us consider a model with the perturbed Hamiltonian
$$
\begin{equation*}
H^{\text {pert }}(\boldsymbol{\sigma})=H(\boldsymbol{\sigma})+s g(\boldsymbol{\sigma}), \tag{3.20}
\end{equation*}
$$
for some parameter $s \geq 0$. Of course, the main example we have in mind will be given by the mixed $p$-spin Hamiltonian $H(\sigma)=H_{N}(\sigma)$ in Eq. (3.1), but the case of nonrandom Hamiltonians $H(\sigma)$ will also have important applications, specifically, in the Talagrand positivity principle in Sect. 3.3. What is the advantage of adding the perturbation term (3.18) to the original Hamiltonian of the model? The answer to this question lies in the fact that, under certain conditions, this perturbation term allows us to regularize the Gibbs measure and force it to satisfy useful properties without affecting our mail goal-the computation of the free energy. Using Eq. (3.19) and the independence of $g(\sigma)$ and $H(\sigma)$, it is easy to see that
$$
\begin{align*}
\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H(\sigma) & \leq \frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp (H(\sigma)+s g(\sigma)) \\
& \leq \frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H(\sigma)+\frac{s^{2}}{2 N} \sum_{p \geq 1} 4^{-p} x_{p}^{2} . \tag{3.21}
\end{align*}
$$
Both inequalities follow from Jensen's inequality applied either to the sum or the expectation with respect to $g(\sigma)$ conditionally on $H(\sigma)$. This implies that if we let $s=s_{N}$ in Eq. (3.20) depend on $N$ in such a way that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} N^{-1} s_{N}^{2}=0, \tag{3.22}
\end{equation*}
$$
then the limit of the free energy is unchanged by the perturbation term $\operatorname{sg}(\sigma)$. On the other hand, if $s=s_{N}$ is not too small, then the perturbation term has a non-trivial influence on the Gibbs measure of the model, as we shall see below. This is one of the most influential ideas in spin glasses. Let us formulate a condition under which the perturbation Hamiltonian Eq. (3.18) will force the Gibbs measure to satisfy the Ghirlanda-Guerra identities and explain exactly in what sense these identities hold. Let
$$
\begin{equation*}
G_{N}(\sigma)=\frac{\exp H^{\text {pert }}(\sigma)}{Z_{N}} \text { where } Z_{N}=\sum_{\sigma \in \Sigma_{N}} \exp H^{\text {pert }}(\sigma) \tag{3.23}
\end{equation*}
$$
be the Gibbs measure corresponding to the perturbed Hamiltonian Eq. (3.20) and, as usual, let $\langle\cdot\rangle$ denote the average with respect to $G_{N}^{\otimes \infty}$. Consider a function
$$
\begin{equation*}
\varphi=\log Z_{N}=\log \sum_{\sigma \in \Sigma_{N}} \exp (H(\sigma)+s g(\sigma)), \tag{3.24}
\end{equation*}
$$
that will be viewed as a random function $\varphi=\varphi\left(\left(x_{p}\right)\right)$ of the parameters $\left(x_{p}\right)$, and suppose that
$$
\begin{equation*}
\sup \left\{\mathbb{E}|\varphi-\mathbb{E} \varphi|: 0 \leq x_{p} \leq 3, p \geq 1\right\} \leq v_{N}(s) \tag{3.25}
\end{equation*}
$$
for some function $v_{N}(s)$ that describes how well $\varphi\left(\left(x_{p}\right)\right)$ is concentrated around its expected value uniformly over all possible choices of the parameters $\left(x_{p}\right)$ from the
interval [0, 3]. Our main condition about the model will be expressed in terms of this concentration function, namely, that there exists a sequence $s=s_{N}$ such that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} s_{N}=\infty \text { and } \lim _{N \rightarrow \infty} s_{N}^{-2} v_{N}\left(s_{N}\right)=0 . \tag{3.26}
\end{equation*}
$$
Under this assumption, the perturbation term will force the Gibbs measure to satisfy the Ghirlanda-Guerra identities, which, of course, will be useful only if the sequence $s_{N}$ also satisfies Eq. (3.22) and the perturbation term does not affect the limit of the free energy. For any $n \geq 2, p \geq 1$ and any function $f$ of the overlaps $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$ of $n$ replicas, let us define
$$
\begin{equation*}
\Delta(f, n, p)=\left|\mathbb{E}\left\langle f R_{1, n+1}^{p}\right\rangle-\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}^{p}\right\rangle-\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{p}\right\rangle\right| . \tag{3.27}
\end{equation*}
$$
This is the familiar expression that appeared in Eq. (2.80) in the setting of the Ruelle probability cascades, with $\psi(x)=x^{p}$. Here, each quantity (3.27) depends on the parameters $\left(x_{p}\right)_{p \geq 1}$ in the perturbation Hamiltonian Eq. (3.18) and the Ghirlanda-Guerra identities hold asymptotically on average over these parameters, in the following sense. If we think of $\left(x_{p}\right)_{p \geq 1}$ as a sequence of i.i.d. random variables with the uniform distribution on $[1,2]$ and denote by $\mathbb{E}_{x}$ the expectation with respect to such sequence, then the following holds.

Theorem 3.2 (The Ghirlanda-Guerra Identities). If $s=s_{N}$ in Eqs. (3.20) and (3.26) holds then
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \mathbb{E}_{x} \Delta(f, n, p)=0 \tag{3.28}
\end{equation*}
$$
for any $p \geq 1, n \geq 2$ and any bounded measurable function $f=f\left(\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}\right)$.
The fact that these identities hold on average will be sufficient, because Eq. (3.28) will allow us to choose the parameters $\left(x_{p}^{N}\right)$ in the perturbation Hamiltonian that depend on $N$ such that, asymptotically, the Ghirlanda-Guerra identities hold with this specific choice of perturbation rather than on average. There will be other considerations involved, so we will make this choice later, but it should be emphasized that in the end the asymptotic Gibbs measures constructed via the Dovbysh-Sudakov representation will satisfy these identities exactly and not on average. Before we prove Theorem 3.2, let us give two examples of the models for which one can choose the sequence $s_{N}$ such that the conditions (3.22) and (3.26) are satisfied. Both examples will be based on the Gaussian concentration inequality in Theorem 1.2.

Example 3.1 (Nonrandom Hamiltonian). If $H(\sigma)$ is nonrandom, then we can use Theorem 1.2 with the measure $G(\sigma)=\exp H(\sigma)$ on $\Sigma_{N}$. Since, by Eq. (3.19),
$$
\mathbb{E} g(\sigma)^{2}=\sum_{p \geq 1} 4^{-p} x_{p}^{2} \leq 3
$$
if all $0 \leq x_{p} \leq 3$, Theorem 1.2 implies that $\mathbb{E}(\varphi-\mathbb{E} \varphi)^{2} \leq 24 s^{2}$ and Eq. (3.25) holds with $v_{N}(s)=5 s$. Therefore, both Eqs. (3.22) and (3.26) hold if we can take $s_{N}=N^{\gamma}$ for any $0<\gamma<1 / 2$.

Example 3.2 (Mixed $p$-spin Hamiltonian). If $H(\sigma)=H_{N}(\sigma)$ is the mixed $p$-spin Hamiltonian in Eq. (3.1) then we can use Theorem 1.2 with the counting measure $G$ on $\Sigma_{N}$. By Eqs. (3.3) and (3.19),
$$
\mathbb{E}\left(H_{N}(\sigma)+s g(\sigma)\right)^{2} \leq N \xi(1)+3 s^{2}
$$
if all $0 \leq x_{p} \leq 3$ and Theorem 1.2 implies that $\mathbb{E}(\varphi-\mathbb{E} \varphi)^{2} \leq 8\left(N \xi(1)+3 s^{2}\right)$. Hence, Eq. (3.25) holds with $v_{N}(s)=5\left(N \xi(1)+s^{2}\right)^{1 / 2}$ and both Eqs. (3.22) and (3.26) hold if we can take $s_{N}=N^{\gamma}$ for any $1 / 4<\gamma<1 / 2$.

In addition to the concentration inequality (3.25), the proof of Theorem 3.2 will utilize some simple properties of convex functions. The following lemma quantifies the fact that if two convex functions are close to each other then their derivatives are also close.

Lemma 3.2. If $\varphi(x)$ and $\phi(x)$ are two differentiable convex functions then, for any $y>0$,
$$
\begin{equation*}
\left|\varphi^{\prime}(x)-\phi^{\prime}(x)\right| \leq \phi^{\prime}(x+y)-\phi^{\prime}(x-y)+\frac{\delta}{y}, \tag{3.29}
\end{equation*}
$$
where $\delta=|\varphi(x+y)-\phi(x+y)|+|\varphi(x-y)-\phi(x-y)|+|\varphi(x)-\phi(x)|$.
Proof. The convexity of $\phi$ implies that, for any $y>0$,
$$
\phi(x+y)-\phi(x) \leq y \phi^{\prime}(x+y) \text { and } \phi^{\prime}(x-y) \leq \phi^{\prime}(x) \text {. }
$$
Therefore,
$$
\phi(x+y)-\phi(x) \leq y\left(\phi^{\prime}(x)+\phi^{\prime}(x+y)-\phi^{\prime}(x-y)\right) .
$$
The convexity of $\varphi$ and the definition of $\delta$ imply
$$
\begin{aligned}
y \varphi^{\prime}(x) & \leq \varphi(x+y)-\varphi(x) \leq \phi(x+y)-\phi(x)+\delta \\
& \leq y\left(\phi^{\prime}(x)+\phi^{\prime}(x+y)-\phi^{\prime}(x-y)\right)+\delta .
\end{aligned}
$$
Similarly, one can show that
$$
y \varphi^{\prime}(x) \geq y\left(\phi^{\prime}(x)-\phi^{\prime}(x+y)+\phi^{\prime}(x-y)\right)-\delta
$$
and combining these two inequalities finishes the proof. \(\square\)

The main idea behind the Ghirlanda-Guerra identities is that, for each $p \geq 1$, the presence of the term $g_{p}(\sigma)$ in the perturbation Hamiltonian Eq. (3.18) provides some information about the $p$ th moment of the overlaps, which can be deduced from the following concentration inequality mentioned at the beginning of this section.

Theorem 3.3. For any $p \geq 1$, if $s>0$ is such that $s^{-2} v_{N}(s) \leq 4^{-p}$ then
$$
\begin{equation*}
\int_{1}^{2} \mathbb{E}\langle | g_{p}(\sigma)-\mathbb{E}\left\langle g_{p}(\sigma)\right\rangle| \rangle d x_{p} \leq 2+48 \sqrt{v_{N}(s)} . \tag{3.30}
\end{equation*}
$$
Of course, the condition (3.26) will ensure that the assumption $s^{-2} v_{N}(s) \leq 4^{-p}$ is satisfied for $s=s_{N}$ and $N$ large enough. We will see below that the Ghirlanda-Guerra identities are obtained simply by testing the concentration of $g_{p}(\sigma)$ on an arbitrary function of the overlaps.

Proof. Given the function $\varphi$ in Eq. (3.24), we define $\phi=\mathbb{E} \varphi$. Let us fix $p \geq 1$ and denote $s_{p}=s 2^{-p}$. Throughout the proof, we will think of $\varphi$ and $\phi$ as the functions of $x=x_{p}$ only and work with one term,
$$
s 2^{-p} x_{p} g_{p}(\sigma)=x s_{p} g_{p}(\sigma),
$$
in the perturbation Hamiltonian Eq. (3.18). First, let us observe that
$$
\begin{equation*}
\varphi^{\prime}(x)=s_{p}\left\langle g_{p}(\sigma)\right\rangle \text { and } \phi^{\prime}(x)=s_{p} \mathbb{E}\left\langle g_{p}(\sigma)\right\rangle . \tag{3.31}
\end{equation*}
$$
Since the covariance $\mathbb{E} g_{p}\left(\sigma^{1}\right) g_{p}\left(\sigma^{2}\right)=R_{1,2}^{p}$, the Gaussian integration by parts in Lemma 1.1 implies that
$$
\begin{equation*}
\phi^{\prime}(x)=s_{p} \mathbb{E}\left\langle g_{p}(\sigma)\right\rangle=x s_{p}^{2}\left(1-\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle\right) \in\left[0,2 x s_{p}^{2}\right] . \tag{3.32}
\end{equation*}
$$
Differentiating the derivative $\phi^{\prime}(x)$ in Eq. (3.31), it is easy to see that
$$
\phi^{\prime \prime}(x)=s_{p}^{2} \mathbb{E}\left(\left\langle g_{p}(\sigma)^{2}\right\rangle-\left\langle g_{p}(\sigma)\right\rangle^{2}\right)=s_{p}^{2} \mathbb{E}\left\langle\left(g_{p}(\sigma)-\left\langle g_{p}(\sigma)\right\rangle\right)^{2}\right\rangle,
$$
and integrating this over the interval $1 \leq x \leq 2$ and using Eq. (3.32) imply
$$
s_{p}^{2} \int_{1}^{2} \mathbb{E}\left\langle\left(g_{p}(\sigma)-\left\langle g_{p}(\sigma)\right\rangle\right)^{2}\right\rangle d x=\phi^{\prime}(2)-\phi^{\prime}(1) \leq 4 s_{p}^{2}
$$
If we cancel $s_{p}^{2}$ on both sides then Jensen's inequality implies that
$$
\begin{equation*}
\int_{1}^{2} \mathbb{E}\langle | g_{p}(\boldsymbol{\sigma})-\left\langle g_{p}(\boldsymbol{\sigma})\right\rangle| \rangle d x \leq 2 . \tag{3.33}
\end{equation*}
$$
To prove Eq. (3.30), it remains to approximate $\left\langle g_{p}(\sigma)\right\rangle$ by $\mathbb{E}\left\langle g_{p}(\sigma)\right\rangle$ and this is where the convexity plays its role. Since $\varphi(x)$ and $\phi(x)$ are convex and differentiable, we can apply the inequality (3.29). We will consider $1 \leq x \leq 2$ and $0 \leq y \leq 1$, in which case $0 \leq x-y, x, x+y \leq 3$ and we can use the definition (3.25) to conclude that $\delta$ in Eq. (3.29) satisfies $\mathbb{E} \delta \leq 3 v_{N}(s)$. Averaging the inequality (3.29) implies
$$
\begin{equation*}
\mathbb{E}\left|\varphi^{\prime}(x)-\phi^{\prime}(x)\right| \leq \phi^{\prime}(x+y)-\phi^{\prime}(x-y)+\frac{3 v_{N}(s)}{y} . \tag{3.34}
\end{equation*}
$$

By Eq. (3.32), $\left|\phi^{\prime}(x)\right| \leq 6 s_{p}^{2}$ for all $0 \leq x \leq 3$ and, by the mean value theorem,
$$
\begin{aligned}
\int_{1}^{2}\left(\phi^{\prime}(x+y)-\phi^{\prime}(x-y)\right) d x= & \phi(2+y)-\phi(2-y) \\
& -\phi(1+y)+\phi(1-y) \leq 24 y s_{p}^{2} .
\end{aligned}
$$
Therefore, integrating Eq. (3.34) and recalling Eq. (3.31), we get
$$
\begin{equation*}
\int_{1}^{2} \mathbb{E}\left|\left\langle g_{p}(\sigma)\right\rangle-\mathbb{E}\left\langle g_{p}(\sigma)\right\rangle\right| d x \leq 24\left(y s_{p}+\frac{v_{N}(s)}{y s_{p}}\right) . \tag{3.35}
\end{equation*}
$$
The minimum of the right-hand side over $y>0$ is equal to $48 v_{N}(s)^{1 / 2}$ and is achieved at $y=v_{N}(s)^{1 / 2} / s_{p}$. Throughout the argument we assumed that $0 \leq y \leq 1$ and this is guaranteed by the condition $s^{-2} v_{N}(s) \leq 4^{-p}$. Combining Eq. (3.35) with this optimal choice of $y$ and Eq. (3.33) implies Eq. (3.30). \(\square\)

Proof (Theorem 3.2). Let us fix $n \geq 2$ and consider a bounded function $f=f\left(R^{n}\right)$ of the overlaps of $n$ replicas. Without loss of generality, we can assume that $|f| \leq 1$. Then,
$$
\begin{equation*}
\left|\mathbb{E}\left\langle f g_{p}\left(\sigma^{1}\right)\right\rangle-\mathbb{E}\langle f\rangle \mathbb{E}\left\langle g_{p}(\sigma)\right\rangle\right| \leq \mathbb{E}\langle | g_{p}(\sigma)-\mathbb{E}\left\langle g_{p}(\sigma)\right\rangle| \rangle . \tag{3.36}
\end{equation*}
$$
We can think of the left-hand side as a way to test the concentration of the process $\left(g_{p}(\sigma)\right)$ on some function of the overlaps, $f\left(R^{n}\right)$. Using the Gaussian integration by parts formula in Lemma 1.1 and recalling the factor $s 2^{-p} x_{p}$ in front of $g_{p}(\sigma)$ in Eq. (3.20),
$$
\mathbb{E}\left\langle g_{p}(\sigma)\right\rangle=s 2^{-p} x_{p}\left(1-\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle\right),
$$
and, by the formula (1.29) in the Exercise 1.1 below Lemma 1.1,
$$
\mathbb{E}\left\langle f g_{p}\left(\sigma^{1}\right)\right\rangle=s 2^{-p} x_{p} \mathbb{E}\left\langle f\left(\sum_{l=1}^{n} R_{1, l}^{p}-n R_{1, n+1}^{p}\right)\right\rangle .
$$
Therefore, since the self-overlap $R_{1,1}=1$, the left-hand side of Eq. (3.36) equals $s 2^{-p} x_{p} n \Delta(f, n, p)$, where $\Delta(f, n, p)$ was defined in Eq.(3.27). Integrating the inequality (3.36) over $1 \leq x_{p} \leq 2$ and using Theorem 3.3 imply
$$
\begin{equation*}
s 2^{-p} n \int_{1}^{2} \Delta(f, n, p) d x_{p} \leq 2+48 \sqrt{v_{N}(s)}, \tag{3.37}
\end{equation*}
$$
if $s^{-2} v_{N}(s) \leq 4^{-p}$. If we divide both sides by $s 2^{-p} n$ and then average over all ( $x_{p}$ ) on the interval $[1,2]$, using Fubini's theorem, we get
$$
\begin{equation*}
\mathbb{E}_{x} \Delta(f, n, p) \leq \frac{2^{p}}{n}\left(\frac{2}{s}+48 \frac{\sqrt{v_{N}(s)}}{s}\right), \tag{3.38}
\end{equation*}
$$
if $s^{-2} v_{N}(s) \leq 4^{-p}$. Using this bound for $s=s_{N}$ that satisfies the condition (3.26) implies the Ghirlanda-Guerra identities in Eq. (3.28). \(\square\)

\subsection*{3.3 The Talagrand Positivity Principle}

Primarily, the Ghirlanda-Guerra identities will be used in their exact form, once we pass to the limit, to characterize the asymptotic Gibbs measures. However, we will need one corollary of these identities-the positivity of the overlap-for systems of finite size, when $N$ is large but finite. In the case when the Ghirlanda-Guerra identities are exact, this was proved in Talagrand's positivity principle in Theorem 2.16. We will need an analogue of this result in some approximate sense when the Ghirlanda-Guerra identities also hold approximately on average $\mathbb{E}_{x}$ over the parameters $\left(x_{p}\right)$ in the perturbation Hamiltonian Eq. (3.18), as in Theorem 3.2. We will be able to prove such result uniformly over all Hamiltonians $H(\sigma)$ in Eq. (3.20); so, in this section, $H(\sigma)$ is an arbitrary nonrandom Hamiltonian on $\Sigma_{N}$ and $G_{N}$ is the Gibbs measure (3.23) corresponding to the perturbed Hamiltonian in Eq. (3.20), $H^{\text {pert }}(\sigma)=H(\sigma)+s g(\sigma)$. The following holds.

Theorem 3.4 (Talagrand's Positivity Principle). If $s=s_{N}$ in Eq. (3.20) is such that $\lim _{N \rightarrow \infty} s_{N}=\infty$ then, for any $\varepsilon>0$,
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \sup _{H(\sigma)} \mathbb{E}_{x} \mathbb{E} G_{N}^{\otimes 2}\left(R_{1,2} \leq-\varepsilon\right)=0 . \tag{3.39}
\end{equation*}
$$
Notice that here we only need the first part of the assumption (3.26). The general idea of the proof will be the same as in Theorem 2.16 and we only need to adapt it slightly to take into account that the Ghirlanda-Guerra identities hold in some approximate sense. First of all, let us recall that in the Example 3.1 below Theorem 3.2 we showed that, whenever $H(\sigma)$ is nonrandom, one can take $v_{N}(s)=5 s$ in Eq. (3.25). In particular, Eq. (3.38) implies that
$$
\begin{equation*}
\mathbb{E}_{x} \Delta(f, n, p) \leq \frac{2^{p}}{n}\left(\frac{2}{s}+48 \sqrt{\frac{5}{s}}\right) \tag{3.40}
\end{equation*}
$$
if $5 / s \leq 4^{-p}$. It is crucial that this bound does not depend on $H(\sigma)$. Similarly to Eq. (3.27), let us define
$$
\Delta(f, n, \psi)=\left|\mathbb{E}\left\langle f \psi\left(R_{1, n+1}\right)\right\rangle-\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle\psi\left(R_{1,2}\right)\right\rangle-\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f \psi\left(R_{1, l}\right)\right\rangle\right|
$$
for any continuous function $\psi:[-1,1] \rightarrow \mathbb{R}$. If we approximate $\psi$ uniformly by polynomials and use the bound (3.40) for $s=s_{N}$ such that $s_{N} \rightarrow \infty$, we can see that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \sup _{H(\sigma)} \mathbb{E}_{x} \Delta(f, n, \Psi)=0 . \tag{3.41}
\end{equation*}
$$
This observation will be the main tool in the proof of Theorem 3.4. The rest of the proof will mimic the argument of Theorem 2.16 and, at the same time, approximate indicators of sets by continuous functions.

Proof (Theorem 3.4). Given $\varepsilon>0$, let us fix any integer $n>1+2 \varepsilon^{-1}$ and, for $2 \leq k \leq n$, define
$$
a_{k}=-\varepsilon+\frac{k-2}{n-2} \times \frac{\varepsilon}{2} .
$$
Notice that $-\varepsilon=a_{2}<\ldots<a_{n}=-\varepsilon / 2$. For $2 \leq k \leq n$, let us define the events
$$
A_{k}=\left\{\left(\sigma^{l}\right)_{l \leq k}: R_{l, l^{\prime}} \leq a_{k}, 1 \leq l \neq l^{\prime} \leq k\right\} .
$$
In particular, $A_{2}=\left\{R_{1,2} \leq-\varepsilon\right\}$ and $A_{n}=\emptyset$, since our choice of $n>1+2 \varepsilon^{-1}$ implies that for $\left(\sigma^{1}, \ldots, \sigma^{n}\right) \in A_{n}$,
$$
0 \leq N^{-1}\left\|\sum_{l \leq n} \sigma^{l}\right\|^{2}=n+\sum_{l \neq l^{\prime}} R_{l, l^{\prime}} \leq n-n(n-1) \frac{\varepsilon}{2}<0 .
$$
Since $a_{k}<a_{k+1}$, for $2 \leq k \leq n-1$, we have the following relation between two consecutive events:
$$
\begin{aligned}
I_{A_{k+1}} & \geq I_{A_{k}} \prod_{l \leq k} I\left(R_{l, k+1} \leq a_{k+1}\right)=I_{A_{k}} \prod_{l \leq k}\left(1-I\left(R_{l, k+1}>a_{k+1}\right)\right) \\
& \geq I_{A_{k}}-\sum_{l \leq k} I_{A_{k}} I\left(R_{l, k+1}>a_{k+1}\right) .
\end{aligned}
$$
If we let $\psi_{k}(x)$ be a continuous function equal to 0 for $x \leq a_{k}, 1$ for $x \geq a_{k+1}$, and linear on the interval $\left[a_{k}, a_{k+1}\right]$ then $\left.I(x\rangle a_{k+1}\right) \leq \psi_{k}(x)$ and, therefore,
$$
I_{A_{k+1}} \geq I_{A_{k}}-\sum_{l \leq k} I_{A_{k}} \psi_{k}\left(R_{l, k+1}\right)
$$
Integrating this inequality and using the symmetry between replicas, we get
$$
\begin{align*}
\mathbb{E}\left\langle I_{A_{k+1}}\right\rangle & \geq \mathbb{E}\left\langle I_{A_{k}}\right\rangle-\sum_{l \leq k} \mathbb{E}\left\langle I_{A_{k}} \psi_{k}\left(R_{l, k+1}\right)\right\rangle \\
& =\mathbb{E}\left\langle I_{A_{k}}\right\rangle-k \mathbb{E}\left\langle I_{A_{k}} \psi_{k}\left(R_{1, k+1}\right)\right\rangle . \tag{3.42}
\end{align*}
$$
Let us now consider Eq. (3.41) for $\Delta_{k}:=\Delta\left(I_{A_{k}}, k, \psi_{k}\right)$. Observe that $I_{A_{k}} \psi_{k}\left(R_{1, l}\right)=0$ for $l=2, \ldots, k$, since $R_{1, l}<a_{k}$ on the event $A_{k}$, while $\psi_{k}(x)=0$ for $x \leq a_{k}$. Therefore,
$$
\Delta_{k}=\left|\mathbb{E}\left\langle I_{A_{k}} \psi_{k}\left(R_{1, k+1}\right)\right\rangle-\frac{1}{k} \mathbb{E}\left\langle I_{A_{k}}\right\rangle \mathbb{E}\left\langle\psi_{k}\left(R_{1,2}\right)\right\rangle\right|,
$$
and Eq. (3.42) implies that
$$
\begin{equation*}
\mathbb{E}\left\langle I_{A_{k+1}}\right\rangle \geq \mathbb{E}\left\langle I_{A_{k}}\right\rangle-\mathbb{E}\left\langle I_{A_{k}}\right\rangle \mathbb{E}\left\langle\psi_{k}\left(R_{1,2}\right)\right\rangle-\Delta_{k} . \tag{3.43}
\end{equation*}
$$
Let us denote $a=\mathbb{E}\left\langle I_{A_{2}}\right\rangle$ and $\Delta=\max \left\{\Delta_{k}: 2 \leq k \leq n-1\right\}$. With this notation, the inequality $1-\psi_{k}(x) \geq I(x \leq-\varepsilon)$ implies that $1-\mathbb{E}\left\langle\psi_{k}\left(R_{1,2}\right)\right\rangle \geq a$ and Eq. (3.43) implies that $\mathbb{E}\left\langle I_{A_{k+1}}\right\rangle \geq a \mathbb{E}\left\langle I_{A_{k}}\right\rangle-\Delta$. By induction on $k$, one can easily show that $\mathbb{E}\left\langle I_{A_{k}}\right\rangle \geq a^{k-2}-(k-2) \Delta$ and, recalling the fact that $A_{n}=\emptyset$, we get
$$
0=\mathbb{E}\left\langle I_{A_{n}}\right\rangle \geq a^{n-2}-(n-2) \Delta .
$$
Solving this inequality for $a$ and averaging over the parameters $\left(x_{p}\right)$ give
$$
\mathbb{E}_{x} a=\mathbb{E}_{x} \mathbb{E} G_{N}^{\otimes 2}\left(R_{1,2} \leq-\varepsilon\right) \leq\left((n-2) \mathbb{E}_{x} \Delta\right)^{1 /(n-2)} .
$$
It remains to bound the maximum, $\Delta$, by the sum and apply Eq. (3.41) to each $\Delta_{k}$. Since Eq. (3.41) holds uniformly over all nonrandom Hamiltonians $H(\sigma)$ on $\Sigma_{N}$, this finishes the proof. \(\square\)

\subsection*{3.4 The Guerra RSB Interpolation}

In this section we will describe Guerra's replica symmetry breaking (RSB) interpolation method which shows that the Parisi formula (3.12) gives an upper bound on the free energy in the thermodynamic limit.

Theorem 3.5 (Guerra's RSB Bound). For any f.o.p. $\zeta$ in Eq. (3.8),
$$
\begin{equation*}
\limsup _{N \rightarrow \infty} \frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma) \leq \mathscr{P}(\zeta) . \tag{3.44}
\end{equation*}
$$
Therefore, we can minimize the right-hand side over $\zeta$. The representation (3.15) of the Parisi functional $\mathscr{P}(\zeta)$ in terms of the Ruelle probability cascades will play a key role in the proof. With the notation in Eq. (3.15), for $1 \leq i \leq N$, let $\left(g_{\xi^{\prime}, i}\left(h_{\alpha}\right)\right)$ and $\left(g_{\theta, i}\left(h_{\alpha}\right)\right)$ be independent copies of the Gaussian processes $\left(g_{\xi^{\prime}}\left(h_{\alpha}\right)\right)$ and $\left(g_{\theta}\left(h_{\alpha}\right)\right)$. For $0 \leq t \leq 1$, consider the Hamiltonian
$$
\begin{equation*}
H_{N, t}(\sigma, \alpha)=\sqrt{t} H_{N}(\sigma)+\sqrt{1-t} \sum_{i=1}^{N} g_{\xi^{\prime}, i}\left(h_{\alpha}\right) \sigma_{i}+\sqrt{t} \sum_{i=1}^{N} g_{\theta, i}\left(h_{\alpha}\right), \tag{3.45}
\end{equation*}
$$
indexed by $\Sigma_{N} \times \mathbb{N}^{r}$ or, more precisely, by vectors $\left(\sigma, h_{\alpha}\right)$ such that $\sigma$ belongs to the support of the Gibbs measure $G_{N}$ and $h_{\alpha}$ belongs to the support of the measure $G$ in Eq. (2.62). This Hamiltonian is the essence of the Guerra RSB interpolation method. To this Hamiltonian one can associate the free energy
$$
\begin{equation*}
\varphi(t)=\frac{1}{N} \mathbb{E} \log \sum_{\sigma, \alpha} v_{\alpha} \exp \left(H_{N, t}(\sigma, \alpha)+s_{N} g(\sigma)\right), \tag{3.46}
\end{equation*}
$$
where $(g(\sigma))$ is the $p$-spin perturbation Hamiltonian defined in Eq. (3.18) and, in this section, the expectation in Eq. (3.46) also includes the average $\mathbb{E}_{x}$ with respect to the sequence $\left(x_{p}\right)$ of i.i.d. uniform random variables on [1,2] that appear in the definition of $(g(\sigma))$ in Eq. (3.18). We choose any sequence $\left(s_{N}\right)$ such that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} N^{-1} s_{N}^{2}=0 \text { and } \lim _{N \rightarrow \infty} s_{N}=\infty . \tag{3.47}
\end{equation*}
$$
The first condition in Eq. (3.47) coincides with Eq. (3.22) and, by a computation similar to Eq. (3.21), ensures that the perturbation term $s_{N} g(\sigma)$ in Eq. (3.46) does not affect $\varphi(t)$ in the limit, uniformly over $t \in[0,1]$. The second condition in Eq. (3.47) will ensure the validity of Talagrand's positivity principle in Theorem 3.4, which is the only reason why the perturbation term was included in Eq. (3.46). We will show that the derivative $\varphi^{\prime}(t)$ is essentially non-positive and the inequality (3.44) will follow by comparing the values $\varphi(1)$ and $\varphi(0)$. Let us define the Gibbs measure on $\Sigma_{N} \times \mathbb{N}^{r}$,
$$
\begin{equation*}
\Gamma_{t}(\sigma, \alpha)=\frac{v_{\alpha} \exp \left(H_{N, t}(\sigma, \alpha)+s_{N} g(\sigma)\right)}{Z_{t}}, \tag{3.48}
\end{equation*}
$$
associated with the perturbed Hamiltonian Eq. (3.45), where $Z_{t}$ is the corresponding partition function, the sum in the logarithm in Eq. (3.46).

Proof (Theorem 3.5). Let us begin with the computation of the derivative $\varphi^{\prime}(t)$. If we denote by $\langle\cdot\rangle_{t}$ the average with respect to the Gibbs measure $\Gamma_{t}^{\otimes \infty}$ then
$$
\varphi^{\prime}(t)=\frac{1}{N} \mathbb{E}\left\langle\frac{\partial H_{N, t}(\sigma, \alpha)}{\partial t}\right\rangle_{t},
$$
for $t \in(0,1)$. Let us recall the definition of $\theta$ in Eq. (3.5) and for $a, b \in \mathbb{R}$, let us denote
$$
C(a, b)=\xi(a)-a \xi^{\prime}(b)+\theta(b)=\xi(a)-\xi(b)-\xi^{\prime}(a)(a-b) .
$$
Given two configurations $\left(\sigma^{1}, \alpha^{1}\right),\left(\sigma^{2}, \alpha^{2}\right) \in \Sigma_{N} \times \mathbb{N}^{r}$ and using the covariance formulae in Eqs. (3.3) and (3.14) for $\psi=\xi^{\prime}$ and $\psi=\theta$, it is easy to check that
$$
\frac{1}{N} \mathbb{E} \frac{\partial H_{N, t}\left(\sigma^{1}, \alpha^{1}\right)}{\partial t} H_{N, t}\left(\sigma^{2}, \alpha^{2}\right)=C\left(R_{1,2}, h_{\alpha^{1}} \cdot h_{\alpha^{2}}\right) .
$$
Since $R_{1,1}=1, h_{\alpha^{1}} \cdot h_{\alpha^{1}}=q_{r}=1$ by Eq. (3.7) and $C(1,1)=0$, the Gaussian integration by parts formula in Lemma 1.1 (see also Lemma 1.2) implies that
$$
\begin{equation*}
\varphi^{\prime}(t)=-\mathbb{E}\left\langle C\left(R_{1,2}, h_{\alpha^{1}} \cdot h_{\alpha^{2}}\right)\right\rangle_{t} . \tag{3.49}
\end{equation*}
$$

If the $p$-spin Hamiltonian Eq. (3.1) does not include the terms for odd $p \geq 3$ then the function $\xi$ is convex on the entire real line, which implies that $C(a, b) \geq 0$ for all $a, b \in \mathbb{R}$. Therefore, $\varphi^{\prime}(t) \leq 0$ and, in this case, we do not need the perturbation term $s_{N} g(\sigma)$. However, if some terms for odd $p \geq 3$ are present then we can only claim that the function $\xi$ is convex on $[0, \infty)$ and $C(a, b) \geq 0$ for $a, b \geq 0$. The scalar product $h_{\alpha^{1}} \cdot h_{\alpha^{2}} \geq 0$ by the definition of the Ruelle probability cascades. However, a priori, the overlap $R_{1,2}$ can take values in [-1, 1] and Eq. (3.49) only implies
$$
\begin{equation*}
\varphi^{\prime}(t) \leq\|C\|_{\infty} \mathbb{E}\left\langle I\left(R_{1,2} \leq-\varepsilon\right)\right\rangle_{t}+\delta(\varepsilon), \tag{3.50}
\end{equation*}
$$
where $\delta(\varepsilon)=\max \{-C(a, b): a \geq-\varepsilon, b \geq 0\} \leq L \varepsilon$, for some constant $L>0$ that depends on $\xi$ only. To control the first term in Eq. (3.50), we will apply Talagrand's positivity principle in Theorem 3.4. Since the event $\left\{R_{1,2} \leq-\varepsilon\right\}$ does not depend on the indices ( $\alpha^{l}$ ), we can replace the Gibbs average $\langle\cdot\rangle_{t}$ in Eq. (3.50) with respect to the Gibbs measure $\Gamma_{t}$ by the average with respect to its marginal $G_{N}$ on $\Sigma_{N}$. By the definition (3.48), it is clear that if we define a new Hamiltonian $H(\sigma)$ by
$$
\begin{equation*}
\exp H(\sigma)=\sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp H_{N, t}(\sigma, \alpha) \tag{3.51}
\end{equation*}
$$
then the marginal $G_{N}$ on $\Sigma_{N}$ is equal to
$$
G_{N}(\sigma)=\frac{\exp \left(H(\sigma)+s_{N} g(\sigma)\right)}{Z_{N}} \text { where } Z_{N}=\sum_{\sigma \in \Sigma_{N}} \exp \left(H(\sigma)+s_{N} g(\sigma)\right) .
$$
Therefore, we can bound the first term in Eq. (3.50) using that
$$
\mathbb{E}\left\langle I\left(R_{1,2} \leq-\varepsilon\right)\right\rangle_{t}=\mathbb{E} G_{N}^{\otimes 2}\left(R_{1,2} \leq-\varepsilon\right) \leq \sup _{H(\sigma)} \mathbb{E}_{x} \mathbb{E}_{g} G_{N}^{\otimes 2}\left(R_{1,2} \leq-\varepsilon\right),
$$
where $\mathbb{E}_{g}$ and $\mathbb{E}_{x}$ denote the expectations with respect to the Gaussian processes $\left(g_{p}(\sigma)\right)$ and uniform random variables $\left(x_{p}\right)$ on [1,2] that appear in the definition of the perturbation Hamiltonian $(g(\sigma))$ in Eq. (3.18), and where we replaced the average with respect to the random Hamiltonian $H(\sigma)$ in Eq. (3.51) by the supremum over all nonrandom Hamiltonians on $\Sigma_{N}$. Notice that this bound is uniform over $t$ and, therefore, Talagrand's positivity principle in Theorem 3.4 and Eq. (3.50) implies that
$$
\limsup _{N \rightarrow \infty} \sup _{0<t<1} \varphi^{\prime}(t) \leq L \varepsilon .
$$
Since $\varphi(t)$ is continuous on [0, 1], integrating the derivative and letting $\varepsilon \downarrow 0$,
$$
\begin{equation*}
\limsup _{N \rightarrow \infty} \varphi(1) \leq \limsup _{N \rightarrow \infty} \varphi(0) . \tag{3.52}
\end{equation*}
$$
Let us observe that the perturbation term $s_{N} g(\sigma)$ had played its role and, since, by the first condition in Eq. (3.47), asymptotically it does not affect $\varphi(0)$ and $\varphi(1)$, without loss of generality, we can now omit it in the definition of $\varphi(0)$ and $\varphi(1)$. Then, it is easy to see that
$$
\begin{aligned}
\varphi(0) & =\frac{1}{N} \mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \sum_{\sigma \in \Sigma_{N}} \exp \sum_{i=1}^{N} g_{\xi^{\prime}, i}\left(h_{\alpha}\right) \sigma_{i} \\
& =\frac{1}{N} \mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp \sum_{i=1}^{N} \log 2 \operatorname{ch} g_{\xi^{\prime}, i}\left(h_{\alpha}\right)
\end{aligned}
$$
and
$$
\varphi(1)=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma)+\frac{1}{N} \mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp \sum_{i=1}^{N} g_{\theta, i}\left(h_{\alpha}\right) .
$$
To finish the proof, it remains to appeal to Theorem 2.9 and the corollary of Theorem 2.9 in Eq. (2.60), which imply that
$$
\varphi(0)=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} 2 \operatorname{ch} g_{\xi^{\prime}}\left(h_{\alpha}\right)
$$
and
$$
\varphi(1)=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma)+\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} v_{\alpha} \exp g_{\theta}\left(h_{\alpha}\right) .
$$
To finish the proof, it remains to compare this to the representation of the Parisi functional $\mathscr{P}(\zeta)$ in Lemma 3.1 and use the inequality (3.52). \(\square\)

\subsection*{3.5 The Aizenman-Sims-Starr Scheme}

In the last section we proved an upper bound in the Parisi formula and in the next section we will prove the matching lower bound based on the Aizenman-Sims-Starr scheme. We already described the Aizenman-Sims-Starr scheme in the Sherrington-Kirkpatrick model in Sect. 1.3, which began with the telescopic sum (1.49) and ended with the representation (1.58). An analogous computation can be carried out in the setting of the mixed $p$-spin models, but this time we will consider the free energy
$$
\begin{equation*}
F_{N}=\frac{1}{N} \mathbb{E} \log Z_{N} \tag{3.53}
\end{equation*}
$$
where
$$
\begin{equation*}
Z_{N}=\sum_{\sigma \in \Sigma_{N}} \exp \left(H_{N}(\sigma)+s_{N} g_{N}(\sigma)\right), \tag{3.54}
\end{equation*}
$$
corresponding to the Hamiltonian which includes the perturbation term $\left(g_{N}(\sigma)\right)$ defined in Eq. (3.18), whose dependence on $N$ is now made explicit. In this section, we are not averaging with respect to the sequence $\left(x_{p}\right)$ of parameters that appear in the definition of $\left(g_{N}(\sigma)\right)$, so we assume that this sequence is fixed. Of course,
one can write the Aizenman-Sims-Starr scheme without the perturbation term, but it will be needed in the next section to ensure the validity of the Ghirlanda-Guerra identities. From now on, we will take
$$
\begin{equation*}
s_{N}=N^{\gamma}, \tag{3.55}
\end{equation*}
$$
for any $1 / 4<\gamma<1 / 2$, as in the Example 3.2 below Theorem 3.2. With this choice, the perturbation term does not affect the free energy $F_{N}$ in the limit by Eq. (3.21) but will ensure that the asymptotic Gibbs measures satisfy the Ghirlanda-Guerra identities. Using Eq. (1.49), we begin with the relation
$$
\begin{equation*}
\liminf _{N \rightarrow \infty} F_{N} \geq \liminf _{N \rightarrow \infty} A_{N}, \tag{3.56}
\end{equation*}
$$
where
$$
\begin{equation*}
A_{N}=\mathbb{E} \log Z_{N+1}-\mathbb{E} \log Z_{N} . \tag{3.57}
\end{equation*}
$$
As in Sect.1.3, we can compare the Hamiltonians in the partition functions $Z_{N}$ and $Z_{N+1}$ and separate them into their "common part" and the remaining "individual parts." Let us denote $\rho=(\sigma, \varepsilon) \in \Sigma_{N+1}$ for $\sigma \in \Sigma_{N}$ and $\varepsilon \in\{-1,+1\}$. If we compare
$$
\begin{aligned}
H_{N, p}(\sigma) & =\frac{1}{N^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1} \ldots i_{p}} \sigma_{i_{1}} \cdots \sigma_{i_{p}}, \\
H_{N+1, p}(\rho) & =\frac{1}{(N+1)^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N+1} g_{i_{1} \ldots i_{p}} \rho_{i_{1}} \cdots \rho_{i_{p}},
\end{aligned}
$$
then the common part of $H_{N}(\sigma)$ and $H_{N+1}(\rho)$ will be given by the Hamiltonian
$$
\begin{equation*}
H_{N}^{\prime}(\sigma)=\sum_{p \geq 1} \beta_{p} H_{N, p}^{\prime}(\sigma), \tag{3.58}
\end{equation*}
$$
where $H_{N, p}^{\prime}(\sigma)$ are differently scaled pure $p$-spin Hamiltonians,
$$
\begin{equation*}
H_{N, p}^{\prime}(\sigma)=\frac{1}{(N+1)^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1}, \ldots, i_{p}} \sigma_{i_{1}} \cdots \sigma_{i_{p}} . \tag{3.59}
\end{equation*}
$$
One can now carefully write down the remaining parts of the Hamiltonians $H_{N+1}(\rho)$ and $H_{N}(\sigma)$ and study their covariance structure, as we did in Chap. 1 for the Sherrington-Kirkpatrick model. This explicit calculation is not very difficult and is a good exercise to understand how one would initially extend the Aizenman-Sims-Starr scheme for the Sherrington-Kirkpatrick model to the case of the mixed $p$-spin models. However, from the point of view of notation, this approach is a bit messy, especially, because we also have to consider the perturbation Hamiltonian in Eq. (3.53). We will use the interpolation method instead. Let $\left(z_{N}(\sigma)\right)$ and $\left(y_{N}(\sigma)\right)$ be two Gaussian processes indexed by $\Sigma_{N}=\{-1,1\}^{N}$ with the covariance
$$
\begin{equation*}
\mathbb{E} z_{N}\left(\sigma^{1}\right) z_{N}\left(\sigma^{2}\right)=\xi^{\prime}\left(R_{1,2}\right), \mathbb{E} y_{N}\left(\sigma^{1}\right) y_{N}\left(\sigma^{2}\right)=\theta\left(R_{1,2}\right), \tag{3.60}
\end{equation*}
$$
independent of each other and all other random variables. Such processes exist and can be constructed explicitly, similarly to the perturbation Hamiltonian Eq. (3.18) with the covariance (3.19), since, by Eqs. (3.4) and (3.5), the Taylor series of the functions $\xi^{\prime}(x)$ and $\theta(x)$ have positive coefficients. Let us denote by
$$
\begin{equation*}
G_{N}^{\prime}(\sigma)=\frac{\exp \left(H_{N}^{\prime}(\sigma)+s_{N} g_{N}(\sigma)\right)}{Z_{N}^{\prime}}, \tag{3.61}
\end{equation*}
$$
where
$$
\begin{equation*}
Z_{N}^{\prime}=\sum_{\sigma \in \Sigma_{N}} \exp \left(H_{N}^{\prime}(\sigma)+s_{N} g_{N}(\sigma)\right), \tag{3.62}
\end{equation*}
$$
the Gibbs measure corresponding to the perturbed Hamiltonian Eq. (3.58), and let $\langle\cdot\rangle^{\prime}$ be the average with respect to $G_{N}^{\prime \otimes \infty}$. Then the following analogue of the Aizenman-Sims-Starr representation (1.58) holds in the setting of the mixed $p$-spin models.

Theorem 3.6 (Aizenman-Sims-Starr Representation). The quantity $A_{N}$ in Eq. (3.57) satisfies
$$
\begin{equation*}
A_{N}=\mathbb{E} \log \left\langle 2 \operatorname{ch} z_{N}(\boldsymbol{\sigma})\right\rangle^{\prime}-\mathbb{E} \log \left\langle\exp y_{N}(\boldsymbol{\sigma})\right\rangle^{\prime}+o(1) \tag{3.63}
\end{equation*}
$$
uniformly over all $x_{p} \in[1,2]$ for all $p \geq 1$ in the perturbation term (3.18).
Proof. In each term of $A_{N}$ in Eq. (3.57) we would like to replace the original Hamiltonian by a very close one, and we will achieve this using the Gaussian interpolation between the two. For the second term, we will use the interpolating Hamiltonian on $\Sigma_{N}$, for $0 \leq t \leq 1$,
$$
\begin{equation*}
H_{t}(\sigma)=\sqrt{t} H_{N}(\sigma)+\sqrt{1-t}\left(H_{N}^{\prime}(\sigma)+y_{N}(\sigma)\right)+s_{N} g_{N}(\sigma) . \tag{3.64}
\end{equation*}
$$
The perturbation term will be left untouched by this interpolation. For the first term, recalling the notation $\rho=(\sigma, \varepsilon) \in \Sigma_{N+1}$ for $\sigma \in \Sigma_{N}$ and $\varepsilon \in\{-1,+1\}$, we will use the Hamiltonian on $\Sigma_{N+1}$, for $0 \leq t \leq 1$,
$$
\begin{align*}
H_{t}(\rho)= & \sqrt{t} H_{N+1}(\rho)+\sqrt{1-t}\left(H_{N}^{\prime}(\sigma)+\varepsilon z_{N}(\sigma)\right) \\
& +\sqrt{t} s_{N+1} g_{N+1}(\rho)+\sqrt{1-t} s_{N} g_{N}(\sigma) . \tag{3.65}
\end{align*}
$$
We assume that the perturbation Hamiltonians $g_{N}(\sigma)$ and $g_{N+1}(\rho)$ are defined in terms of independent Gaussian sequences and in this interpolation we also replace the perturbation term in the partition function $Z_{N+1}$ by the one in $Z_{N}$. Let us consider the functions
$$
\varphi_{1}(t)=\mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{t}(\sigma), \varphi_{2}(t)=\mathbb{E} \log \sum_{\rho \in \Sigma_{N+1}} \exp H_{t}(\rho) .
$$

By estimating the derivatives of these functions, we will show that
$$
\begin{equation*}
\varphi_{1}(1)+\varphi_{2}(1)=\varphi_{1}(0)+\varphi_{2}(0)+o(1), \tag{3.66}
\end{equation*}
$$
and one can easily check that this coincides with Eq. (3.63). First, if we denote by $\langle\cdot\rangle_{t}$ the average with respect to the Gibbs measure on $\Sigma_{N}$ corresponding to the Hamiltonian $H_{t}(\sigma)$ and, for $0<t<1$, denote
$$
C_{1}\left(\sigma^{1}, \sigma^{2}\right)=\mathbb{E} \frac{\partial H_{t}\left(\sigma^{1}\right)}{\partial t} H_{t}\left(\sigma^{2}\right),
$$
then, by the Gaussian integration by parts formula in Lemma 1.1,
$$
\begin{equation*}
\varphi_{1}^{\prime}(t)=\mathbb{E}\left\langle\frac{\partial H_{t}(\sigma)}{\partial t}\right\rangle_{t}=\mathbb{E}\left\langle C_{1}\left(\sigma^{1}, \sigma^{1}\right)-C_{1}\left(\sigma^{1}, \sigma^{2}\right)\right\rangle_{t} . \tag{3.67}
\end{equation*}
$$
First of all, using Eqs. (3.3) and (3.60), it is easy to see that
$$
\begin{equation*}
C_{1}\left(\sigma^{1}, \sigma^{2}\right)=\frac{1}{2}\left(N \xi\left(R_{1,2}\right)-\theta\left(R_{1,2}\right)-\mathbb{E} H_{N}^{\prime}\left(\sigma^{1}\right) H_{N}^{\prime}\left(\sigma^{2}\right)\right) . \tag{3.68}
\end{equation*}
$$
It is also easy to see that the covariance of the Hamiltonian $H_{N}^{\prime}(\sigma)$ in Eq. (3.58) satisfies
$$
\begin{align*}
\mathbb{E} H_{N}^{\prime}\left(\sigma^{1}\right) H_{N}^{\prime}\left(\sigma^{2}\right) & =N \sum_{p \geq 1}\left(\frac{N}{N+1}\right)^{p-1} \beta_{p}^{2} R_{1,2}^{p} \\
& =N \xi\left(R_{1,2}\right)-\theta\left(R_{1,2}\right)+O\left(N^{-1}\right), \tag{3.69}
\end{align*}
$$
if we recall the definition of $\theta$ in Eq. (3.5) and use that
$$
\left(\frac{N}{N+1}\right)^{p-1}=1-\frac{p-1}{N}+O\left(N^{-1}\right) .
$$
Combining Eqs. (3.68) and (3.69) implies that $C_{1}\left(\sigma^{1}, \sigma^{2}\right)=O\left(N^{-1}\right)$ and integrating the derivative $\varphi_{1}^{\prime}(t)$ in Eq. (3.67) implies that $\varphi_{1}(1)=\varphi_{1}(0)+o(1)$. The argument in the case of the function $\varphi_{2}(t)$ is identical and we only need to show how one can control
$$
\begin{equation*}
C_{2}\left(\rho^{1}, \rho^{2}\right)=\mathbb{E} \frac{\partial H_{t}\left(\rho^{1}\right)}{\partial t} H_{t}\left(\rho^{2}\right) \tag{3.70}
\end{equation*}
$$
for $\rho^{1}=\left(\sigma^{1}, \varepsilon^{1}\right), \rho^{2}=\left(\sigma^{2}, \varepsilon^{2}\right) \in \Sigma_{N+1}$. The computation is more involved in this case but still very straightforward and, similarly to Eq. (3.69), we will need to rewrite the covariance of each term in Eq. (3.65). Let us begin with the non-perturbation terms in the first line in Eq. (3.65). We have already computed the covariance of the Hamiltonian $H_{N}^{\prime}(\sigma)$ in Eq. (3.69). By Eq. (3.60),
$$
\mathbb{E} \varepsilon^{1} z_{N}\left(\sigma^{1}\right) \varepsilon^{2} z_{N}\left(\sigma^{2}\right)=\varepsilon^{1} \varepsilon^{2} \xi^{\prime}\left(R_{1,2}\right) .
$$

Finally, if we write the overlap of $\rho^{1}$ and $\rho^{2}$ as
$$
\begin{align*}
R_{1,2}^{+}=\frac{1}{N+1} \sum_{i=1}^{N+1} \rho_{i}^{1} \rho_{i}^{2} & =\frac{1}{N+1} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{2}+\frac{1}{N+1} \varepsilon^{1} \varepsilon^{2} \\
& =R_{1,2}-\frac{1}{N+1} R_{1,2}+\frac{1}{N+1} \varepsilon^{1} \varepsilon^{2}, \tag{3.71}
\end{align*}
$$
then, by Eq. (3.3) and Taylor's expansion, the covariance of the $H_{N+1}(\rho)$ satisfies
$$
\begin{aligned}
& \mathbb{E} H_{N+1}\left(\rho^{1}\right) H_{N+1}\left(\rho^{2}\right)=(N+1) \xi\left(R_{1,2}^{+}\right) \\
& \quad=(N+1) \xi\left(R_{1,2}\right)-R_{1,2} \xi^{\prime}\left(R_{1,2}\right)+\varepsilon^{1} \varepsilon^{2} \xi^{\prime}\left(R_{1,2}\right)+O\left(N^{-1}\right) .
\end{aligned}
$$
Using all these covariance formulae, it is now easy to see that the contribution on the right-hand side of Eq. (3.70) of all non-perturbation terms from the first line in Eq. (3.65) will be (up to a factor 1/2)
$$
\begin{aligned}
& (N+1) \xi\left(R_{1,2}\right)-R_{1,2} \xi^{\prime}\left(R_{1,2}\right)+\varepsilon^{1} \varepsilon^{2} \xi^{\prime}\left(R_{1,2}\right) \\
& \quad-N \xi\left(R_{1,2}\right)+\theta\left(R_{1,2}\right)-\varepsilon^{1} \varepsilon^{2} \xi^{\prime}\left(R_{1,2}\right)+O\left(N^{-1}\right)=O\left(N^{-1}\right) .
\end{aligned}
$$
To compute the contribution of all the perturbation terms from the second line in Eq. (3.65), let us denote by $f\left(R_{1,2}\right)$ the covariance function of the process $\left(g_{N}(\sigma)\right)$ in Eq. (3.19). Then, the perturbation terms will contribute (again, up to a factor $1 / 2$ )
$$
s_{N+1}^{2} f\left(R_{1,2}^{+}\right)-s_{N}^{2} f\left(R_{1,2}\right)=(N+1)^{2 \gamma} f\left(R_{1,2}^{+}\right)-N^{2 \gamma} f\left(R_{1,2}\right),
$$
by Eq. (3.55). Again, using Eq. (3.71) and the fact that $2 \gamma<1$, it is easy to see that this quantity is of order $O\left(N^{-(1-2 \gamma)}\right)=o(1)$ and $C_{2}\left(\rho^{1}, \rho^{2}\right)=o(1)$. By the definition of the covariance function $f\left(R_{1,2}\right)$ in Eq. (3.19), we can control $f$ and its derivative uniformly over all choices of the parameters $x_{p} \in[1,2]$, so $o(1)$ is uniform in $\left(x_{p}\right)$. Integrating the derivative $\varphi_{2}^{\prime}(t)$ implies that $\varphi_{2}(1)=\varphi_{2}(0)+o(1)$ and Eq. (3.66) holds. This finishes the proof. \(\square\)

\subsection*{3.6 Proof of the Parisi Formula}

In this section we will finish the proof of the Parisi formula in Theorem 3.1. The upper bound was proved in Theorem 3.5 using Guerra's RSB interpolation and in this section we will prove the corresponding lower bound using the Aizenman-Sims-Starr scheme and the characterization of the distributions of the overlap arrays that satisfy the Ghirlanda-Guerra identities proved in Sect. 2.4. We will begin with the following variation of Eqs. (3.56) and (3.63). Let
$$
F_{N}=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp H_{N}(\sigma)
$$
denote the free energy corresponding to the original mixed $p$-spin Hamiltonian Eq. (3.1) without the perturbation term. Let $x=\left(x_{p}\right)$ be the sequence of the parameters in the definition (3.18) of the perturbation Hamiltonian and (slightly abusing notation) let
$$
\begin{equation*}
A_{N}=A_{N}(x)=\mathbb{E} \log \left\langle 2 \operatorname{ch} z_{N}(\sigma)\right\rangle^{\prime}-\mathbb{E} \log \left\langle\exp y_{N}(\sigma)\right\rangle^{\prime} \tag{3.72}
\end{equation*}
$$
denote the representation on the right-hand side of Eq. (3.63), which depends on the sequence $x=\left(x_{p}\right)$. Then, Eqs. (3.56) and (3.63) imply that
$$
\begin{equation*}
\liminf _{N \rightarrow \infty} F_{N} \geq \liminf _{N \rightarrow \infty} \mathbb{E}_{x} A_{N}, \tag{3.73}
\end{equation*}
$$
where $\mathbb{E}_{x}$ is the average with respect to $x=\left(x_{p}\right)$ viewed as a sequence of i.i.d. random variables that have the uniform distribution on $[1,2]$. Indeed, this inequality holds because, by Eq. (3.21), the difference between the free energy with and without the perturbation term can be controlled uniformly over $\left(x_{p}\right)$ and the error in Eq. (3.63) is also uniform in $\left(x_{p}\right)$. Recall that the average $\langle\cdot\rangle^{\prime}$ in Eq. (3.72) is with respect to the Gibbs measure $G_{N}^{\prime}$ in Eq. (3.61), and also recall the choice of $s_{N}$ made in Eq. (3.55). The Example 3.2 below Theorem 3.2 applies almost verbatim to the Hamiltonian $H_{N}^{\prime}$ in Eq. (3.58) and, therefore, the measure $G_{N}^{\prime}$ satisfies the Ghirlanda-Guerra identities in Theorem 3.2. This means that if, for any $n \geq 2, p \geq 1$ and any function $f$ of the overlaps $R^{n}=\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$ of $n$ replicas, we now define
$$
\Delta(f, n, p)=\left|\mathbb{E}\left\langle f R_{1, n+1}^{p}\right\rangle^{\prime}-\frac{1}{n} \mathbb{E}\langle f\rangle^{\prime} \mathbb{E}\left\langle R_{1,2}^{p}\right\rangle^{\prime}-\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{p}\right\rangle^{\prime}\right|
$$
then
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \mathbb{E}_{x} \Delta(f, n, p)=0 . \tag{3.74}
\end{equation*}
$$
At this moment, the Aizenman-Sims-Starr representation (3.73) and the Ghirlanda-Guerra identities (3.74) are written on average over $\left(x_{p}\right)$. However, to make sense of these properties in the limit, we will need to replace the average by a specific nonrandom choice of the parameters $x^{N}=\left(x_{p}^{N}\right)$ that may vary with $N$. This can be done as follows. First of all, to pass to the limit, we will temporarily encode the Ghirlanda-Guerra identities for arbitrary functions of the overlaps in terms of some countable family of functions. Let us consider a collection
$$
\mathscr{F}=\left\{(f, n, p): p \geq 1, n \geq 2, f \text { is a monomial of }\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}\right\} .
$$
Since $\mathscr{F}$ is countable, we can enumerate it, $\left(\left(f_{j}, n_{j}, p_{j}\right)\right)_{j \geq 1}$, and define a function
$$
\begin{equation*}
\Delta_{N}=\Delta_{N}(x)=\sum_{j \geq 1} 2^{-j} \Delta\left(f_{j}, n_{j}, p_{j}\right), \tag{3.75}
\end{equation*}
$$
which depends on the sequence $x=\left(x_{p}\right)_{p \geq 1}$. Since $|f| \leq 1$ for each monomial $f$, it is easy to see that $|\Delta(f, n, p)| \leq 2$ and, therefore, Eq. (3.74) implies that $\lim _{N \rightarrow \infty} \mathbb{E}_{x} \Delta_{N}=$ 0 . We will need the following simple lemma.

Lemma 3.3. We can find $x=\left(x_{p}\right)_{p \geq 1}$ such that
$$
\begin{equation*}
\Delta_{N}(x) \leq 2\left(c \mathbb{E}_{x} \Delta_{N}\right)^{1 / 2} \text { and } A_{N}(x) \leq \mathbb{E}_{x} A_{N}+2\left(c \mathbb{E}_{x} \Delta_{N}\right)^{1 / 2}, \tag{3.76}
\end{equation*}
$$
where $c$ is a constant that depends only on the function $\xi$.
Proof. If we denote by $\mathbb{E}_{z}$ and $\mathbb{E}_{y}$ the expectations with respect to $\left(z_{N}(\sigma)\right)$ and $\left(y_{N}(\sigma)\right)$ then Eq. (3.60) and Jensen's inequality imply
$$
\begin{gathered}
0 \leq \mathbb{E} \log \left\langle\operatorname{ch} z_{N}(\sigma)\right\rangle^{\prime} \leq \mathbb{E} \log \left\langle\mathbb{E}_{z} \operatorname{ch} z_{N}(\sigma)\right\rangle^{\prime}=\frac{\xi^{\prime}(1)}{2}, \\
0 \leq \mathbb{E} \log \left\langle\exp y_{N}(\sigma)\right\rangle^{\prime} \leq \mathbb{E} \log \left\langle\mathbb{E}_{y} \exp y_{N}(\sigma)\right\rangle^{\prime}=\frac{\theta(1)}{2} .
\end{gathered}
$$
Therefore, $-c \leq A_{N}(x) \leq c$ for $c=\xi^{\prime}(1)+\theta(1)$. Given $\varepsilon>0$, consider the event
$$
\Omega=\left\{x=\left(x_{p}\right)_{p \geq 1}: A_{N}(x) \leq \mathbb{E}_{x} A_{N}+\varepsilon\right\} .
$$
Then, if $\mathbb{P}_{x}$ denotes the probability with respect to the i.i.d. sequence $\left(x_{p}\right)_{p \geq 1}$ with the uniform distribution on [1,2],
$$
\mathbb{E}_{x} A_{N} \geq\left(\mathbb{E}_{x} A_{N}+\varepsilon\right) \mathbb{P}_{x}\left(\Omega^{c}\right)-c \mathbb{P}_{x}(\Omega)
$$
and, therefore,
$$
\mathbb{P}_{x}(\Omega) \geq \frac{\varepsilon}{\mathbb{E}_{x} A_{N}+\varepsilon+c}>\frac{\varepsilon}{3 c}
$$
for $\varepsilon<c$. On the other hand, Chebyshev's inequality implies
$$
\mathbb{P}_{x}\left(\Delta_{N} \leq \varepsilon\right) \geq 1-\frac{\mathbb{E}_{x} \Delta_{N}}{\varepsilon},
$$
and $\Omega \cap\left\{\Delta_{N} \leq \varepsilon\right\} \neq \emptyset$ if $\varepsilon / 3 c>\mathbb{E}_{x} \Delta_{N} / \varepsilon$. Taking $\varepsilon=2\left(c \mathbb{E}_{x} \Delta_{N}\right)^{1 / 2}$ implies that we can find a point $x$ that satisfies both inequalities in Eq. (3.76). \(\square\)

For each $N$, let us choose a sequence $x^{N}=\left(x_{p}^{N}\right)_{p \geq 1}$ that satisfies Eq. (3.76). Since $\mathbb{E}_{x} \Delta_{N} \rightarrow 0$, we get
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \Delta_{N}\left(x^{N}\right)=0, \tag{3.77}
\end{equation*}
$$
and Eq. (3.73) can be replaced by
$$
\begin{equation*}
\liminf _{N \rightarrow \infty} F_{N} \geq \liminf _{N \rightarrow \infty} A_{N}\left(x^{N}\right) . \tag{3.78}
\end{equation*}
$$

This shows that the Ghirlanda-Guerra identities and the Aizenman-Sims-Starr representation hold simultaneously for the Gibbs measure $G_{N}^{\prime}$ defined with the choice of the parameters $x^{N}$ in the perturbation term $s_{N} g_{N}(\sigma)$. Of course, our main concern now is to understand what happens to the Aizenman-Sims-Starr representation
$$
\begin{equation*}
A_{N}\left(x^{N}\right)=\mathbb{E} \log \left\langle 2 \operatorname{ch} z_{N}(\boldsymbol{\sigma})\right\rangle^{\prime}-\mathbb{E} \log \left\langle\exp y_{N}(\boldsymbol{\sigma})\right\rangle^{\prime} \tag{3.79}
\end{equation*}
$$
in the limit and to explain how it is related to the Parisi functional in Eq. (3.16),
$$
\begin{equation*}
\mathscr{P}(\boldsymbol{\zeta})=\mathbb{E} \log \left\langle 2 \operatorname{ch} g_{\xi^{\prime}}(\boldsymbol{\sigma})\right\rangle-\mathbb{E} \log \left\langle\exp g_{\theta}(\boldsymbol{\sigma})\right\rangle, \tag{3.80}
\end{equation*}
$$
expressed in terms of the Ruelle probability cascades. This is where the Ghirlanda-Guerra identities will play their most important role, since they will allow us to appeal to Theorem 2.13 in Chap. 2 to characterize the asymptotic distribution of the overlaps and the asymptotic Gibbs measures. Let $\left(\sigma^{l}\right)_{l \geq 1}$ be an i.i.d. sequence of replicas from the Gibbs measure $G_{N}^{\prime}$ and let
$$
R^{N}=\left(R_{l, l^{\prime}}^{N}\right)_{l, l^{\prime} \geq 1}=N^{-1}\left(\sigma^{l} \cdot \sigma^{l^{\prime}}\right)_{l, l^{\prime} \geq 1}
$$
be the array of overlaps of this sample. Consider a subsequence $\left(N_{k}\right)$ along which the lower limit on the right-hand side of Eq. (3.78) is achieved and, at the same time, the distribution of $R^{N}$ under $\mathbb{E} G_{N}^{\prime \otimes \infty}$ converges weakly to the distribution of some infinite array $R=\left(R_{l, l^{\prime}}\right)$ in the sense of convergence of all their finite dimensional distributions. The array $R$ is a Gram-de Finetti array, namely, positive definite and weakly exchangeable, as in Eq. (1.74), since it obviously inherits these properties from $R^{N}$. Therefore, by the Dovbysh-Sudakov representation in Theorem 1.7, we can assume that this limiting array is generated by
$$
\begin{equation*}
\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}=\left(\rho^{l} \cdot \rho^{l^{\prime}}+\delta_{l, l^{\prime}}\left(1-\left\|\rho^{l}\right\|^{2}\right)\right)_{l, l^{\prime} \geq 1}, \tag{3.81}
\end{equation*}
$$
where $\left(\rho^{l}\right)$ is an i.i.d. sample from some random measure $G$ on the unit ball of a separable Hilbert space. The diagonal elements are equal to one, since $R_{l, l}^{N}=1$ for all $N$. If we denote by $\langle\cdot\rangle$ the average with respect to $G$ then, by Eqs. (3.77) and (3.75), the measure $G$ satisfies the Ghirlanda-Guerra identities:
$$
\begin{equation*}
\mathbb{E}\left\langle f R_{1, n+1}^{p}\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}^{p}\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{p}\right\rangle, \tag{3.82}
\end{equation*}
$$
for all $p \geq 1, n \geq 2$ and all monomials $f$ of $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}$. Approximating bounded functions of the overlaps by polynomials (in the $L^{1}$ sense) implies that
$$
\begin{equation*}
\mathbb{E}\left\langle f \psi\left(R_{1, n+1}\right)\right\rangle=\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle\psi\left(R_{1,2}\right)\right\rangle+\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f \psi\left(R_{1, l}\right)\right\rangle \tag{3.83}
\end{equation*}
$$
for all bounded measurable functions $f$ and $\psi$. This means that we can apply the results of Sect. 2.4. Let us clarify a minor point first. Since the diagonal elements $R_{l, l}$ are equal to one, they play no role in Eq. (3.83) and the identities really express a property of the off-diagonal elements, just like in Eq. (2.106) in Sect. 2.4. This also means that the results in Sect. 2.4 apply to the Gram matrix $\left(\rho^{l} \cdot \rho^{l^{\prime}}\right)_{l, l^{\prime} \geq 1}$, as in Eq. (2.105), which coincides with the right-hand side of Eq. (3.81) on the off-diagonal elements. If $q^{*}$ is the largest point in the support of the distribution $\zeta$ of one overlap $R_{1,2}$ under $\mathbb{E} G^{\otimes 2}$ then, by Theorem 2.15, the measure $G$ is concentrated on the sphere of radius $\sqrt{q^{*}}$ and all $\left\|\rho^{l}\right\|^{2}=q^{*}$ in Eq. (3.81). Therefore, the main difference with Sect. 2.4 is that now, by construction, the diagonal elements are equal to 1 instead of $q^{*}$. This is a minor point and we only raise it to clarify the difference between the overlap matrix (3.81) and the overlap matrix in Sect. 2.4.

The most important consequence of the Ghirlanda-Guerra identities (3.83) is due to Theorem 2.13 and the discussion in the Remark 2.1 at the end of Sect. 2.4. Namely, we can approximate the asymptotic overlap matrix (3.81) in distribution by the Gram matrices of i.i.d. samples from the Ruelle probability cascades, as follows. Given the distribution $\zeta$ of $R_{1,2}$ under $\mathbb{E} G^{\otimes 2}$, choose any sequence of distributions $\zeta^{n}$ such that $\zeta^{n} \rightarrow \zeta$ weakly and each $\zeta^{n}$ is concentrated on finitely many points in [0, 1]. Let us make sure that $\zeta^{n}(\{0\})>0$ and $\zeta^{n}(\{1\})>0$ for all $n$, by assigning some small weights to the points 0 and 1, if necessary. Let $G^{n}$ be the Ruelle probability cascade, the random measure in Eq. (2.62), corresponding to the f.o.p. $\zeta^{n}$, which means that the overlap distribution under $\mathbb{E} G^{n \otimes 2}$ in Eq. (2.82) is equal to $\zeta^{n}$. Then, Theorem 2.17 implies that the Gram matrices $Q^{n}$ of i.i.d. samples from $G^{n}$ converge in distribution to the overlap matrix $R$ in Eq. (3.81). Since we made sure that $\zeta^{n}(\{1\})>0$, the measure $G^{n}$ concentrates on the sphere of radius one and the diagonal elements are also equal to one, $Q_{l, l}^{n}=1$, so the convergence applies to the entire array and not only the off-diagonal elements. Let us denote by $\mathscr{P}\left(\zeta^{n}\right)$ the Parisi functional corresponding to $\zeta^{n}$, which can be expressed in terms of the Ruelle probability cascade $G^{n}$ as in Eq. (3.80) or Eq. (3.16). Then, to finish the proof of the Parisi formula, it is enough to show that
$$
\begin{equation*}
\lim _{k \rightarrow \infty} A_{N_{k}}=\lim _{n \rightarrow \infty} \mathscr{P}\left(\zeta^{n}\right), \tag{3.84}
\end{equation*}
$$
since the right-hand side is bounded from below by $\inf _{\zeta} \mathscr{P}(\zeta)$. Recall that $\left(N_{k}\right)$ is a subsequence along which the lower limit in Eq. (3.78) was achieved. To prove Eq. (3.84), it remains to apply Theorem 1.3 with the choice of $C_{z}=\xi^{\prime}$ and $C_{y}=$ $\theta$ in Eq. (1.62). First of all, if we compare the covariance formulae in Eq. (1.62) with Eq. (3.14) for $\psi=\xi^{\prime}$ and $\psi=\theta$ and compare Eq. (1.63) with Eq. (3.80), it is obvious that $\mathscr{P}\left(\zeta^{n}\right)=\mathbb{E} \Phi\left(G^{n}\right)$. The bound (1.64) holds uniformly over all measures $\Gamma$ on the unit sphere of a Hilbert space and, therefore, if we first apply Eq. (1.64) conditionally on the randomness of the measure $G^{n}$ and then average with respect to this randomness, we get
$$
\begin{equation*}
\left|\mathscr{P}\left(\zeta^{n}\right)-\mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G^{n}}\right| \leq \varepsilon . \tag{3.85}
\end{equation*}
$$

Even though we explained this below Theorem 1.3, let us explain one more time that, in order to represent $A_{N}$ in Eq. (3.79) in the form (1.63), we should simply redefine the measure $G_{N}^{\prime}$ as a measure on the subset $N^{-1 / 2} \Sigma_{N}$ of a unit sphere by the map $\pi(\sigma)=N^{-1 / 2} \sigma$ and let $G_{N}^{\pi}=G_{N}^{\prime} \circ \pi^{-1}$. Since the overlap
$$
R_{1,2}=N^{-1} \sigma^{1} \cdot \sigma^{2}=\pi\left(\sigma^{1}\right) \cdot \pi\left(\sigma^{2}\right)
$$
is just a scalar product of the rescaled configurations, the covariance formulae in Eq. (1.62) with the choice of $C_{z}=\xi^{\prime}$ and $C_{y}=\theta$ agree with Eq. (3.60) under this definition and, therefore, $A_{N}=\mathbb{E} \Phi\left(G_{N}^{\pi}\right)$. Again, by Eq. (1.64),
$$
\begin{equation*}
\left|A_{N}-\mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G_{N}^{\pi}}\right| \leq \varepsilon . \tag{3.86}
\end{equation*}
$$
The Gram matrix $Q$ generated by the i.i.d. samples from the measures $G_{N}^{\pi}$ and $G^{n}$ was denoted above by $R^{N}$ and $Q^{n}$ correspondingly and, since, by construction, $R^{N_{k}}$ and $Q^{n}$ converge in distribution to the same overlap matrix $R$ in Eq. (3.81),
$$
\lim _{k \rightarrow \infty} \mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G_{N_{k}}^{\pi}}=\lim _{n \rightarrow \infty} \mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G^{n}} .
$$
Equations (3.85) and (3.86) imply Eq. (3.84) and this finishes the proof of the lower bound in the Parisi formula. The upper bound was proved by the Guerra RSB interpolation and, therefore, the proof of the Parisi formula is complete. \(\square\)

\subsection*{3.7 Generic Mixed $\boldsymbol{p}$-Spin Models}

In this section, we will show that one can say more in the case of the so-called generic mixed $p$-spin models, when the Hamiltonian Eq. (3.1) contains sufficiently many pure $p$-spin terms (3.2), so that the following condition is satisfied:
\begin{itemize}
\item[(G)] Linear span of constants and power functions $x^{p}$ corresponding to $\beta_{p} \neq 0$ in Eq. (3.1) is dense in ( $C[-1,1],\|\cdot\|_{\infty}$ ).
\end{itemize}

We will see that each pure $p$-spin term contains some information about the $p$ th moment of the overlap and, as a result, the condition (G) allows us to characterize the Gibbs measure in the thermodynamic limit without the help of the perturbation term in Eq. (3.18), so the whole picture becomes more pure, in some sense. More specifically, if $G_{N}$ is the Gibbs measure corresponding to the Hamiltonian Eq. (3.1) of a generic mixed $p$-spin model, then we will show that:
\begin{itemize}
\item[(i)] The distribution of the overlap $R_{1,2}$ under $\mathbb{E} G_{N}^{\otimes 2}$ converges to some limit $\zeta^{*}$.
\item[(ii)] The distribution of the entire overlap array $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ under $\mathbb{E} G_{N}^{\otimes \infty}$ converges.
\item[(iii)] The limit of the free energy is given by $\lim _{N \rightarrow \infty} F_{N}=\mathscr{P}\left(\zeta^{*}\right)$.
\end{itemize}

It will also be shown that the support of $\zeta^{*}$ belongs to the interval [0,1] and, when $\zeta^{*}$ is not of the form (3.6)-(3.8), we define
$$
\begin{equation*}
\mathscr{P}\left(\zeta^{*}\right)=\lim _{n \rightarrow \infty} \mathscr{P}\left(\zeta^{n}\right) \tag{3.87}
\end{equation*}
$$
for any sequence of distributions $\left(\zeta^{n}\right)$ of that form such that $\zeta^{n} \rightarrow \zeta^{*}$ weakly.
Lemma 3.4. The limit Eq. (3.87) exists and does not depend on the sequence $\left(\zeta^{n}\right)$.
Proof. Let $G^{n}$ be the Ruelle probability cascade corresponding to the f.o.p. $\zeta^{n}$. Then, as in Eq. (3.85), by Theorem 1.3,
$$
\left|\mathscr{P}\left(\zeta^{n}\right)-\mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G^{n}}\right| \leq \varepsilon .
$$
If we can show that the convergence $\zeta^{n} \rightarrow \zeta^{*}$ implies that the distribution of the overlap array $Q$ under $\mathbb{E}\left(G^{n}\right)^{\otimes \infty}$ converges to the distribution of some array $Q^{*}$ then $\mathbb{E}\left\langle F_{\varepsilon}(Q)\right\rangle_{G_{n}}$ converges to $\mathbb{E} F_{\varepsilon}\left(Q^{*}\right)$ and the assertion of the lemma follows. The diagonal elements $Q_{l, l}=1$, because $\zeta^{n}(\{1\})>0$ and $G^{n}$ is supported on the sphere of radius one, and the off-diagonal elements $\left(Q_{l, l^{\prime}}\right)_{l \neq l^{\prime}}$ converge in distribution by Theorem 2.17. \(\square\)

The properties (i)-(iii) above will be corollaries of the Parisi formula for the free energy. First, we will show that the Parisi formula is differentiable with respect to each inverse temperature parameter $\beta_{p}$ in the definition of the Hamiltonian Eq. (3.1) and express the derivatives in terms of the asymptotic distributions of the overlap $R_{1,2}$. Under the condition (G), for generic mixed $p$-spin models, this will imply property (i). Then, as a consequence of differentiability, we will prove a strong version of the Ghirlanda-Guerra identities for the original Gibbs measure, which in contrast with Theorem 3.2 does not involve any perturbation. This will allow us to deduce the property (ii). Moreover, the validity of the Ghirlanda-Guerra identities implies that, in the thermodynamic limit, the overlap array $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ can be approximated in distribution by the overlap arrays $Q^{n}$ generated by the Ruelle probability cascades $G^{n}$ corresponding to the sequence $\zeta^{n}$ in Eq. (3.87). This is, of course, a consequence of the results of Sect. 2.4. Finally, the property (iii) will be proved using the Aizenman-Sims-Starr representation.

Let us make the dependence of the Parisi functional in Eq. (3.11) on the sequence of parameters ( $\beta_{p}$ ) in the definition of the mixed $p$-spin Hamiltonian in Eq. (3.1) explicit and write $\mathscr{P}(\zeta)=\mathscr{P}\left(\zeta,\left(\beta_{p}\right)\right)$. Similarly, let us denote the Parisi formula by
$$
\begin{equation*}
\mathscr{P}=\mathscr{P}\left(\left(\beta_{p}\right)\right)=\inf _{\zeta} \mathscr{P}\left(\zeta,\left(\beta_{p}\right)\right) . \tag{3.88}
\end{equation*}
$$
Let $\mathscr{M}$ be the set of all limits over subsequences of the distribution of the overlap $R_{1,2}$ under $\mathbb{E} G_{N}^{\otimes 2}$, where $G_{N}$ is the Gibbs measure corresponding to the Hamiltonian Eq. (3.1). Then the following holds (we do not assume the condition (G) here).

Theorem 3.7. For each $p \geq 1$, the Parisi formula $\mathscr{P}\left(\left(\beta_{p}\right)\right)$ is differentiable with respect to $\beta_{p}$ and
$$
\begin{equation*}
\frac{\partial \mathscr{P}}{\partial \beta_{p}}=\beta_{p}\left(1-\int q^{p} d m(q)\right) \tag{3.89}
\end{equation*}
$$
for all limits $m \in \mathscr{M}$ of the overlap distribution under $\mathbb{E} G_{N}^{\otimes 2}$.
Corollary 3.1. Under the condition (G), property (i) holds.
Proof. If $\beta_{p} \neq 0$, then Eq. (3.89) implies that all the limits $m \in \mathscr{M}$ have the same $p$ th moment. Therefore, the condition (G), obviously, implies property (i). \(\square\)

The proof of Theorem 3.7 will be based on two basic observations. First of all, by Hölder's inequality, the free energy
$$
\begin{equation*}
F_{N}=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \sum_{p \geq 1} \beta_{p} H_{N, p}(\sigma) \tag{3.90}
\end{equation*}
$$
is convex in each parameter $\beta_{p}$ and, in fact, in the entire sequence $\left(\beta_{p}\right)$. This means that the Parisi formula $\mathscr{P}\left(\left(\beta_{p}\right)\right)$ in Eq. (3.12) is also convex in $\left(\beta_{p}\right)$, which is not at all obvious from its definition. Convexity will play the most important role, but we will also need the following technical fact about the Parisi functional $\mathscr{P}(\zeta)$.

Lemma 3.5. For each $p \geq 1$, there exist constants $c_{p}, d_{p}$ that depend only on $p$ such that
$$
\begin{equation*}
\left|\frac{\partial^{2} \mathscr{P}(\zeta)}{\partial \beta_{p}^{2}}\right| \leq d_{p}+c_{p} \beta_{p}^{2} \tag{3.91}
\end{equation*}
$$
for all f.o.ps $\zeta$ in Eq. (3.8).
Proof. The second derivative in $\beta_{p}$ of the second term in Eq. (3.11) can be computed explicitly,
$$
(p-1) \sum_{0 \leq l \leq r-1} \zeta_{l}\left(q_{l+1}^{p}-q_{l}^{p}\right),
$$
and it is bounded by $p-1$. To compute the second derivative of the first term in Eq. (3.11), we will use its representation in terms of the Ruelle probability cascades in Eq. (3.15),
$$
\begin{equation*}
\mathbb{E} X_{0}=\mathbb{E} \log \sum_{\alpha \in \mathbb{N}^{r}} \sum_{\varepsilon= \pm 1} v_{\alpha} \exp \varepsilon g_{\xi^{\prime}}\left(h_{\alpha}\right) . \tag{3.92}
\end{equation*}
$$
Let us recall the definition of the Gaussian process $g_{\xi^{\prime}}\left(h_{\alpha}\right)$ in Eq. (3.13). To make the dependence of $g_{\xi^{\prime}}\left(h_{\alpha}\right)$ on $\beta_{p}$ explicit, let us redefine it by
$$
\begin{equation*}
g_{\xi^{\prime}}\left(h_{\alpha}\right)=\sum_{p \geq 1} \sqrt{p} \beta_{p} g_{p-1}\left(h_{\alpha}\right), \tag{3.93}
\end{equation*}
$$
where each $\left(g_{p}\left(h_{\alpha}\right)\right)$ is a Gaussian process defined as in Eq. (3.13) for $\psi(x)=x^{p}$, with the covariance $\mathbb{E} g_{p}\left(h_{\alpha}\right) g_{p}\left(h_{\beta}\right)=\left(h_{\alpha} \cdot h_{\beta}\right)^{p}$, and these processes are independent for all $p \geq 0$. To write the derivatives of Eq. (3.92) in a compact form, let us consider a Gibbs measure on $H \times\{-1,+1\}$,
$$
G\left(h_{\alpha}, \varepsilon\right)=\frac{v_{\alpha} \exp \varepsilon g_{\xi^{\prime}}\left(h_{\alpha}\right)}{Z},
$$
where, as usual, $Z$ is the partition function,
$$
Z=\sum_{\alpha \in \mathbb{N}^{r}} \sum_{\varepsilon= \pm 1} v_{\alpha} \exp \varepsilon g_{\xi^{\prime}}\left(h_{\alpha}\right),
$$
and let us denote by $\langle\cdot\rangle$ the average with respect to $G^{\otimes \infty}$. We will denote a generic element of $H \times\{-1,+1\}$ by $(\sigma, \varepsilon)$ and denote the overlap $\sigma^{l} \cdot \sigma^{l^{\prime}}=R_{l, l^{\prime}}$. Then, using Eq. (3.93), the derivative of Eq. (3.92) with respect to $\beta_{p}$ can be written as
$$
\begin{equation*}
\frac{\partial}{\partial \beta_{p}} \mathbb{E} X_{0}=\sqrt{p} \mathbb{E}\left\langle\varepsilon g_{p-1}(\sigma)\right\rangle . \tag{3.94}
\end{equation*}
$$
Since the covariance $\mathbb{E} g_{p-1}\left(\sigma^{1}\right) g_{\xi^{\prime}}\left(\sigma^{2}\right)=\sqrt{p} \beta_{p} R_{1,2}^{p-1}$, the Gaussian integration by parts formula in Lemma 1.1 (see also Lemma 1.2) implies that this derivative is equal to
$$
\frac{\partial}{\partial \beta_{p}} \mathbb{E} X_{0}=p \beta_{p}\left(1-\mathbb{E}\left\langle\varepsilon^{1} \varepsilon^{2} R_{1,2}^{p-1}\right\rangle\right) .
$$
Similarly to Eq. (3.94), the derivative of $\mathbb{E}\left\langle\varepsilon^{1} \varepsilon^{2} R_{1,2}^{p-1}\right\rangle$ in $\beta_{p}$ can be written as
$$
\begin{aligned}
& \sqrt{p} \mathbb{E}\left\langle\varepsilon^{1} \varepsilon^{2} R_{1,2}^{p-1}\left(\varepsilon^{1} g_{p-1}\left(\sigma^{1}\right)+\varepsilon^{2} g_{p-1}\left(\sigma^{2}\right)-2 \varepsilon^{3} g_{p-1}\left(\sigma^{3}\right)\right)\right\rangle \\
& \quad=2 p \beta_{p} \mathbb{E}\left\langle\varepsilon^{1} \varepsilon^{2} R_{1,2}^{p-1}\left(\varepsilon^{1} \varepsilon^{2} R_{1,2}^{p-1}-4 \varepsilon^{1} \varepsilon^{3} R_{1,3}^{p-1}+3 \varepsilon^{3} \varepsilon^{4} R_{3,4}^{p-1}\right)\right\rangle
\end{aligned}
$$
where the equality follows by the Gaussian integration by parts formula in Lemma 1.2 and where we combined some terms by the symmetry between replicas. This is bounded in absolute value by $16 p \beta_{p}$, which finishes the proof. \(\square\)

Proof (Theorem 3.7). For simplicity of notation, we will fix $p \geq 1$, fix all parameters $\left(\beta_{l}\right)_{l \neq p}$ and think of $\mathscr{P}\left(\zeta,\left(\beta_{p}\right)\right)$ and $\mathscr{P}\left(\left(\beta_{p}\right)\right)$ as functions $\mathscr{P}(\zeta, \beta)$ and $\mathscr{P}(\beta)$ of one variable $\beta=\beta_{p}$. First, we will prove that the function $\mathscr{P}(\beta)$ is differentiable. By Eq. (3.88), for a fixed $\beta_{p}$, we can find f.o.ps $\zeta^{n}$ such that
$$
\begin{equation*}
\mathscr{P}\left(\zeta^{n}, \beta_{p}\right) \leq \mathscr{P}\left(\beta_{p}\right)+\frac{1}{n} . \tag{3.95}
\end{equation*}
$$
To prove that a convex function $\mathscr{P}(\beta)$ is differentiable at $\beta=\beta_{p}$, we need to show that its subdifferential $\partial \mathscr{P}\left(\beta_{p}\right)$ consists of a single point. Let $a \in \partial \mathscr{P}\left(\beta_{p}\right)$. Using

Eq. (3.95), the convexity of $\mathscr{P}(\beta)$ and the fact that $\mathscr{P}(\beta) \leq \mathscr{P}\left(\zeta^{n}, \beta\right)$ for all $\beta$, we get that for all $y>0$,
$$
a \leq \frac{\mathscr{P}\left(\beta_{p}+y\right)-\mathscr{P}\left(\beta_{p}\right)}{y} \leq \frac{\mathscr{P}\left(\zeta^{n}, \beta_{p}+y\right)-\mathscr{P}\left(\zeta^{n}, \beta_{p}\right)+n^{-1}}{y}
$$
and
$$
a \geq \frac{\mathscr{P}\left(\beta_{p}\right)-\mathscr{P}\left(\beta_{p}-y\right)}{y} \geq \frac{\mathscr{P}\left(\zeta^{n}, \beta_{p}\right)-\mathscr{P}\left(\zeta^{n}, \beta_{p}-y\right)-n^{-1}}{y} .
$$
By Eq. (3.91), the second derivative of $\mathscr{P}\left(\zeta^{n}, \beta\right)$ can be controlled in a small neighborhood of $\beta_{p}$ uniformly over all $n \geq 1$ and, using Taylor's expansion, the above inequalities imply
$$
\frac{\partial \mathscr{P}}{\partial \beta}\left(\zeta^{n}, \beta_{p}\right)-L_{p} y-\frac{n^{-1}}{y} \leq a \leq \frac{\partial \mathscr{P}}{\partial \beta}\left(\zeta^{n}, \beta_{p}\right)+L_{p} y+\frac{n^{-1}}{y} .
$$
Setting $y=n^{-1 / 2}$ and letting $n \rightarrow \infty$ prove that $\partial \mathscr{P}\left(\beta_{p}\right)$ consists of a unique point, which proves that $\mathscr{P}(\beta)$ is differentiable. It remains to show Eq. (3.89). This will follow from the Parisi formula, $\lim _{N \rightarrow \infty} F_{N}(\beta)=\mathscr{P}(\beta)$, where we made the dependence of the free energy on $\beta$ explicit. The convexity of $F_{N}(\beta)$ implies that
$$
\frac{F_{N}\left(\beta_{p}\right)-F_{N}\left(\beta_{p}-y\right)}{y} \leq F_{N}^{\prime}\left(\beta_{p}\right) \leq \frac{F_{N}\left(\beta_{p}+y\right)-F_{N}\left(\beta_{p}\right)}{y}
$$
for all $y>0$. Taking the limit $N \rightarrow \infty$ first, then letting $y \downarrow 0$, and using that the function $\mathscr{P}(\beta)$ is differentiable prove that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} F_{N}^{\prime}(\beta)=\mathscr{P}^{\prime}(\beta) . \tag{3.96}
\end{equation*}
$$
Finally, since the derivative of the free energy in Eq. (3.90) in $\beta=\beta_{p}$ is equal to
$$
\begin{equation*}
F_{N}^{\prime}(\beta)=\frac{1}{N} \mathbb{E}\left\langle H_{N, p}(\sigma)\right\rangle, \tag{3.97}
\end{equation*}
$$
the Gaussian integration by parts formula in Lemma 1.1 implies that
$$
\begin{equation*}
F_{N}^{\prime}(\beta)=\beta\left(1-\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle\right) . \tag{3.98}
\end{equation*}
$$
If we recall that $\mathscr{M}$ is the set of all limits of the distribution of the overlap $R_{1,2}$ under $\mathbb{E} G_{N}^{\otimes 2}$ over subsequences, Eqs. (3.96) and (3.98) imply that
$$
\begin{equation*}
\mathscr{P}^{\prime}\left(\beta_{p}\right)=\lim _{N \rightarrow \infty} F_{N}^{\prime}\left(\beta_{p}\right)=\beta_{p}\left(1-\int q^{p} d m(q)\right), \tag{3.99}
\end{equation*}
$$
for any $m \in \mathscr{M}$. This finishes the proof. \(\square\)

Next, we will show how the differentiability of the Parisi formula implies a strong version of the Ghirlanda-Guerra identities. As in Sect. 3.2, the Ghirlanda-Guerra identities will be a consequence of a general principle of the concentration of the Hamiltonian under the Gibbs measure.

Theorem 3.8. For any $p \geq 1$,
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E}\langle | H_{N, p}(\boldsymbol{\sigma})-\mathbb{E}\left\langle H_{N, p}(\boldsymbol{\sigma})\right\rangle| \rangle=0 . \tag{3.100}
\end{equation*}
$$
Similarly to the argument in Theorem 3.2, Eq. (3.100) implies the Ghirlanda-Guerra identities via the Gaussian integration by parts. Consider a bounded function $f=$ $f\left(\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \leq n}\right)$ and, without loss of generality, suppose that $|f| \leq 1$. Then, as in Eq. (3.36),
$$
\frac{1}{N}\left|\mathbb{E}\left\langle f H_{N, p}(\sigma)\right\rangle-\mathbb{E}\langle f\rangle \mathbb{E}\left\langle H_{N, p}(\sigma)\right\rangle\right| \leq \frac{1}{N} \mathbb{E}\langle | H_{N, p}(\sigma)-\mathbb{E}\left\langle H_{N, p}(\sigma)\right\rangle| \rangle .
$$
Using the Gaussian integration by parts as in the proof of Theorem 3.2, one can check that the left-hand side equals
$$
\beta_{p}\left|n \mathbb{E}\left\langle f R_{1, n+1}^{p}\right\rangle-\mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}^{p}\right\rangle-\sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{p}\right\rangle\right|
$$
and, since the right-hand side goes to zero by Eq. (3.100), we obtain the following strong version of the Ghirlanda-Guerra identities.

Corollary 3.2. For any $p \geq 1$ such that $\beta_{p} \neq 0$,
$$
\begin{equation*}
\lim _{N \rightarrow \infty}\left|\mathbb{E}\left\langle f R_{1, n+1}^{p}\right\rangle-\frac{1}{n} \mathbb{E}\langle f\rangle \mathbb{E}\left\langle R_{1,2}^{p}\right\rangle-\frac{1}{n} \sum_{l=2}^{n} \mathbb{E}\left\langle f R_{1, l}^{p}\right\rangle\right|=0 . \tag{3.101}
\end{equation*}
$$
By comparison with Theorem 3.2 this result does not use any perturbation, but we get the identity for the $p$ th moment of the overlap only if $\beta_{p} \neq 0$ and the pure $p$-spin term is present in the Hamiltonian, which allows us to deduce the Ghirlanda-Guerra identities in the limit for general functions only if our model includes sufficiently many pure $p$-spin terms. As a consequence, we get the following.

Corollary 3.3. Under the condition (G), property (ii) holds.
Proof. By Corollary 3.1, the distribution of the overlap $R_{1,2}$ converges to $\zeta^{*}$. The Corollary 3.2 and condition (G) imply that all asymptotic distributions of $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ over subsequences satisfy the Ghirlanda-Guerra identities. Since, by Theorem 2.13, the distribution of one overlap uniquely determines the distribution of the entire overlap array, all the limits over subsequences coincide, which finishes the proof. Notice that, since the Ghirlanda-Guerra identities hold, $\zeta^{*}$ is supported on [0, 1] by Talagrand's positivity principle. \(\square\)

Proof (Theorem 3.8). As in the proof of Theorem 3.7, for simplicity of notation, let us fix $p \geq 1$, fix all parameters $\left(\beta_{l}\right)_{l \neq p}$ and think of all quantities that depend on $\left(\beta_{p}\right)$ as functions of one variable $\beta=\beta_{p}$. Let us write $H(\sigma)=H_{N, p}(\sigma)$. First, we will show that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E}\langle | H(\sigma)-\langle H(\sigma)\rangle| \rangle=0 . \tag{3.102}
\end{equation*}
$$
Let $\langle\cdot\rangle_{\beta}$ denote the Gibbs average corresponding to the Hamiltonian Eq. (3.1) where $\beta_{p}$ has been replaced by $\beta$. Consider $\beta_{p}^{\prime}>\beta_{p}$ and let $\delta=\beta_{p}^{\prime}-\beta_{p}$. We start with the following obvious equality,
$$
\begin{align*}
\delta \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta_{p}}= & \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta} d \beta \\
& -\int_{\beta_{p}}^{\beta_{p}^{\prime}} \int_{\beta_{p}}^{x} \frac{\partial}{\partial \beta} \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta} d \beta d x . \tag{3.103}
\end{align*}
$$
The derivative of $\mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta}$ in the last integral is equal to
$$
\mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)\left|\left(H\left(\sigma^{1}\right)+H\left(\sigma^{2}\right)-2 H\left(\sigma^{3}\right)\right)\right\rangle_{\beta}
$$
and, using Hölder's inequality, it can be bounded in absolute value by
$$
2 \mathbb{E}\left\langle\left(H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)\right)^{2}\right\rangle_{\beta} \leq 8 \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} .
$$
Using this estimate of the derivative in Eq. (3.103), we obtain the following sequence of obvious inequalities,
$$
\begin{aligned}
\mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta_{p}} \leq & \frac{1}{\delta} \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle_{\beta} d \beta \\
& +\frac{8}{\delta} \int_{\beta_{p}}^{\beta_{p}^{\prime}} \int_{\beta_{p}}^{x} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} d \beta d x \\
\leq & \frac{2}{\delta} \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\langle | H(\sigma)-\langle H(\sigma)\rangle_{\beta}| \rangle_{\beta} d \beta \\
& +8 \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} d \beta \\
\leq & 2\left(\frac{1}{\delta} \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} d \beta\right)^{1 / 2} \\
& +8 \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} d \beta .
\end{aligned}
$$
Therefore, if we introduce the notation
$$
\varepsilon_{N}=\frac{1}{N} \int_{\beta_{p}}^{\beta_{p}^{\prime}} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta} d \beta,
$$
we have shown that
$$
\begin{equation*}
\frac{1}{N} \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle \leq 2 \sqrt{\frac{\varepsilon_{N}}{N \delta}}+8 \varepsilon_{N} . \tag{3.104}
\end{equation*}
$$
Starting with the formula for $F_{N}^{\prime}(\beta)$ in Eq. (3.97), it is easy to see that
$$
F_{N}^{\prime \prime}(\beta)=\frac{1}{N} \mathbb{E}\left\langle\left(H(\sigma)-\langle H(\sigma)\rangle_{\beta}\right)^{2}\right\rangle_{\beta}
$$
and, therefore, we can write
$$
\varepsilon_{N}=\int_{\beta_{p}}^{\beta_{p}^{\prime}} F_{N}^{\prime \prime}(\beta) d \beta=F_{N}^{\prime}\left(\beta_{p}^{\prime}\right)-F_{N}^{\prime}\left(\beta_{p}\right)
$$
Since $F_{N}(\beta)$ is convex, this implies that for any $y>0$,
$$
\varepsilon_{N} \leq \frac{F_{N}\left(\beta_{p}^{\prime}+y\right)-F_{N}\left(\beta_{p}^{\prime}\right)}{y}-\frac{F_{N}\left(\beta_{p}\right)-F_{N}\left(\beta_{p}-y\right)}{y},
$$
and Eq. (3.104) together with the Parisi formula implies
$$
\limsup _{N \rightarrow \infty} \frac{1}{8 N} \mathbb{E}\langle | H\left(\sigma^{1}\right)-H\left(\sigma^{2}\right)| \rangle \leq \frac{\mathscr{P}\left(\beta_{p}^{\prime}+y\right)-\mathscr{P}\left(\beta_{p}^{\prime}\right)}{y}-\frac{\mathscr{P}\left(\beta_{p}\right)-\mathscr{P}\left(\beta_{p}-y\right)}{y} .
$$
Since the left-hand side does not depend on $\beta_{p}^{\prime}$ and $y$, letting $\beta_{p}^{\prime} \rightarrow \beta_{p}$ first, then letting $y \downarrow 0$, and using that, by Theorem 3.7, $\mathscr{P}(\beta)$ is differentiable prove Eq. (3.102). To prove Eq. (3.100), it remains to show that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E}|\langle H(\sigma)\rangle-\mathbb{E}\langle H(\sigma)\rangle|=0 . \tag{3.105}
\end{equation*}
$$
Let us denote $\phi_{N}(\beta)=N^{-1} \log Z_{N}$, so that the free energy $F_{N}(\beta)=\mathbb{E} \phi_{N}(\beta)$. Since
$$
\begin{equation*}
\frac{1}{N} \mathbb{E}|\langle H(\sigma)\rangle-\mathbb{E}\langle H(\sigma)\rangle|=\mathbb{E}\left|\phi_{N}^{\prime}(\beta)-F_{N}^{\prime}(\beta)\right|, \tag{3.106}
\end{equation*}
$$
our goal is to demonstrate that these derivative are close in the limit. Again, the convexity plays a major role. Given $y>0$, let us denote
$$
\begin{aligned}
\delta_{N}(y)= & \left|\phi_{N}(\beta-y)-F_{N}(\beta-y)\right|+\left|\phi_{N}(\beta)-F_{N}(\beta)\right| \\
& +\left|\phi_{N}(\beta+y)-F_{N}(\beta+y)\right| .
\end{aligned}
$$
The convexity of $\phi_{N}(\beta)$ implies that we can bound $\phi_{N}^{\prime}(\beta)-F_{N}^{\prime}(\beta)$ from above by
$$
\frac{\phi_{N}(\beta+y)-\phi_{N}(\beta)}{y}-F_{N}^{\prime}(\beta) \leq\left|\frac{F_{N}(\beta+y)-F_{N}(\beta)}{y}-F_{N}^{\prime}(\beta)\right|+\frac{\delta_{N}(y)}{y}
$$
and, similarly, we can bound $\phi_{N}^{\prime}(\beta)-F_{N}^{\prime}(\beta)$ from below by
$$
\frac{\phi_{N}(\beta)-\phi_{N}(\beta-y)}{y}-F_{N}^{\prime}(\beta) \geq-\left|\frac{F_{N}(\beta)-F_{N}(\beta-y)}{y}-F_{N}^{\prime}(\beta)\right|-\frac{\delta_{N}(y)}{y} .
$$
Combining these two estimates and taking expectations give
$$
\begin{align*}
\mathbb{E}\left|\phi_{N}^{\prime}(\beta)-F_{N}^{\prime}(\beta)\right| \leq & \left|\frac{F_{N}(\beta+y)-F_{N}(\beta)}{y}-F_{N}^{\prime}(\beta)\right| \\
& +\left|\frac{F_{N}(\beta)-F_{N}(\beta-y)}{y}-F_{N}^{\prime}(\beta)\right|+\frac{\mathbb{E} \delta_{N}(y)}{y} . \tag{3.107}
\end{align*}
$$
Using the Gaussian concentration inequality in Theorem 1.2, it is easy to check that $\mathbb{E} \delta_{N}(y) \leq L N^{-1 / 2}$ for some constant $L>0$ that depends only on the sequence of parameters ( $\beta_{p}$ ), as long as $y$ stays bounded. Letting $N \rightarrow \infty$ in Eq. (3.107) and using the Parisi formula and Eq. (3.96) imply that
$$
\begin{aligned}
\limsup _{N \rightarrow \infty} \mathbb{E}\left|\phi_{N}^{\prime}(\beta)-F_{N}^{\prime}(\beta)\right| \leq & \left|\frac{\mathscr{P}(\beta+y)-\mathscr{P}(\beta)}{y}-\mathscr{P}^{\prime}(\beta)\right| \\
& +\left|\frac{\mathscr{P}(\beta)-\mathscr{P}(\beta-y)}{y}-\mathscr{P}^{\prime}(\beta)\right| .
\end{aligned}
$$
Letting $y \downarrow 0$ and using the differentiability of the Parisi formula prove Eq. (3.105). Together with Eq. (3.102), this finishes the proof. \(\square\)

It remains to explain why the property (iii) holds for generic mixed $p$-spin models. To show this, we will simply combine the Aizenman-Sims-Starr scheme with the techniques developed in this section in the proof of the properties (i) and (ii). As in Sect. 3.5, we begin with Eq. (1.49) and only now we will use that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} F_{N}=\lim _{N \rightarrow \infty} A_{N} \tag{3.108}
\end{equation*}
$$
if the limit on the right-hand side exists, where
$$
A_{N}=\mathbb{E} \log Z_{N+1}-\mathbb{E} \log Z_{N} .
$$
Of course, in the absence of the perturbation, the proof of the Aizenman-Sims-Starr representation in Theorem 3.6 only simplifies and Eq. (3.63) becomes
$$
\begin{equation*}
A_{N}=\mathbb{E} \log \left\langle 2 \operatorname{ch} z_{N}(\sigma)\right\rangle^{\prime}-\mathbb{E} \log \left\langle\exp y_{N}(\sigma)\right\rangle^{\prime}+o(1), \tag{3.109}
\end{equation*}
$$
where $\langle\cdot\rangle^{\prime}$ now denotes the average with respect to the Gibbs measure
$$
\begin{equation*}
G_{N}^{\prime}(\sigma)=\frac{\exp H_{N}^{\prime}(\sigma)}{Z_{N}^{\prime}}, \text { where } Z_{N}^{\prime}=\sum_{\sigma \in \Sigma_{N}} \exp H_{N}^{\prime}(\sigma), \tag{3.110}
\end{equation*}
$$
corresponding to the Hamiltonian $H_{N}^{\prime}(\sigma)$ in Eq. (3.58). The proof of the property (iii) will then easily follow from the following.

Lemma 3.6. Suppose the condition $(G)$ holds. Then, under $\mathbb{E} G_{N}^{\prime \otimes \infty}$, the distribution of the overlap $R_{1,2}$ converges to $\zeta^{*}$, the distribution of the overlap array $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ converges, and the Ghirlanda-Guerra identities hold in the limit.

In other words, all the results that we proved in this section under the measure $\mathbb{E} G_{N}^{\otimes \infty}$ also hold under the measure $\mathbb{E} G_{N}^{\prime \otimes \infty}$ with the same limit $\zeta^{*}$.

Corollary 3.4. Under the condition (G), property (iii) holds.
Proof. If we choose a sequence $\left(\zeta^{n}\right)$ as in Eq. (3.87) then, using Lemma 3.6, one can repeat the proof of Eq. (3.84) in the previous section to show that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} A_{N}=\lim _{n \rightarrow \infty} \mathscr{P}\left(\zeta^{n}\right)=\mathscr{P}\left(\zeta^{*}\right) . \tag{3.111}
\end{equation*}
$$
Recalling Eq. (3.108) finishes the proof. \(\square\)

Proof (Lemma 3.6). Let us denote the free energy corresponding to the Hamiltonian $H_{N}^{\prime}(\sigma)$ by $\hat{F}_{N}=N^{-1} \mathbb{E} \log Z_{N}^{\prime}$. We have seen in the proof of the Aizenman-Sims-Starr representation [recall Eqs. (3.60) and (3.69)[ that the Hamiltonian $H_{N}(\sigma)$ is very close in distribution to the Hamiltonian $H_{N}^{\prime}(\sigma)+y_{N}(\sigma)$ and, since $y_{N}(\sigma)$ is of constant order, the computation similar to Eq. (3.21) shows that $\left|F_{N}-\hat{F}_{N}\right|=$ $O\left(N^{-1}\right)$. This means that $\lim _{N \rightarrow \infty} \hat{F}_{N}=\lim _{N \rightarrow \infty} F_{N}=\mathscr{P}$. Then, exactly the same argument that was used to prove Eq. (3.96) also gives
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{\partial \hat{F}_{N}}{\partial \beta_{p}}=\frac{\partial \mathscr{P}}{\partial \beta_{p}} . \tag{3.112}
\end{equation*}
$$
Let us observe that the covariance of one term $H_{N, p}^{\prime}(\sigma)$ in the definition of the Hamiltonian $H_{N}^{\prime}(\sigma)$ in Eq. (3.58) satisfies
$$
\begin{equation*}
\mathbb{E} H_{N, p}^{\prime}\left(\sigma^{1}\right) H_{N, p}^{\prime}\left(\sigma^{2}\right)=\left(\frac{N}{N+1}\right)^{p-1} N R_{1,2}^{p} . \tag{3.113}
\end{equation*}
$$
Therefore, as in Eqs. (3.97) and (3.98), we can write
$$
\begin{equation*}
\frac{\partial \hat{F}_{N}}{\partial \beta_{p}}=\frac{1}{N} \mathbb{E}\left\langle H_{N, p}^{\prime}(\sigma)\right\rangle^{\prime}=\left(\frac{N}{N+1}\right)^{p-1} \beta_{p}\left(1-\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle^{\prime}\right) . \tag{3.114}
\end{equation*}
$$
Since, by Eqs. (3.96) and (3.112), the derivatives $\partial F_{N} / \partial \beta_{p}$ and $\partial \hat{F}_{N} / \partial \beta_{p}$ converge to the same limit, comparing Eqs. (3.97) and (3.114) implies that $\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle^{\prime}$ and $\mathbb{E}\left\langle R_{1,2}^{p}\right\rangle$ converge to the same limit if $\beta_{p} \neq 0$. If the condition (G) holds, this proves the first assertion that the distribution of the overlap $R_{1,2}$ under $\mathbb{E} G_{N}^{\prime \otimes 2}$ also converges to $\zeta^{*}$.

Next, since $\lim _{N \rightarrow \infty} \hat{F}_{N}=\mathscr{P}$, the proof of Theorem 3.8 can be repeated verbatim to show that for any $p \geq 1$,
$$
\begin{equation*}
\lim _{N \rightarrow \infty} \frac{1}{N} \mathbb{E}\langle | H_{N, p}^{\prime}(\sigma)-\mathbb{E}\left\langle H_{N, p}^{\prime}(\sigma)\right\rangle^{\prime}| \rangle^{\prime}=0 . \tag{3.115}
\end{equation*}
$$
Then, using Eq. (3.113) and property (G), the argument in Corollaries 3.2 and 3.3 yields that the distribution of the overlap array $\left(R_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ under $\mathbb{E} G_{N}^{\prime \otimes \infty}$ converges and satisfies the Ghirlanda-Guerra identities in the limit. \(\square\)

\subsection*{3.8 Universality in the Disorder}

In this section we will consider the following question. Suppose that instead of the original Hamiltonian Eq. (1.2) in the Sherrington-Kirkpatrick model we consider a Hamiltonian
$$
\begin{equation*}
H_{N}(\sigma)=\frac{1}{\sqrt{N}} \sum_{i, j=1}^{N} x_{i j} \sigma_{i} \sigma_{j}, \tag{3.116}
\end{equation*}
$$
where the random variables $x_{i j}$ for $1 \leq i, j \leq N$ are i.i.d., but not necessarily standard Gaussian. Does the free energy
$$
\begin{equation*}
F_{N}=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N}(\sigma) \tag{3.117}
\end{equation*}
$$
depend on the distribution of $\left(x_{i j}\right)$ in the thermodynamic limit? We will prove that the answer is no, under the assumption that
$$
\begin{equation*}
\mathbb{E} x_{11}=0, \mathbb{E} x_{11}^{2}=1 \text { and } \mathbb{E}\left|x_{11}\right|^{3}<\infty . \tag{3.118}
\end{equation*}
$$
In other words, if the third moment is finite, the limit of the free energy depends only on the variance $\mathbb{E} x_{11}^{2}$, which is normalized to be equal to one. The proof will be based on a familiar interpolation technique and an approximate integration by parts formula. For $0 \leq t \leq 1$, let us consider the following interpolating Hamiltonian,
$$
\begin{equation*}
H_{N, t}(\sigma)=\frac{1}{\sqrt{N}} \sum_{i, j=1}^{N}\left(\sqrt{t} x_{i j}+\sqrt{1-t} g_{i j}\right) \sigma_{i} \sigma_{j} \tag{3.119}
\end{equation*}
$$
and the corresponding interpolating free energy
$$
\begin{equation*}
F_{N}(t)=\frac{1}{N} \mathbb{E} \log \sum_{\sigma \in \Sigma_{N}} \exp \beta H_{N, t}(\sigma) . \tag{3.120}
\end{equation*}
$$

Since, collectively, the random variables $\left(x_{i j}\right)$ are called the disorder of the model, the following result expresses the "universality in the disorder."

Theorem 3.9 (Carmona-Hu). Under the assumption (3.118),
$$
\begin{equation*}
\left|F_{N}(1)-F_{N}(0)\right| \leq \frac{3 \beta^{3} \mathbb{E}\left|x_{11}\right|^{3}}{\sqrt{N}} . \tag{3.121}
\end{equation*}
$$
A similar result can be proved in the setting of the mixed $p$-spin models as well, but, for simplicity of notation, we will only write down the proof for the Sherrington-Kirkpatrick model. The bound (3.121) will be obtained by estimating the derivative $F_{N}^{\prime}(t)$, using the following approximate integration by parts formula, which can be viewed as an analogue of the Gaussian integration by parts formula (1.19).

Lemma 3.7. Suppose that $x$ is a random variable that satisfies $\mathbb{E} x=0, \mathbb{E}|x|^{3}<\infty$. If $F: \mathbb{R} \rightarrow \mathbb{R}$ is twice continuously differentiable and $\left\|F^{\prime \prime}\right\|_{\infty}<\infty$ then
$$
\begin{equation*}
\left|\mathbb{E} x F(x)-\mathbb{E} x^{2} \mathbb{E} F^{\prime}(x)\right| \leq \frac{3}{2}\left\|F^{\prime \prime}\right\|_{\infty} \mathbb{E}|x|^{3} . \tag{3.122}
\end{equation*}
$$
Proof. Since $\mathbb{E} x=0$, we can rewrite the left-hand side as
$$
\mathbb{E} x F(x)-\mathbb{E} x^{2} \mathbb{E} F^{\prime}(x)=\mathbb{E} x\left(F(x)-F(0)-x F^{\prime}(0)\right)-\mathbb{E} x^{2} \mathbb{E}\left(F^{\prime}(x)-F^{\prime}(0)\right) .
$$
Using Taylor's formula, this can be bounded in absolute value by
$$
\frac{1}{2}\left\|F^{\prime \prime}\right\|_{\infty} \mathbb{E}|x|^{3}+\left\|F^{\prime \prime}\right\|_{\infty} \mathbb{E} x^{2} \mathbb{E}|x|
$$
and Eq. (3.122) follows by Hölder's inequality, since $\mathbb{E} x^{2} \mathbb{E}|x| \leq \mathbb{E}|x|^{3}$. \(\square\)

Proof (Theorem 3.9). For $0 \leq t \leq 1$, consider the Gibbs measure corresponding to the interpolating Hamiltonian Eq. (3.119),
$$
\begin{equation*}
G_{N, t}(\boldsymbol{\sigma})=\frac{\exp \beta H_{N, t}(\boldsymbol{\sigma})}{Z_{N, t}} \text { where } Z_{N, t}=\sum_{\boldsymbol{\sigma} \in \Sigma_{N}} \exp \beta H_{N, t}(\boldsymbol{\sigma}), \tag{3.123}
\end{equation*}
$$
and let us denote by $\langle\cdot\rangle_{t}$ the average with respect to $G_{N, t}^{\otimes \infty}$. Then, for $0<t<1$, the derivative of the interpolating free energy Eq. (3.120) can be written as
$$
\begin{equation*}
F_{N}^{\prime}(t)=\frac{\beta}{2 \sqrt{t} N^{3 / 2}} \sum_{i, j=1}^{N} \mathbb{E} x_{i j}\left\langle\sigma_{i} \sigma_{j}\right\rangle_{t}-\frac{\beta}{2 \sqrt{1-t} N^{3 / 2}} \sum_{i, j=1}^{N} \mathbb{E} g_{i j}\left\langle\sigma_{i} \sigma_{j}\right\rangle_{t} . \tag{3.124}
\end{equation*}
$$

Let us fix the indices $1 \leq i, j \leq N$ and denote $F=\left\langle\sigma_{i} \sigma_{j}\right\rangle_{t}$. It is easy to see that
$$
\begin{aligned}
& \frac{\partial F}{\partial x_{i j}}=\frac{\beta \sqrt{t}}{\sqrt{N}}\left(1-\left\langle\sigma_{i}^{1} \sigma_{j}^{1} \sigma_{i}^{2} \sigma_{j}^{2}\right\rangle_{t}\right), \\
& \frac{\partial^{2} F}{\partial x_{i j}^{2}}=-\frac{\beta^{2} t}{N}\left(\left\langle\sigma_{i}^{1} \sigma_{j}^{1}\right\rangle_{t}+\left\langle\sigma_{i}^{2} \sigma_{j}^{2}\right\rangle_{t}-2\left\langle\sigma_{i}^{1} \sigma_{j}^{1} \sigma_{i}^{2} \sigma_{j}^{2} \sigma_{i}^{3} \sigma_{j}^{3}\right\rangle_{t}\right) .
\end{aligned}
$$
The second derivative is, obviously, bounded in absolute value by $4 \beta^{2} t N^{-1}$ and, therefore, recalling that $\mathbb{E} x_{i j}^{2}=1$ by Eq. (3.118), the approximate integration by parts formula (3.122) implies that
$$
\left|\frac{\beta}{2 \sqrt{t} N^{3 / 2}} \mathbb{E} x_{i j}\left\langle\sigma_{i} \sigma_{j}\right\rangle_{t}-\frac{\beta^{2}}{2 N^{2}}\left(1-\mathbb{E}\left\langle\sigma_{i}^{1} \sigma_{j}^{1} \sigma_{i}^{2} \sigma_{j}^{2}\right\rangle_{t}\right)\right| \leq \frac{3 \beta^{3} \sqrt{t} \mathbb{E}\left|x_{i j}\right|^{3}}{N^{5 / 2}} .
$$
Similarly, the exact Gaussian integration by parts formula (1.19) implies that
$$
\frac{\beta}{2 \sqrt{1-t} N^{3 / 2}} \mathbb{E} g_{i j}\left\langle\sigma_{i} \sigma_{j}\right\rangle_{t}=\frac{\beta^{2}}{2 N^{2}}\left(1-\mathbb{E}\left\langle\sigma_{i}^{1} \sigma_{j}^{1} \sigma_{i}^{2} \sigma_{j}^{2}\right\rangle_{t}\right)
$$
and, therefore, the derivative Eq. (3.124) can be controlled by
$$
\left|F_{N}^{\prime}(t)\right| \leq \sum_{i, j=1}^{N} \frac{3 \beta^{3} \sqrt{t} \mathbb{E}\left|x_{i j}\right|^{3}}{N^{5 / 2}} \leq \frac{3 \beta^{3} \mathbb{E}\left|x_{11}\right|^{3}}{\sqrt{N}} .
$$
Using the fact that the function $F_{N}(t)$ is continuous on [0,1] and integrating the derivative prove Eq. (3.121). \(\square\)

For example, in the context of the Dean's problem in Sect. 1.1, we can choose the interaction parameters $g_{i j}$ to be independent random signs $\pm 1$, which describe whether two people simply like or dislike each other. Theorem 3.9 implies that, in this case, we can still use the Parisi formula to express the asymptotic behavior of the Dean's problem of optimizing the comfort function (1.1).

\section*{Chapter 4}

\section*{Toward a Generalized Parisi Ansatz}

In the analysis of the Sherrington-Kirkpatrick and mixed $p$-spin models, a key role is played by the fact that the Hamiltonian of these models in Eqs. (1.2) and (1.12) is a Gaussian process with the covariance given by a function of the overlap of spin configurations in $\{-1,+1\}^{N}$. The distribution of such processes is invariant under orthogonal transformations and, as a result, the computation of the free energy can be reduced to the description of asymptotic distributions of the overlaps, which, in some sense, encode the Gibbs measure up to orthogonal transformations. However, for other random Hamiltonians on $\{-1,+1\}^{N}$, understanding the distribution of the overlaps is not sufficient and one would like to study the asymptotic distributions of all coordinates, or spins, of the configurations sampled from the Gibbs measure. In certain models, it is expected that the structure of these asymptotic distributions can be described by some particular realizations of the Ruelle probability cascades on a separable Hilbert space, but, in most cases, these predictions remain an open problem. In this chapter, we will describe an approach that, in some sense, proves these predictions in the setting of the mixed $p$-spin models. Unfortunately, again, the special Gaussian nature of the Hamiltonian will play a crucial role, but at least, we will obtain new information beyond the distribution of the overlaps.

\subsection*{4.1 Asymptotic Spin Distributions}

Let us consider any random Hamiltonian $H_{N}(\sigma)$ on $\Sigma_{N}=\{-1,+1\}^{N}$ whose distribution is invariant under permutations of the coordinates of $\sigma$, which means that if for any permutation $\pi$ of $\{1, \ldots, N\}$ we define $\sigma_{\pi}=\left(\sigma_{\pi(1)}, \ldots, \sigma_{\pi(N)}\right)$ then
$$
\begin{equation*}
\left(H_{N}\left(\sigma_{\pi}\right)\right)_{\sigma \in \Sigma_{N}} \stackrel{d}{=}\left(H_{N}(\sigma)\right)_{\sigma \in \Sigma_{N}} . \tag{4.1}
\end{equation*}
$$
This condition is called the symmetry between sites and it simply means that the individual coordinates of the configurations $\sigma$ play interchangeable roles in
the model. Spin glass models corresponding to such Hamiltonians are usually called mean-field models on $\Sigma_{N}$. Let $G_{N}$ be the Gibbs measure corresponding to the Hamiltonian $H_{N}$ and let $\left(\sigma^{l}\right)_{l \geq 1}$ be an i.i.d. sequence of replicas sampled from $G_{N}$. The individual coordinates of a vector $\sigma \in \Sigma_{N}$ are called spins. Let
$$
\begin{equation*}
S^{N}=\left(\sigma_{i}^{l}\right)_{1 \leq i \leq N, 1 \leq l} \tag{4.2}
\end{equation*}
$$
be the array of all spins of all replicas. In certain mean-field models, for example, in the so-called diluted models, in order to compute the limit of the free energy, one would like to understand the asymptotic distributions of all spins in $S^{N}$ rather than, for example, the distribution of the overlaps, which was sufficient in the SK model. Notice that the overlaps $\left(R_{l, l^{\prime}}\right)$ are, obviously, functions of the array of spins, but $S^{N}$ contains much more information than $\left(R_{l, l^{\prime}}\right)$ and it is easy to see that one can reconstruct the Gibbs measure $G_{N}$ from $S^{N}$ exactly and not only up to orthogonal transformations. Let us denote by $\mu_{N}$ the distribution of $S^{N}$ under $\mathbb{E} G_{N}^{\otimes \infty}$, which means that for any choice of signs $a_{i}^{l} \in\{-1,+1\}$ and for any $n \geq 1$,
$$
\begin{equation*}
\mu_{N}\left(\left\{\sigma_{i}^{l}=a_{i}^{l}: i \leq N, l \leq n\right\}\right)=\mathbb{E} G_{N}^{\otimes n}\left(\left\{\sigma_{i}^{l}=a_{i}^{l}: i \leq N, l \leq n\right\}\right) . \tag{4.3}
\end{equation*}
$$
Let us think of $\mu_{N}$ as a distribution on the set of $\infty \times \infty$ matrices $\left(\sigma_{i}^{l}\right)_{i, l \geq 1}$ simply by setting $\sigma_{i}^{l}=0$ for $i>N$ and let us denote by $\mathscr{M}$ the family of all possible limits of $\left(\mu_{N}\right)$ over subsequences, as usual, in the sense of the convergence of their finite-dimensional marginals. Our goal will be to study the family $\mathscr{M}$ of limiting distributions of all spins and, as the first step, we will explain how one can define an asymptotic analogue of the Gibbs measure $G_{N}$ for these measures.

By the symmetry between sites in Eq. (4.1), the distribution $\mu_{N}$ of the array $S^{N}$ is invariant under permutations of the coordinate indices $1 \leq i \leq N$ and, clearly, it is always invariant under permutations of the replica indices $l \geq 1$. Obviously, these symmetries will be inherited by the limiting distributions and, therefore, if we consider a random array $\left(s_{i}^{l}\right)_{i, l \geq 1}$ with the distribution $\mu \in \mathscr{M}$, it will be exchangeable in the sense of the definition (1.76), that is, for any permutations $\pi$ and $\rho$ of finitely many indices,
$$
\begin{equation*}
\left(s_{\pi(i)}^{\rho(l)}\right)_{i, l \geq 1} \stackrel{d}{=}\left(s_{i}^{l}\right)_{i, l \geq 1} . \tag{4.4}
\end{equation*}
$$
Since all the elements $s_{i}^{l}$ take values $\pm 1$, the Aldous-Hoover representation in Theorem 1.4 (or Theorem A.1) implies that there exists a measurable function $\sigma:[0,1]^{4} \rightarrow\{-1,+1\}$ such that $\mu$ coincides with the distribution of the array
$$
\begin{equation*}
\left(\sigma\left(w, u_{l}, v_{i}, x_{l, i}\right)\right)_{i, l \geq 1}, \tag{4.5}
\end{equation*}
$$
where the random variables $w,\left(u_{l}\right),\left(v_{i}\right),\left(x_{l, i}\right)$ are i.i.d. with the uniform distribution on $[0,1]$. For each element, the last coordinate $x_{l, i}$ is a dummy variable that corresponds to flipping a biased coin to generate a Bernoulli random variable with the expected value
$$
\begin{equation*}
\bar{\sigma}\left(w, u_{l}, v_{i}\right)=\mathbb{E}_{x} \sigma\left(w, u_{l}, v_{i}, x_{l, i}\right), \tag{4.6}
\end{equation*}
$$
where $\mathbb{E}_{x}$ denotes the expectation with respect to the last coordinate only. This means that the function $\bar{\sigma}:[0,1]^{3} \rightarrow[-1,1]$ encodes the distribution $\mu$ of the array $\left(s_{i}^{l}\right)$. This function $\bar{\sigma}$ can be viewed as an asymptotic analogue of the Gibbs measure that can be used to generate the array of all spins. By comparison, the Dovbysh-Sudakov representation guaranteed the existence of a random measure on a Hilbert space that can be used to generate the array of overlaps in the limit. If we denote by $d u$ or $d v$ the Lebesgue measure on [ 0,1 ] then one can also associate $\bar{\sigma}$ with a random measure on $L^{2}([0,1], d v)$ defined by
$$
\begin{equation*}
G=G_{w}=d u \circ(u \rightarrow \bar{\sigma}(w, u, \cdot))^{-1} . \tag{4.7}
\end{equation*}
$$
In other words, the coordinate $w$ corresponds to the randomness of this measure and, for a fixed $w$, the measure $G_{w}$ is the image of the Lebesgue measure $d u$ by the map $u \in[0,1] \rightarrow \bar{\sigma}(w, u, \cdot) \in L^{2}([0,1], d v)$. An i.i.d. sequence of replicas from the measure $G_{w}$ is given by $\left(\bar{\sigma}\left(w, u_{l}, \cdot\right)\right)_{l \geq 1}$, which means that, in the limit, vectors in $\Sigma_{N}$ are replaced by functions in $L^{2}([0,1], d v)$ intersected with the unit ball of $L^{\infty}$, since we know that $|\bar{\sigma}| \leq 1$. Given a "configuration" $\bar{\sigma}\left(w, u_{l}, \cdot\right)$, the spins can be generated by plugging an i.i.d. sequence $\left(v_{i}\right)$ into this function and then flipping a biased coin as above.

Another point of view on the function $\bar{\sigma}$ as a random measure Eq. (4.7) is related to an equivalent way to encode the distribution of the array of spins $S^{N}$ in terms of the so-called multi-overlaps, which is more common in physics literature. Given a sequence $\left(\sigma^{l}\right)$ of replicas from the Gibbs measure $G_{N}$, the quantity
$$
\begin{equation*}
R_{l_{1}, \ldots, l_{n}}=\frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{l_{1}} \cdots \sigma_{i}^{l_{n}} \tag{4.8}
\end{equation*}
$$
is called the multi-overlap of spin configurations $\sigma^{l_{1}}, \ldots, \sigma^{l_{n}}$. It is easy to see that the array of all multi-overlaps encodes the same information asymptotically as the array of all spins in Eq. (4.2). The reason behind this is that, asymptotically, the joint moments of multi-overlaps can be expressed in terms of the joint moments of spins and vice versa. Instead of writing general formulae, for simplicity of notation, let us explain this point with one example. If we write
$$
\begin{aligned}
R_{1,2} R_{1,3,4}^{2} & =\frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{2} \times \frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{3} \sigma_{i}^{4} \times \frac{1}{N} \sum_{i=1}^{N} \sigma_{i}^{1} \sigma_{i}^{3} \sigma_{i}^{4} \\
& =\frac{1}{N^{3}} \sum_{i_{1}, i_{2}, i_{3}=1}^{N}\left(\sigma_{i_{1}}^{1} \sigma_{i_{1}}^{2}\right)\left(\sigma_{i_{2}}^{1} \sigma_{i_{2}}^{3} \sigma_{i_{2}}^{4}\right)\left(\sigma_{i_{3}}^{1} \sigma_{i_{3}}^{3} \sigma_{i_{3}}^{4}\right)
\end{aligned}
$$
then the contribution of the terms for which at least two of the indices $i_{1}, i_{2}, i_{3}$ are equal will be negligible in the limit, since the number of such terms is of order $N^{2}$. The symmetry between sites in Eq. (4.1) implies that
$$
\lim _{N \rightarrow \infty} \mathbb{E}\left\langle R_{1,2} R_{1,3,4}^{2}\right\rangle=\lim _{N \rightarrow \infty} \mathbb{E}\left\langle\left(\sigma_{1}^{1} \sigma_{1}^{2}\right)\left(\sigma_{2}^{1} \sigma_{2}^{3} \sigma_{2}^{4}\right)\left(\sigma_{3}^{1} \sigma_{3}^{3} \sigma_{3}^{4}\right)\right\rangle
$$
along any subsequence $\left(N_{k}\right)$ for which either of these limits exists. If $\mu \in \mathscr{M}$ is the limit of the distribution of spins $\mu_{N}$ along some subsequence then the asymptotic representation (4.5) implies that the right-hand side can be written as $\mathbb{E} R_{1,2}^{\infty}\left(R_{1,3,4}^{\infty}\right)^{2}$ with the notation
$$
\begin{equation*}
R_{l_{1}, \ldots, l_{n}}^{\infty}=\mathbb{E}_{v} \bar{\sigma}\left(w, u_{l_{1}}, v\right) \cdots \bar{\sigma}\left(w, u_{l_{n}}, v\right), \tag{4.9}
\end{equation*}
$$
where $\mathbb{E}_{v}$ is the expectation in the last coordinate $v$ only. The general case is very similar and all the joint moments of the multi-overlaps in Eq. (4.8) under $G_{N}^{\otimes \infty}$ converge to the joints moments of the array (4.9) along the same subsequence. From the point of view of multi-overlaps, the interpretation of the function $\bar{\sigma}$ as a random measure Eq. (4.7) is also very natural, since the average of the product of spin configurations in Eq. (4.8) becomes the average of the product of the asymptotic configurations in Eq. (4.9), given by functions in the intersection of $L^{2}([0,1], d v)$ with the unit ball of $L^{\infty}$. Notice that, in the limit, the overlaps $\left(R_{l, l^{\prime}}^{\infty}\right)$ are defined by the scalar products of replicas $\left(\bar{\sigma}\left(w, u_{l}, \cdot\right)\right)_{l \geq 1}$ from the random measure $G_{w}$ in Eq. (4.7) on the Hilbert space $L^{2}([0,1], d v)$, which means that, in this particular case, we obtain the Dovbysh-Sudakov representation directly from the Aldous-Hoover representation (4.5). The existence of the asymptotic Gibbs measure Eq. (4.7) which encodes the asymptotic distribution of all spins $\mu \in \mathscr{M}$ can be very useful in the study of mean-field models on $\Sigma_{N}$ and, in the case of the mixed $p$-spin models, we will approximate this measure explicitly in terms of the Ruelle probability cascades.

\subsection*{4.2 Regularizing Perturbations}

From now on we will consider the mixed $p$-spin model with the Hamiltonian $H_{N}(\sigma)$ in Eq. (3.1). As we have seen in the previous chapters, the study of the asymptotic distributions of the overlaps was motivated by their role in the computation of the free energy in the thermodynamic limit. The main tool that allowed us to describe these asymptotic distributions was the Ghirlanda-Guerra identities, which connected the asymptotic Gibbs measures with the Ruelle probability cascades. The Ghirlanda-Guerra identities were proved by adding a small perturbation term to the original Hamiltonian, small enough not to affect the limit of the free energy but large enough to force the Gibbs measure to satisfy these identities. In the same spirit, if computing the free energy is our primary goal then we are free to add any perturbation to the original Hamiltonian if it helps us study the asymptotic distributions of spins, as long as the perturbation is small enough not to affect the free energy. In this section, we will introduce one such perturbation which implies a very useful property of convergence of spin distributions. In the next section we will see that, due to this property, the asymptotic Gibbs measures satisfy an invariance principle that will be used later to describe the structure of these measures. Besides these new properties, we will still need the Ghirlanda-Guerra identities to describe the asymptotic overlap distributions in terms of the Ruelle probability cascades and,
for this purpose, we should include the perturbation Hamiltonian Eq. (3.17) as in Sect. 3.2, which forces the Gibbs measure to satisfy these identities. However, for simplicity of notation, we will omit the perturbation term Eq. (3.17) in this chapter and will focus on the new perturbation and its properties. It is very easy to see that when we include both perturbations, they do not affect each other's influence on the Gibbs measure and still induce their corresponding properties. Consider any increasing sequence $\left(c_{N}\right)$ such that
$$
\begin{equation*}
\lim _{N \rightarrow \infty} c_{N}=+\infty \text { and } \lim _{N \rightarrow \infty}\left(c_{N+1}-c_{N}\right)=0 . \tag{4.10}
\end{equation*}
$$
The last property obviously implies that $c_{N}=o(N)$. For $k \geq 1$, let $\left(z_{N, k}(\sigma)\right)$ and $\left(y_{N, k}(\sigma)\right)$ be independent copies of the Gaussian processes defined in Eq. (3.60) and consider the perturbation Hamiltonian
$$
\begin{equation*}
h_{N}(\sigma)=\sum_{k \leq \pi\left(c_{N}\right)} \log \operatorname{ch} z_{N, k}(\sigma)+\sum_{k \leq \pi^{\prime}\left(c_{N}\right)} y_{N, k}(\sigma), \tag{4.11}
\end{equation*}
$$
where $\pi\left(c_{N}\right)$ and $\pi^{\prime}\left(c_{N}\right)$ are independent Poisson random variables with the mean $c_{N}$. Using a computation similar to Eq. (3.21), one can easily check that adding this perturbation term to the original Hamiltonian $H_{N}(\sigma)$, certainly, does not affect the limit of the free energy, since $c_{N}=o(N)$. The Gaussian processes defined in Eq. (3.60) appeared in the Aizenman-Sims-Starr scheme, which was based on a certain cavity computation, and the perturbation Hamiltonian Eq. (4.11) will be used here to introduce some useful stability properties into similar cavity computations. One of the main consequences of including the perturbation term Eq. (4.11) into our model will be the following property of convergence of the spins distributions in (4.3). Of course, from now on, the Gibbs measure $G_{N}$ and the spin distributions $\mu_{N}$ correspond to the perturbed Hamiltonian $H_{N}(\sigma)+h_{N}(\sigma)$.

Theorem 4.1. If $\mu_{N}$ in Eq. (4.3) converges to $\mu$ over some subsequence $\left(N_{k}\right)_{k \geq 1}$ then it also converges to $\mu$ over the subsequence $\left(N_{k}+n\right)_{k \geq 1}$ for any $n \geq 1$.

First, we will prove a simple technical result. For a moment, let $\langle\cdot\rangle$ denote the average with respect to the Gibbs measure corresponding to the sum of an arbitrary Hamiltonian on $\Sigma_{N}$ and a perturbation term Eq. (4.11), and let $\langle\cdot\rangle^{\prime}$ denote the average with respect to the Gibbs measure corresponding to the sum of the same arbitrary Hamiltonian and a perturbation term as in Eq. (4.11) only with the number of terms replaced by $\pi\left(c_{N}\right)+n$ instead of $\pi\left(c_{N}\right)$ in the first sum and $\pi^{\prime}\left(c_{N}\right)+m$ instead of $\pi^{\prime}\left(c_{N}\right)$ in the second sum, for any finite $m, n \geq 0$. Then the following holds.

Lemma 4.1. For any bounded function $h$ of finitely many coordinates (spins) in the array (4.2),
$$
\begin{equation*}
\lim _{N \rightarrow \infty}\left|\mathbb{E}\langle h\rangle^{\prime}-\mathbb{E}\langle h\rangle\right|=0 . \tag{4.12}
\end{equation*}
$$

Proof. Without loss of generality, we can assume that $|h| \leq 1$. If we now denote by $\pi(\lambda, k)=\lambda^{k} e^{-\lambda} / k!$ the weights of the Poisson distribution with the mean $\lambda$ and
denote by $\langle\cdot\rangle_{i, j}$ the Gibbs average $\langle\cdot\rangle$ conditionally on the event that $\pi\left(c_{N}\right)=i$ and $\pi^{\prime}\left(c_{N}\right)=j$ then
$$
\mathbb{E}\langle h\rangle=\sum_{i, j \geq 0} \pi\left(c_{N}, i\right) \pi\left(c_{N}, j\right) \mathbb{E}\langle h\rangle_{i, j},
$$
and, similarly,
$$
\begin{aligned}
\mathbb{E}\langle h\rangle^{\prime} & =\sum_{i, j \geq 0} \pi\left(c_{N}, i\right) \pi\left(c_{N}, j\right) \mathbb{E}\langle h\rangle_{i+n, j+m} \\
& =\sum_{i \geq n, j \geq m} \pi\left(c_{N}, i-n\right) \pi\left(c_{N}, j-m\right) \mathbb{E}\langle h\rangle_{i, j} .
\end{aligned}
$$
Therefore, the difference $\left|\mathbb{E}\langle h\rangle^{\prime}-\mathbb{E}\langle h\rangle\right|$ can be bounded by
$$
\begin{aligned}
& \sum_{i \geq n, j \geq m}\left|\pi\left(c_{N}, i-n\right) \pi\left(c_{N}, j-m\right)-\pi\left(c_{N}, i\right) \pi\left(c_{N}, j\right)\right| \\
& \quad+\sum_{i<n} \pi\left(c_{N}, i\right)+\sum_{j<m} \pi\left(c_{N}, j\right) \\
& \leq \sum_{i \geq n}\left|\pi\left(c_{N}, i-n\right)-\pi\left(c_{N}, i\right)\right|+\sum_{j \geq m}\left|\pi\left(c_{N}, j-m\right)-\pi\left(c_{N}, j\right)\right| \\
& \quad+\sum_{i<n} \pi\left(c_{N}, i\right)+\sum_{j<m} \pi\left(c_{N}, j\right) .
\end{aligned}
$$
The last two sums, obviously, go to zero as $N \rightarrow \infty$. One can show that the first and second sums also go to zero, as follows. By Chebyshev's inequality, the Poisson distribution with the mean $c_{N}$ is concentrated inside the interval
$$
\begin{equation*}
c_{N}-\sqrt{c_{N} \log c_{N}} \leq i \leq c_{N}+\sqrt{c_{N} \log c_{N}} \tag{4.13}
\end{equation*}
$$
with probability at least $1-\left(\log c_{N}\right)^{-1}$. If we write
$$
\begin{equation*}
\left|\pi\left(c_{N}, i-n\right)-\pi\left(c_{N}, i\right)\right|=\pi\left(c_{N}, i\right)\left|1-\frac{i!}{(i-n)!}\left(c_{N}\right)^{-n}\right| \tag{4.14}
\end{equation*}
$$
then it remains to observe that
$$
\frac{i!}{(i-n)!}\left(c_{N}\right)^{-n}=\frac{i(i-1) \ldots(i-n+1)}{\left(c_{N}\right)^{n}} \rightarrow 1
$$
as $N \rightarrow \infty$ uniformly over $i$ in Eq. (4.13). This finishes the proof. \(\square\)

Remark 4.1. The same result also holds if we replace $\pi\left(c_{N}\right)$ and $\pi^{\prime}\left(c_{N}\right)$ by Poisson random variables $\pi\left(c_{N}+n\right)$ and $\pi^{\prime}\left(c_{N}+m\right)$ with the means $c_{N}+n$ and $c_{N}+m$, correspondingly. In this case, one can write
$$
\mathbb{E}\langle h\rangle^{\prime}=\sum_{i, j \geq 0} \pi\left(c_{N}+n, i\right) \pi\left(c_{N}+m, j\right) \mathbb{E}\langle h\rangle_{i, j}
$$
and, instead of Eq. (4.14), use
$$
\left|\pi\left(c_{N}+n, i\right)-\pi\left(c_{N}, i\right)\right|=\pi\left(c_{N}, i\right)\left|1-\left(1+\frac{n}{c_{N}}\right)^{i} e^{-n}\right|
$$
and notice that, again, the last factor goes to zero uniformly over the interval Eq. (4.13). Of course, this also means that the same result holds in the mixed cases when, for example, $\pi\left(c_{N}\right)$ is replaced by $\pi\left(c_{N}+n\right)$ and $\pi^{\prime}\left(c_{N}\right)$ is replaced by $\pi^{\prime}\left(c_{N}\right)+m$.

Proof (Theorem 4.1). We will show that the joint moments of spins converge to the same limit over the subsequences that differ by a finite shift $n$. Let
$$
h=\prod_{l \leq m} h_{l} \text { where } h_{l}=\prod_{i \in C_{l}} \sigma_{i}^{l},
$$
for some finite sets of spin coordinates $C_{l}$. Let $\langle\cdot\rangle_{N}$ denote the average with respect to the Gibbs measure $G_{N}$ on $\Sigma_{N}$ corresponding to the Hamiltonian $H_{N}(\sigma)+h_{N}(\sigma)$. We will show that $\lim _{N \rightarrow \infty}\left|\mathbb{E}\langle h\rangle_{N+n}-\mathbb{E}\langle h\rangle_{N}\right|=0$. Let us rewrite $\mathbb{E}\langle h\rangle_{N+n}$ using the so-called cavity computation, by treating the last $n$ coordinates as the cavity coordinates. Let us write $\rho=(\sigma, \varepsilon) \in \Sigma_{N+n}$, where $\sigma=\left(\sigma_{1}, \ldots, \sigma_{N}\right)$ are the first $N$ coordinates and $\varepsilon=\left(\varepsilon_{1}, \ldots, \varepsilon_{n}\right)$ are the last $n$ (cavity) coordinates, and rewrite $H_{N+n}(\rho)$ as
$$
\begin{equation*}
H_{N+n}(\sigma)+\sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)+\delta(\rho), \tag{4.15}
\end{equation*}
$$
where we define (slightly abusing notation)
$$
\begin{equation*}
H_{N+n}(\sigma):=\sum_{p \geq 1} \frac{\beta_{p}}{(N+n)^{(p-1) / 2}} \sum_{i_{1}, \ldots, i_{p}=1}^{N} g_{i_{1} \ldots i_{p}} \sigma_{i_{1}} \ldots \sigma_{i_{p}}, \tag{4.16}
\end{equation*}
$$
each term $\varepsilon_{i} z_{i}(\sigma)$ consists of all the terms in $H_{N+n}(\rho)$ with only one factor $\varepsilon_{i}$ from $\varepsilon$ present, and the last term $\delta(\rho)$ is the sum of all the terms with at least two factors in $\varepsilon$. We have seen the decomposition (4.15) in the case of $n=1$ in Sect. 1.3 for the SK model. It is easy to check that
$$
\mathbb{E} z_{i}\left(\sigma^{1}\right) z_{i}\left(\sigma^{2}\right)=\xi^{\prime}\left(R_{1,2}\right)+o(1),
$$
uniformly over all $\sigma^{1}, \sigma^{2} \in \Sigma_{N}$, and the covariance of $\delta(\rho)$ is also of order $o(1)$, uniformly over $\rho^{1}, \rho^{2}$. Using the Gaussian interpolation method as in the proof of Theorem 3.6, one can replace (and we also redefine) the Hamiltonian $H_{N+n}(\rho)$ in the Gibbs average $\langle\cdot\rangle_{N+n}$ by
$$
\begin{equation*}
H_{N+n}(\rho)=H_{N+n}(\sigma)+\sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma), \tag{4.17}
\end{equation*}
$$
where the Gaussian processes $z_{i}(\sigma)$ are independent of Eq. (4.16) and of each other and have the covariance exactly
$$
\begin{equation*}
\mathbb{E} z_{i}\left(\sigma^{1}\right) z_{i}\left(\sigma^{2}\right)=\xi^{\prime}\left(R_{1,2}\right), \tag{4.18}
\end{equation*}
$$
without the error term $o(1)$. Since $\left|c_{N+n}-c_{N}\right| \rightarrow 0$ by the assumption (4.10), the remark after the proof of Lemma 4.1 implies that we can replace the random variables $\pi\left(c_{N+n}\right)$ and $\pi^{\prime}\left(c_{N+n}\right)$ in the perturbation Hamiltonian $h_{N+n}(\rho)$ by $\pi\left(c_{N}\right)$ and $\pi^{\prime}\left(c_{N}\right)$ without affecting $\mathbb{E}\langle h\rangle_{N+n}$ asymptotically. After that, one can use Gaussian interpolation as in the proof of Theorem 3.6 and the fact that $c_{N}=o(N)$ to show that the random variables $z_{N+n, k}(\rho)$ and $y_{N+n, k}(\rho)$ in the perturbation Hamiltonian $h_{N+n}(\rho)$ can be replaced by $z_{N, k}(\sigma)$ and $y_{N, k}(\sigma)$. In other words, since perturbation is of a smaller order, we can replace $h_{N+n}(\rho)$ in $\langle\cdot\rangle_{N+n}$ by the same perturbation perm $h_{N}(\sigma)$ as in $\langle\cdot\rangle_{N}$ without affecting $\mathbb{E}\langle h\rangle_{N+n}$ asymptotically. Therefore, from now on, we can assume that the average $\langle\cdot\rangle_{N+n}$ corresponds to the Hamiltonian
$$
\begin{equation*}
H_{N+n}(\sigma)+\sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)+h_{N}(\sigma) . \tag{4.19}
\end{equation*}
$$
If we denote by $\langle\cdot\rangle_{N}^{\prime}$ the average on $\Sigma_{N}$ with respect to the Gibbs measure corresponding to the Hamiltonian
$$
\begin{equation*}
H_{N}^{\prime}(\sigma)=H_{N+n}(\sigma)+h_{N}(\sigma) \tag{4.20}
\end{equation*}
$$
then each factor in
$$
\langle h\rangle_{N+n}=\prod_{l \leq m}\left\langle h_{l}\right\rangle_{N+n}=\prod_{l \leq m}\left\langle\prod_{i \in C_{l}} \rho_{i}\right\rangle_{N+n}=\prod_{l \leq m}\left\langle\prod_{i \in C_{l}} \sigma_{i}\right\rangle_{N+n}
$$
(in the last equality we used that, for large $N$, all the sets $C_{l}$ will include only the first $N$ coordinates) can be written as
$$
\left\langle h_{l}\right\rangle_{N+n}=\frac{\left\langle\prod_{i \in C_{l}} \sigma_{i} \operatorname{Av}_{\varepsilon} \exp \sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)\right\rangle_{N}^{\prime}}{\left\langle\operatorname{Av}_{\varepsilon} \exp \sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)\right\rangle_{N}^{\prime}}=\left\langle\prod_{i \in C_{l}} \sigma_{i}\right\rangle_{N}^{\prime \prime},
$$
where we denoted by $\langle\cdot\rangle_{N}^{\prime \prime}$ the average on $\Sigma_{N}$ with respect to the Gibbs measure corresponding to the Hamiltonian
$$
H_{N}^{\prime \prime}(\sigma)=H_{N}^{\prime}(\sigma)+\sum_{i \leq n} \log \operatorname{ch} z_{i}(\sigma)=H_{N+n}(\sigma)+h_{N}^{\prime}(\sigma),
$$
where
$$
h_{N}^{\prime}(\sigma)=h_{N}(\sigma)+\sum_{i \leq n} \log \operatorname{ch} z_{i}(\sigma) .
$$
Since the processes $z_{i}(\sigma)$ are independent copies of $z_{N, k}(\sigma)$, we can redefine
$$
\begin{equation*}
h_{N}^{\prime}(\sigma)=\sum_{k \leq \pi\left(c_{N}\right)+n} \log \operatorname{ch} z_{N, k}(\sigma)+\sum_{k \leq \pi^{\prime}\left(c_{N}\right)} y_{N, k}(\sigma), \tag{4.21}
\end{equation*}
$$
and we showed that $\mathbb{E}\langle h\rangle_{N+n}=\mathbb{E}\langle h\rangle_{N}^{\prime \prime}$. Let us now consider $\mathbb{E}\langle h\rangle_{N}$. It is easy to check that, in distribution, the Hamiltonian $H_{N}(\sigma)$ can be related to the Hamiltonian $H_{N+n}(\sigma)$ in Eq. (4.16) by
$$
\begin{equation*}
H_{N}(\sigma)=H_{N+n}(\sigma)+\sum_{i \leq n} y_{i}(\sigma), \tag{4.22}
\end{equation*}
$$
where $\left(y_{i}(\rho)\right)$ are independent Gaussian processes with the covariance
$$
\mathbb{E} y_{i}\left(\sigma^{1}\right) y_{i}\left(\sigma^{2}\right)=\theta\left(R_{1,2}\right)+o(1) .
$$
Again, using the Gaussian interpolation as in the proof of Theorem 3.6, one can show that redefining the covariance of $y_{i}(\sigma)$ to be exactly $\theta\left(R_{1,2}\right)$ will not affect $\mathbb{E}\langle h\rangle_{N}$ asymptotically. Since such $y_{i}(\sigma)$ are independent copies of $y_{N, k}(\sigma)$, we can assume that the average $\langle\cdot\rangle_{N}$ is defined in terms of the Hamiltonian $H_{N+n}(\sigma)+$ $h_{N}^{\prime \prime}(\sigma)$ where
$$
\begin{equation*}
h_{N}^{\prime \prime}(\sigma)=\sum_{k \leq \pi\left(c_{N}\right)} \log \operatorname{ch} z_{N, k}(\sigma)+\sum_{k \leq \pi^{\prime}\left(c_{N}\right)+n} y_{N, k}(\sigma) . \tag{4.23}
\end{equation*}
$$
Lemma 4.1 then implies that both perturbation terms (4.21) and (4.23) can be replaced by the original perturbation term (4.11) without affecting $\mathbb{E}\langle h\rangle_{N}^{\prime \prime}$ and $\mathbb{E}\langle h\rangle_{N}$ asymptotically and this finishes the proof. \(\square\)

\subsection*{4.3 Invariance via Cavity Method}

Consider a subsequential limit $\mu \in \mathscr{M}$ of the spin distributions $\mu_{N}$ defined in Eq. (4.3) and let $\bar{\sigma}(w, u, v)$ be the function in Eq. (4.6) which encodes this distribution. We have seen that, along the same subsequence, the multi-overlaps (4.8) converge in distribution to the asymptotic multi-overlaps (4.9). Suppose that the overlaps $\left(R_{l, l^{\prime}}^{\infty}\right)$ satisfy the Ghirlanda-Guerra identities (3.83). This can be achieved as in Sect. 3.2 by adding a perturbation Hamiltonian Eq. (3.17), which ensures the validity of the Ghirlanda-Guerra identities on average, and then choosing specific parameters in the perturbation as in the proof of the Parisi formula. One can expect this approach to yield the Ghirlanda-Guerra identities in many other spin glass models, since the proof of these identities in Theorem 3.2 used only mild assumptions on the concentration of the free energy. If the overlaps $\left(R_{l, l^{\prime}}^{\infty}\right)$ satisfy the Ghirlanda-Guerra identities, we know they can be approximated in distribution by Gram matrices $Q^{r}=\left(Q_{l, l^{\prime}}^{r}\right)$ of i.i.d.samples from the Ruelle probability cascades $G^{r}$ on the unit sphere of a Hilbert space, as $r \rightarrow \infty$. This was explained in the Remark 2.1 at the end of Sect. 2.4. A question then arises, can we approximate all multi-overlaps, or all spins, in terms of these Ruelle probability cascades? Or, can we describe the
function $\bar{\sigma}(w, u, v)$, in some sense, in terms of the sequence $G^{r}$ ? We will see that in the mixed $p$-spin models the answer is yes, due to the following invariance property induced by the regularizing perturbation Eq. (4.11). Let $g_{\xi^{\prime}}$ be a Gaussian process defined in Lemma 3.1 with the covariance (3.14) with $\psi=\xi^{\prime}$ and the parameters corresponding to the Ruelle probability cascade $G^{r}$. For simplicity of notation, we will keep the dependence of $g_{\xi^{\prime}}$ on $r$ implicit and will keep track of $r$ by denoting the average with respect to $\left(G^{r}\right)^{\otimes \infty}$ by $\langle\cdot\rangle_{r}$. Let $g_{\xi^{\prime}, i}$ be independent copies of $g_{\xi^{\prime}}$ for $i \geq 1$. Let us consider integers $n, m \geq 1$ and, for each $l \leq m$, consider a set $C_{l} \subseteq\{1, \ldots, n\}$. Integer $m$ will represent a number of replicas and $C_{l}$ will be some set of spin coordinates corresponding to the replica index $l$. If $\left(s_{i}^{l}\right)_{i, l \geq 1}$ is the array of spins with the asymptotic distribution $\mu$, then, by Eq. (4.5), we can write the joint moment of spins in terms of the function $\bar{\sigma}(w, u, v)$ as
$$
\begin{equation*}
\mathbb{E} \prod_{l \leq m} \prod_{i \in C_{l}} s_{i}^{l}=\mathbb{E} \prod_{l \leq m} \prod_{i \in C_{l}} \bar{\sigma}\left(w, u_{l}, v_{i}\right) . \tag{4.24}
\end{equation*}
$$
We will prove that the joint moments of spins can be approximated using the above Ruelle probability cascades $G^{r}$ as follows.

Theorem 4.2. For any $n, m \geq 1$ and any sets $C_{l} \subseteq\{1, \ldots, n\}$ for $l \leq m$,
$$
\begin{equation*}
\mathbb{E} \prod_{l \leq m} \prod_{i \in C_{l}} s_{i}^{l}=\lim _{r \rightarrow \infty} \mathbb{E} \frac{\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} g_{\xi^{\prime}, i}\left(\sigma^{l}\right) \prod_{i \leq n} \operatorname{ch} g_{\xi^{\prime}, i}\left(\sigma^{l}\right)\right\rangle_{r}}{\left\langle\prod_{i \leq n} \operatorname{ch} g_{\xi^{\prime}, i}(\sigma)\right\rangle_{r}^{m}} . \tag{4.25}
\end{equation*}
$$
We will give a detailed interpretation of this invariance property in the next section and, at this moment, notice that, intuitively, the right-hand side depends only on the distribution of the overlaps, since the covariance of the Gaussian processes $g_{\xi^{\prime}, i}$ is a function of the overlap. Indeed, it will be shown in the proof that the right-hand side is a continuous function of the distribution of the overlap matrix $\left(R_{l, l^{\prime}}^{\infty}\right)$. This means that, in some sense, in the mixed $p$-spin models the asymptotic distribution of all spins, or all multi-overlaps, is determined by the distribution of the overlaps.

Proof (Theorem 4.2). Let us consider a product of spins
$$
h=\prod_{l \leq m} h_{l}, \text { where } h_{l}=\prod_{i \in C_{l}} \sigma_{i}^{l},
$$
for some finite sets of spin coordinates $C_{l} \subseteq\{1, \ldots, n\}$. By Theorem 4.1, the left-hand side of Eq. (4.25), which was the limit of $\mathbb{E}\langle h\rangle_{N}$ over some subsequence $\left(N_{k}\right)$, is also the limit of $\mathbb{E}\langle h\rangle_{N+n}$ over the same subsequence. Let us rewrite $\mathbb{E}\langle h\rangle_{N+n}$ using the same cavity computation as in the proof of Theorem 4.1, only now the spins with the coordinates $i \leq n$ will play the roles of cavity coordinates instead of the spins with the coordinates $N+1 \leq i \leq N+n$. Let us write $\rho=(\varepsilon, \sigma) \in \Sigma_{N+n}$, where we denote the first $n$ (cavity) coordinates by $\varepsilon=\left(\varepsilon_{1}, \ldots, \varepsilon_{n}\right)$ and the last $N$ coordinates by $\sigma=\left(\sigma_{1}, \ldots, \sigma_{N}\right)$. First of all, using exactly the same computation leading to Eq. (4.19) in the proof of Theorem 4.1, without affecting $\mathbb{E}\langle h\rangle_{N+n}$
asymptotically, we can replace the Hamiltonian $H_{N+n}(\rho)+h_{N+n}(\rho)$ in the average $\langle\cdot\rangle_{N+n}$ by the Hamiltonian
$$
\begin{equation*}
H_{N+n}(\sigma)+\sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)+h_{N}(\sigma), \tag{4.26}
\end{equation*}
$$
where $H_{N+n}(\sigma)$ was defined in Eq. (4.16) and $z_{i}(\sigma)$ are independent copies of the Gaussian process with the covariance (4.18). Again, as in Eq. (4.20), if we denote by $\langle\cdot\rangle_{N}^{\prime}$ the average on $\Sigma_{N}$ with respect to the Gibbs measure corresponding to the Hamiltonian
$$
\begin{equation*}
H_{N}^{\prime}(\boldsymbol{\sigma})=H_{N+n}(\boldsymbol{\sigma})+h_{N}(\boldsymbol{\sigma}), \tag{4.27}
\end{equation*}
$$
then, using Eq. (4.26), each factor in
$$
\langle h\rangle_{N+n}=\prod_{l \leq m}\left\langle h_{l}\right\rangle_{N+n}=\prod_{l \leq m}\left\langle\prod_{i \in C_{l}} \rho_{i}\right\rangle_{N+n}=\prod_{l \leq m}\left\langle\prod_{i \in C_{l}} \varepsilon_{i}\right\rangle_{N+n}
$$
(now, the first $n$ coordinates are the cavity coordinates $\varepsilon$ ) can be written as
$$
\begin{aligned}
\left\langle\prod_{i \in C_{l}} \varepsilon_{i}\right\rangle_{N+n} & =\frac{\left\langle\operatorname{Av}_{\varepsilon} \prod_{i \in C_{l}} \varepsilon_{i} \exp \sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)\right\rangle_{N}^{\prime}}{\left\langle\operatorname{Av}_{\varepsilon} \exp \sum_{i \leq n} \varepsilon_{i} z_{i}(\sigma)\right\rangle_{N}^{\prime}} \\
& =\frac{\left\langle\prod_{i \in C_{l}} \operatorname{th} z_{i}(\sigma) \prod_{i \leq n} \operatorname{ch} z_{i}(\sigma)\right\rangle_{N}^{\prime}}{\left\langle\prod_{i \leq n} \operatorname{ch} z_{i}(\sigma)\right\rangle_{N}^{\prime}}
\end{aligned}
$$
Therefore, this cavity computation allows us to rewrite the joint moment of spins as
$$
\begin{equation*}
\mathbb{E}\langle h\rangle_{N+n}=\mathbb{E} \frac{\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} z_{i}\left(\sigma^{l}\right) \prod_{i \leq n} \operatorname{ch} z_{i}\left(\sigma^{l}\right)\right\rangle_{N}^{\prime}}{\left\langle\prod_{i \leq n} \operatorname{ch} z_{i}(\sigma)\right\rangle_{N}^{\prime m}}, \tag{4.28}
\end{equation*}
$$
which looks very similar to the right-hand side of Eq. (4.25), especially, if we notice that the covariance of both processes $z_{i}$ and $g_{\xi^{\prime}, i}$ is given by the same function $\xi^{\prime}\left(R_{1,2}\right)$ of the overlap, albeit on different spaces. Another important fact that was observed in the proof of Theorem 4.1 is that, because of the relationship (4.22) and Lemma 4.1, the spin distributions under the Gibbs averages $\langle\cdot\rangle_{N}$ and $\langle\cdot\rangle_{N}^{\prime}$ corresponding to the Hamiltonians $H_{N}(\sigma)+h_{N}(\sigma)$ and $H_{N+n}(\sigma)+h_{N}(\sigma)$ converge to the same limit over any subsequence and, in particular, the overlap matrix $\left(R_{l, l^{\prime}}\right)$ converges in distribution to the same limit. Let us denote
$$
X(\sigma)=\sum_{i \leq n} \log \operatorname{ch} z_{i}(\sigma), Y=\log \langle\exp X(\sigma)\rangle_{N}^{\prime},
$$
and let $Z$ denote the numerator on the right-hand side of Eq. (4.28). With this notation, the right-hand side of Eq. (4.28) is equal to $\mathbb{E} Z \exp (-m Y)$. The rest of the argument resembles the proof of Theorem 1.3. Similarly to Eq. (1.70), the Gaussian concentration inequality in Theorem 1.2 implies that, for small enough $c>0$ and all large enough $a>0$,
$$
\begin{equation*}
\mathbb{P}(|Y| \geq a)=\mathbb{P}\left(\left|\log \langle\exp X(\sigma)\rangle_{N}^{\prime}\right| \geq a\right) \leq \exp \left(-c a^{2}\right) . \tag{4.29}
\end{equation*}
$$

Let $(x)_{a}=\max (-a, \min (x, a))$ and notice that
$$
\left|\exp (-m x)-\exp \left(-m(x)_{a}\right)\right| \leq \max \left(e^{-m a}, \exp (-m x)\right) I(|x|>a) .
$$
Obviously, the numerator in Eq. (4.28) satisfies $\mathbb{E} Z^{2} \leq L$ for some large enough $L>0$ that depends on $n, m$ and the function $\xi^{\prime}$, and Hölder's inequality and Eq. (4.29) imply that
$$
\begin{align*}
& \left|\mathbb{E} Z \exp (-m Y)-\mathbb{E} Z \exp \left(-m(Y)_{a}\right)\right| \\
& \quad \leq \mathbb{E}|Z| \max \left(e^{-m a}, \exp (-m Y)\right) I(|Y|>a) \leq \exp \left(-c a^{2}\right), \tag{4.30}
\end{align*}
$$
for some small enough $c>0$ and large enough $a>0$. Next, let us denote
$$
\exp _{a} x=\max \left(e^{-a}, \min \left(e^{x}, e^{a}\right)\right)
$$
and let $Y^{\prime}=\log \left\langle\exp _{a} X(\sigma)\right\rangle_{N}^{\prime}$. It is easy to check that for all $x, y \in \mathbb{R}$,
$$
\left|\exp \left(-m(x)_{a}\right)-\exp \left(-m(y)_{a}\right)\right| \leq m e^{(m+1) a}|\exp x-\exp y|,
$$
and this implies that
$$
\left|\exp \left(-m(Y)_{a}\right)-\exp \left(-m\left(Y^{\prime}\right)_{a}\right)\right| \leq m e^{(m+1) a}\langle | \exp X(\sigma)-\exp _{a} X(\sigma)| \rangle_{N}^{\prime} .
$$
Since for all $x \in \mathbb{R}$,
$$
\left|\exp x-\exp _{a} x\right| \leq \max \left(e^{-a}, \exp x\right) I(|x| \geq a),
$$
we obtain the following bound:
$$
\begin{aligned}
& \left|\exp \left(-m(Y)_{a}\right)-\exp \left(-m\left(Y^{\prime}\right)_{a}\right)\right| \\
& \quad \leq m e^{(m+1) a}\left\langle\max \left(e^{-a}, \exp X(\sigma)\right) I(|X(\sigma)| \geq a)\right\rangle_{N}^{\prime} .
\end{aligned}
$$
It is easy to see that, for a fixed $\sigma \in \Sigma_{N}, \mathbb{P}(|X(\sigma)| \geq a) \leq \exp \left(-c a^{2}\right)$ for small enough $c>0$ and large enough $a>0$, and, using Hölder's inequality and the fact that $X(\sigma)$ is independent of the randomness in $\langle\cdot\rangle_{N}^{\prime}$,
$$
\begin{aligned}
& \left|\mathbb{E} Z \exp \left(-m(Y)_{a}\right)-\mathbb{E} Z \exp \left(-m\left(Y^{\prime}\right)_{a}\right)\right| \\
& \leq m e^{(m+1) a}\left(\mathbb{E} Z^{2}\right)^{1 / 2}\left(\mathbb{E}\left\langle\max \left(e^{-4 a}, \exp 4 X(\sigma)\right)\right\rangle_{N}^{\prime}\right)^{1 / 4} \\
& \quad \times\left(\mathbb{E}\langle\mathbb{P}(|X(\sigma)| \geq a)\rangle_{N}^{\prime}\right)^{1 / 4} \leq \exp \left(-c a^{2}\right),
\end{aligned}
$$
for small enough $c>0$ and large enough $a>0$. Combining this with Eq. (4.30), we proved that the right-hand side of Eq. (4.28), $\mathbb{E} Z \exp (-m Y)$, can be approximated by
$$
\begin{equation*}
\left|\mathbb{E} Z \exp (-m Y)-\mathbb{E} Z \exp \left(-m\left(Y^{\prime}\right)_{a}\right)\right| \leq \exp \left(-c a^{2}\right), \tag{4.31}
\end{equation*}
$$
for small enough $c>0$ and large enough $a>0$. Since $\left\langle\exp _{a} X(\sigma)\right\rangle_{N}^{\prime}$ takes values in the interval $\left[e^{-a}, e^{a}\right]$, we have $\left(Y^{\prime}\right)_{a}=Y^{\prime}$, and the quantity
$$
\exp \left(-m\left(Y^{\prime}\right)_{a}\right)=\left\langle\exp _{a} X(\sigma)\right\rangle_{N}^{\prime-m}
$$
can be approximated uniformly by polynomials of $\left\langle\exp _{a} X(\sigma)\right\rangle_{N}^{\prime}$. Therefore, Eq. (4.31) implies that the right-hand side of Eq. (4.28), $\mathbb{E} Z \exp (-m Y)$, can be approximated by a linear combination of terms
$$
\begin{equation*}
\mathbb{E} Z\left\langle\exp _{a} X(\sigma)\right\rangle_{N}^{\prime} . \tag{4.32}
\end{equation*}
$$
The argument leading to this approximation did not use explicitly the definition of the Gibbs measure in $\langle\cdot\rangle_{N}^{\prime}$, which means that the right-hand side of Eq. (4.25) can be approximated by exactly the same linear combination in terms of the average $\langle\cdot\rangle_{r}$ and the processes $g_{\xi^{\prime}, i}(\sigma)$. Therefore, to finish the proof, it is enough to show that Eq. (4.32) is a continuous function of the distribution of the overlap matrix $\left(R_{l, l^{\prime}}\right)$, since our choice of the Ruelle probability cascades $G^{r}$ was exactly such that the overlap matrices generated by these cascades converge in distribution to the same limit as the overlap matrices under the Gibbs average $\langle\cdot\rangle_{N}$, which, as we mentioned above, is the same under the Gibbs average $\langle\cdot\rangle_{N}^{\prime}$. Using replicas, we can rewrite (4.32) as
$$
\mathbb{E}\left\langle\mathbb{E}_{z} \prod_{j \leq s} \exp _{a} X\left(\sigma^{m+j}\right) \prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} z_{i}\left(\sigma^{l}\right) \prod_{i \leq n} \operatorname{ch} z_{i}\left(\sigma^{l}\right)\right\rangle_{N}^{\prime},
$$
where $\mathbb{E}_{z}$ is the expectation with respect to $\left(z_{i}(\sigma)\right)$, which can be taken inside the Gibbs average, because these processes are independent of the randomness in $\langle\cdot\rangle_{N}^{\prime}$. Since the covariance of the Gaussian processes $\left(z_{i}(\sigma)\right)$ is given by a continuous function $\xi^{\prime}\left(R_{1,2}\right)$ of the overlap, the expression inside the Gibbs average is a continuous function of the overlaps on $m+s$ replicas. This finishes the proof. \(\square\)

\subsection*{4.4 Structure of Spin Distributions}

Let us fix $r \geq 1$. For simplicity of notation, let us denote by $G=G^{r}$ and $\langle\cdot\rangle=\langle\cdot\rangle_{r}$ the Ruelle probability cascade and its average in Eq. (4.25) and consider the quantity
$$
\begin{equation*}
\mathbb{E} \frac{\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} g_{\xi^{\prime}, i}\left(\sigma^{l}\right) \prod_{i \leq n} \operatorname{ch} g_{\xi^{\prime}, i}\left(\sigma^{l}\right)\right\rangle}{\left\langle\prod_{i \leq n} \operatorname{ch} g_{\xi^{\prime}, i}(\sigma)\right\rangle^{m}} . \tag{4.33}
\end{equation*}
$$
We can think of the hyperbolic cosines as a change of density of the measure $G$, as follows. If we denote
$$
X(\sigma)=\sum_{i \leq n} \log \operatorname{ch} g_{\xi^{\prime}, i}(\sigma),
$$
define the random measure $G^{\prime}$ by
$$
\begin{equation*}
G^{\prime}(\sigma)=\frac{G(\sigma) \exp X(\sigma)}{\langle\exp X(\sigma)\rangle}, \tag{4.34}
\end{equation*}
$$
and let $\langle\cdot\rangle^{\prime}$ be the average with respect to $G^{\prime \otimes \infty}$ then Eq. (4.33) can be rewritten as
$$
\begin{equation*}
\mathbb{E}\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} g_{\xi^{\prime}, i}\left(\sigma^{l}\right)\right\rangle^{\prime} . \tag{4.35}
\end{equation*}
$$
Formally, the change of density in Eq. (4.34) depends on $n$. However, we will show that, due to some invariance property of the Ruelle probability cascades, for all $n \geq 1$,
$$
\begin{equation*}
\mathbb{E}\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} g_{\xi^{\prime}, i}\left(\sigma^{l}\right)\right\rangle^{\prime}=\mathbb{E}\left\langle\prod_{l \leq m} \prod_{i \in C_{l}} \operatorname{th} g_{\xi^{\prime}, i}^{\prime}\left(\sigma^{l}\right)\right\rangle, \tag{4.36}
\end{equation*}
$$
where, for $i \geq 1, g_{\xi^{\prime}, i}^{\prime}(\sigma)$ are independent copies of some random process $g_{\xi^{\prime}}^{\prime}(\sigma)$, which are also independent of the randomness in the average $\langle\cdot\rangle$ with respect to the original Ruelle probability cascade $G$ in Eq. (4.33). The process $g_{\xi^{\prime}}^{\prime}(\sigma)$ will be described below. Once we prove Eq. (4.36), Eq. (4.25) can be interpreted as follows. If the asymptotic distribution of one overlap $R_{1,2}^{\infty}$ is approximated by the functional order parameter of the Ruelle probability cascade $G$, as at the beginning of Sect. 4.3, then the array of all spins $\left(s_{i}^{l}\right)$ can be approximated in distribution by the following procedure. First, we generate the array
$$
\begin{equation*}
\bar{\sigma}_{i, l}=\operatorname{th} g_{\xi^{\prime}, i}^{\prime}\left(\sigma^{l}\right) \text { for } i, l \geq 1, \tag{4.37}
\end{equation*}
$$
where $\left(\sigma^{l}\right)$ is an i.i.d. sequence of replicas from $G$, and then we flip independent biased $\pm 1$ coins with the means $\bar{\sigma}_{i, l}$. Equations (4.25) and (4.36) imply that the joint moments of spins generated in this way will be approximately equal to the corresponding joint moments of spins in $\left(s_{i}^{l}\right)$. This is how the invariance property (4.25) of the asymptotic spin distributions in $\mathscr{M}$, induced by the regularizing perturbation (4.11), allows us to describe the distribution of spins in terms of the Ruelle probability cascades.

In order to prove Eq. (4.36), we will need a generalization of the invariance property (2.84) in the setting of the Ruelle probability cascades. The central idea behind Eq. (2.84) was the invariance property of the Poisson process in Theorem 2.6 and its consequence in Eq. (2.23), which was based on a simple fact that a Gaussian random variable $g$ under a change of density proportional to exp $t g$ has Gaussian distribution with different parameters. Theorem 2.6 will still be our basic tool here, but we will consider more general changes of density of the Ruelle probability cascades. From now on we will assume that the random measure $G$ is defined in Eq. (2.62) and use the notation in Sect. 2.3. First, let us recall the sequence $\left(u_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ in Eq. (2.44). Given a parent vertex $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$, the sequence $\left(u_{\alpha n}\right)_{n \geq 1}$ is the decreasing rearrangement of a Poisson process $\Pi_{\alpha}$ with the mean measure
in Eq. (2.12) corresponding to the parameter $\zeta_{|\alpha|}$ in Eq. (2.42). Recall that we denote the children of the vertex $\alpha$ by $\alpha n$ and $|\alpha|$ is the distance of $\alpha$ from the root of the tree $\emptyset$. Next, we are going to construct a random process $\left(z_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ via some general iterative procedure, where each $z_{\alpha}$ will be a random element on some measurable space $(\mathscr{X}, \mathscr{B})$. Let $v_{0}$ be a probability measure on $(\mathscr{X}, \mathscr{B})$ and, for $1 \leq p \leq r-1$, let
$$
\begin{equation*}
v_{p}: \mathscr{X}^{p} \times \mathscr{B} \rightarrow[0,1] \tag{4.38}
\end{equation*}
$$
be a transition function, which means that for each element $x$ of the product space, $\mathscr{X}^{p}, v_{p}(x, \cdot)$ is a probability measure on the $\sigma$-algebra $\mathscr{B}$ and for each $B \in \mathscr{B}$, $v_{p}(\cdot, B)$ is a measurable function with respect to the product $\sigma$-algebra $\mathscr{B}^{\otimes p}$ on $\mathscr{X}^{p}$. Given these transition functions, we generate $\left(z_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ recursively from the root of the tree, as follows. The sequence $\left(z_{\alpha}\right)_{|\alpha|=1}$ is i.i.d. with the distribution $v_{0}$ and, for $1 \leq p \leq r-1$, given $\left(z_{\alpha}\right)_{|\alpha| \leq p}$, for each $\alpha \in \mathbb{N}^{p}$, the sequence $\left(z_{\alpha n}\right)_{n \geq 1}$ is i.i.d. with the distribution $v_{p}\left(Z_{\alpha}, \cdot\right)$, where we used the notation
$$
\begin{equation*}
Z_{\alpha}=\left(z_{\beta}\right)_{\beta \in p(\alpha)} \in \mathscr{X}^{p} \tag{4.39}
\end{equation*}
$$
and where $p(\alpha)$ is the path from the root of the tree to the vertex $\alpha$, defined in Eq. (2.41). Moreover, the processes $\left(z_{\alpha n}\right)_{n \geq 1}$ are generated independently of each other for $\alpha \in \mathbb{N}^{p}$. We also assume that the process $\left(z_{\alpha}\right)$ is independent of $\left(u_{\alpha}\right)$. Our basic object will be this pair of processes $\left(u_{\alpha}\right),\left(z_{\alpha}\right)$ and we will study their distribution under certain changes of density.

Let us consider a function $X_{r}: \mathscr{X}^{r} \rightarrow \mathbb{R}$ and, recursively over $0 \leq p \leq r-1$, define functions $X_{p}: \mathscr{X}^{p} \rightarrow \mathbb{R}$ by
$$
\begin{equation*}
X_{p}(x)=\frac{1}{\zeta_{p}} \log \int_{\mathscr{X}} \exp \zeta_{p} X_{p+1}\left(x, x_{p+1}\right) v_{p}\left(x, d x_{p+1}\right), \tag{4.40}
\end{equation*}
$$
for $x \in \mathscr{X}^{p}$. In particular, $X_{0}$ is a constant. At the moment, we simply assume that $X_{r}$ is such that all these functions are well defined for all $0 \leq p \leq r-1$ and all $x \in \mathscr{X}^{p}$. Let us define a function
$$
\begin{equation*}
W_{p}\left(x, x_{p+1}\right)=\exp \left(X_{p+1}\left(x, x_{p+1}\right)-X_{p}(x)\right) \tag{4.41}
\end{equation*}
$$
for $x \in \mathscr{X}^{p}$ and $x_{p+1} \in \mathscr{X}$. Let us point out that, by the definition (4.40),
$$
\begin{equation*}
\int_{\mathscr{X}} W_{p}^{\zeta_{p}}\left(x, x_{p+1}\right) v_{p}\left(x, d x_{p+1}\right)=1 \tag{4.42}
\end{equation*}
$$
and, therefore, for each $x \in \mathscr{X}^{p}$, we can think of $W_{p}^{\zeta_{p}}(x, \cdot)$ as a change of density under the transition probability $v_{p}(x, \cdot)$ and define a new transition function
$$
\begin{equation*}
v_{p}^{\prime}(x, B)=\int_{B} W_{p}^{\zeta_{p}}\left(x, x_{p+1}\right) v_{p}\left(x, d x_{p+1}\right) . \tag{4.43}
\end{equation*}
$$

For $p=0, v_{0}^{\prime}$ is just a probability on $(\mathscr{X}, \mathscr{B})$. Let $\left(z_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ be a random process defined iteratively from the root of the tree exactly as $\left(z_{\alpha}\right)$ above, using the transition functions $v_{p}^{\prime}(x, B)$ instead of $v_{p}(x, B)$. Given the random arrays $\left(u_{\alpha}\right),\left(z_{\alpha}\right)$ above, for each parent vertex $\alpha \in \mathscr{A} \backslash \mathbb{N}^{r}$, let us define
$$
\begin{equation*}
u_{\alpha n}^{\prime}=u_{\alpha n} W_{|\alpha|}\left(Z_{\alpha}, z_{\alpha n}\right) . \tag{4.44}
\end{equation*}
$$
As in Sect.2.3, we will say that a bijection $\pi: \mathscr{A} \rightarrow \mathscr{A}$ of the vertices of the tree $\mathscr{A}$ preserves the parent-child relationship if children $\alpha n$ of $\alpha$ are mapped into children of $\pi(\alpha), \pi(\alpha n)=(\pi(\alpha), k)$ for some $k \in \mathbb{N}$. We will prove the following generalization of the invariance property (2.93).

Theorem 4.3. There exists a random bijection $\pi: \mathscr{A} \rightarrow \mathscr{A}$ of the vertices of the tree $\mathscr{A}$, which preserves the parent-child relationship, such that
$$
\begin{equation*}
\left(u_{\pi(\alpha)}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \stackrel{d}{=}\left(u_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}},\left(z_{\pi(\alpha)}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \stackrel{d}{=}\left(z_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \tag{4.45}
\end{equation*}
$$
and these two processes are independent of each other.
Notice that the process $\left(u_{\alpha}^{\prime}\right)$ in Eq. (4.44), formally, depends on the process $\left(z_{\alpha}\right)$, but after permutation they become independent. One can recover the invariance property (2.93) by letting the transition functions $v_{p}(x, B)=v_{p}(B)$ be Gaussian distributions on the real line independent of $x$, which means that the random variables $z_{\alpha}$ are all independent of each other, and taking $X_{r}(x)$ to be a linear function. In this case, all $X_{p}$ will be affine, one can compute the transition functions $v_{p}^{\prime}$ in Eq. (4.43) explicitly and they will again be Gaussian shifted by some constants, as in Eq. (2.93).

Proof (Theorem 4.3). Let $\mathscr{F}_{0}$ be the trivial $\sigma$-algebra and, for $0 \leq p \leq r$, let $\mathscr{F}_{p}$ be the $\sigma$-algebra generated by the random processes $u_{\alpha}$ and $z_{\alpha}$ for $|\alpha| \leq p$. We will construct the permutation $\pi$ recursively starting from the root of the tree, $\pi(\emptyset)=\emptyset$, in such a way that $\pi$ restricted to $\mathbb{N}^{p}$ is an $\mathscr{F}_{p}$-measurable bijection of $\mathbb{N}^{p}$ into itself. Simultaneously, we will prove by induction on $p$ that
$$
\begin{equation*}
\left(u_{\pi(\alpha)}^{\prime}\right)_{|\alpha| \leq p} \stackrel{d}{=}\left(u_{\alpha}\right)_{|\alpha| \leq p},\left(z_{\pi(\alpha)}\right)_{|\alpha| \leq p} \stackrel{d}{=}\left(z_{\alpha}^{\prime}\right)_{|\alpha| \leq p}, \tag{4.46}
\end{equation*}
$$
and these two sequences are independent of each other. Suppose that $\pi$ has been constructed for all $|\alpha| \leq p$ and Eq. (4.46) holds. Let us fix $\alpha \in \mathbb{N}^{p}$ and consider the sequence
$$
\begin{equation*}
\left(\left(u_{\pi(\alpha) n}^{\prime}, z_{\pi(\alpha) n}\right)\right)_{n \geq 1}=\left(\left(u_{\pi(\alpha) n} W_{|\alpha|}\left(Z_{\pi(\alpha)}, z_{\pi(\alpha) n}\right), z_{\pi(\alpha) n}\right)\right)_{n \geq 1}, \tag{4.47}
\end{equation*}
$$
conditionally on $\mathscr{F}_{p}$. Then, $\pi(\alpha)$ and $Z_{\pi(\alpha)}$ are fixed and, by construction, random elements $\left(z_{\pi(\alpha) n}\right)_{n \geq 1}$ are i.i.d. and have the distribution $v_{p}\left(Z_{\pi(\alpha)}, \cdot\right)$. By Eq. (4.42), the conditional expectation
$$
\mathbb{E}\left(W_{p}^{\zeta_{p}}\left(Z_{\pi(\alpha)}, z_{\pi(\alpha) n}\right) \mid Z_{\pi(\alpha)}\right)=1,
$$
and, therefore, Theorem 2.6 implies the following. If $\pi_{\pi(\alpha)}(n)$ is the random bijection of $\mathbb{N}$ that arranges the weights $\left(u_{\pi(\alpha) n}^{\prime}\right)$ in the decreasing order then, conditionally on $\mathscr{F}_{p}$,
$$
\begin{equation*}
\left(\left(u_{\pi(\alpha) \pi_{\pi(\alpha)}^{\prime}(n)}, z_{\pi(\alpha) \pi(\alpha)}(n)\right)\right)_{n \geq 1} \stackrel{d}{=}\left(\left(u_{\alpha n}, z_{\alpha n}^{\prime}\right)\right)_{n \geq 1}, \tag{4.48}
\end{equation*}
$$
where $\left(u_{\alpha n}\right)_{n \geq 1}$ is a decreasing rearrangement of a Poisson process with the mean measure in Eq. (2.12) with the parameter $\zeta=\zeta_{p}$ and, in agreement with Eq. (2.17), $\left(z_{\alpha n}^{\prime}\right)_{n \geq 1}$ are independent markings with the distribution $v_{p}^{\prime}\left(Z_{\pi(\alpha)}, \cdot\right)$ defined in Eq. (4.43), which is the distribution of the random elements $z_{\pi(\alpha) n}$ under the change of density $W_{p}^{\zeta_{p}}\left(Z_{\pi(\alpha)}, z_{\pi(\alpha) n}\right)$. If we define $\pi$ for $\alpha n \in \mathbb{N}^{p+1}$ by
$$
\begin{equation*}
\pi(\alpha n)=\pi(\alpha) \pi_{\pi(\alpha)}(n), \tag{4.49}
\end{equation*}
$$
then, conditionally on $\mathscr{F}_{p}$, for each $\alpha \in \mathbb{N}^{p}$,
$$
\begin{equation*}
\left(\left(u_{\pi(\alpha n)}^{\prime}, z_{\pi(\alpha n)}\right)\right)_{n \geq 1} \stackrel{d}{=}\left(\left(u_{\alpha n}, z_{\alpha n}^{\prime}\right)\right)_{n \geq 1} . \tag{4.50}
\end{equation*}
$$
First of all, by the definition (4.47), it is obvious that, conditionally on $\mathscr{F}_{p}$, the sequences $\left(u_{\pi(\alpha n)}^{\prime}\right)_{n \geq 1}$ are independent for $\alpha \in \mathbb{N}^{p}$. By Eq. (4.50), their distribution does not depend on the condition, which implies that these sequences are independent of $\mathscr{F}_{p}$ and independent of each other for $\alpha \in \mathbb{N}^{p}$. This proves that
$$
\begin{equation*}
\left(u_{\pi(\alpha)}^{\prime}\right)_{|\alpha| \leq p+1} \stackrel{d}{=}\left(u_{\alpha}\right)_{|\alpha| \leq p+1} . \tag{4.51}
\end{equation*}
$$
By the definition (4.47), it is also obvious that, conditionally on $\mathscr{F}_{p}$, the sequences $\left(z_{\pi(\alpha n)}\right)_{n \geq 1}$ are independent for $\alpha \in \mathbb{N}^{p}$. We also showed that, conditionally on $\mathscr{F}_{p}$, each sequence $\left(z_{\pi(\alpha n)}\right)_{n \geq 1}$ is generated according to the distribution $v_{p}^{\prime}\left(Z_{\pi(\alpha)}, \cdot\right)$ and, by the induction assumption (4.46), this implies that
$$
\begin{equation*}
\left(z_{\pi(\alpha)}\right)_{|\alpha| \leq p+1} \stackrel{d}{=}\left(z_{\alpha}^{\prime}\right)_{|\alpha| \leq p+1}, \tag{4.52}
\end{equation*}
$$
because this is exactly how the sequence $\left(z_{\alpha}^{\prime}\right)$ is generated. Since the markings $\left(z_{\alpha n}^{\prime}\right)_{n \geq 1}$ in Eqs. (4.48) and (4.50) are independent of $\left(u_{\alpha n}\right)_{n \geq 1}$, the sequences (4.51) and (4.52) are again independent of each other. Finally, notice that the definition (4.49) implies that $\pi$ is now an $\mathscr{F}_{p+1}$-measurable bijection of $\mathbb{N}^{p+1}$ into itself. This proves Eq. (4.46) for $p+1$ and the induction step is complete. Moreover, by Eq. (4.49), $\pi$ preserves the parent-child relationship. This finishes the proof. □

From Eq. (4.45) we obtain the following. Let us recall the definition of the sequence ( $w_{\alpha}$ ) in Eq. (2.45) and, recalling Eq. (4.44), define $w_{\alpha}^{\prime}=\prod_{\beta \in p(\alpha)} u_{\beta}^{\prime}$. Then, for any leaf vertex $\alpha \in \mathbb{N}^{r}$, Eqs. (4.41) and (4.44) imply that $w_{\alpha}^{\prime}=w_{\alpha} \exp \left(X_{r}\left(Z_{\alpha}\right)-\right.$ $X_{0}$ ) and, given a permutation $\pi$ as in Eq. (4.45), Theorem 4.3 implies that
$$
\begin{align*}
\left(w_{\pi(\alpha)} \exp \left(X_{r}\left(Z_{\pi(\alpha)}\right)-X_{0}\right)\right)_{\alpha \in \mathbb{N}^{r}} & \stackrel{d}{=}\left(w_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}, \\
\left(z_{\pi(\alpha)}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} & \stackrel{d}{=}\left(z_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}, \tag{4.53}
\end{align*}
$$
and the two processes are independent of each other. Of course, here we used that, by the definition (4.39) and the fact that $\pi$ preserves parent-child relationship,
$$
Z_{\pi(\alpha)}=\left(z_{\beta}\right)_{\beta \in p(\pi(\alpha))}=\left(z_{\pi(\beta)}\right)_{\beta \in p(\alpha)} .
$$
Let us recall the definition of the sequence $\left(v_{\alpha}\right)$ in Eq. (2.46) and the definition of the Ruelle probability cascade, the random measure $G$ in Eq. (2.62) defined by $G\left(h_{\alpha}\right)=v_{\alpha}$. By analogy with Eq. (2.68), let us define a random measure
$$
\begin{equation*}
G^{\prime}\left(h_{\alpha}\right)=\frac{G\left(h_{\alpha}\right) \exp X_{r}\left(Z_{\alpha}\right)}{\sum_{\beta \in \mathbb{N}^{r}} G\left(h_{\beta}\right) \exp X_{r}\left(Z_{\alpha}\right)} \tag{4.54}
\end{equation*}
$$
by the change of density proportional to $\exp X_{r}\left(Z_{\alpha}\right)$. Since $X_{0}$ is a constant, Eq. (4.53) implies the following generalization of Eq. (2.84).

Theorem 4.4. There exists a random bijection $\pi: \mathscr{A} \rightarrow \mathscr{A}$ of the vertices of the tree $\mathscr{A}$, which preserves the parent-child relationship, such that
$$
\begin{equation*}
\left(G^{\prime}\left(h_{\pi(\alpha)}\right)\right)_{\alpha \in \mathbb{N}^{r}} \stackrel{d}{=}\left(G\left(h_{\alpha}\right)\right)_{\alpha \in \mathbb{N}^{r}},\left(z_{\pi(\alpha)}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \stackrel{d}{=}\left(z_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}} \tag{4.55}
\end{equation*}
$$
and these processes are independent of each other.
This means that, up to a random bijection, the change of density in Eq. (4.54) does not affect the distribution of the weights $G\left(h_{\alpha}\right)$ and, after the rearrangement, the random process $\left(z_{\alpha}\right)$ is generated recursively by the sequence of new transition functions Eq. (4.43). When we apply this result to Gibbs averages, the random bijection $\pi$ disappears, since we sum over all indices $\alpha \in \mathbb{N}^{r}$. For example, given a bounded function $F=F\left(Z_{\alpha}\right)$, we can write
$$
\begin{aligned}
\mathbb{E} \sum_{\alpha \in \mathbb{N}^{r}} F\left(Z_{\alpha}\right) G^{\prime}\left(h_{\alpha}\right) & =\mathbb{E} \sum_{\alpha \in \mathbb{N}^{r}} F\left(Z_{\pi(\alpha)}\right) G^{\prime}\left(h_{\pi(\alpha)}\right) \\
& =\mathbb{E} \sum_{\alpha \in \mathbb{N}^{r}} F\left(Z_{\alpha}^{\prime}\right) G\left(h_{\alpha}\right),
\end{aligned}
$$
and the case of multivariate functions of several replicas is similar. Of course, we have seen this type of argument in Lemma 2.3. Therefore, to conclude that Theorem 4.4 implies Eq. (4.36), we only need to observe that the change of density in Eq. (4.34) is of the same kind as Eq. (4.54). First, consider the case $n=1$. If we recall Eq. (3.13) then
$$
\begin{equation*}
g_{\xi^{\prime}}\left(h_{\alpha}\right)=\eta_{0} \xi^{\prime}(0)^{1 / 2}+\sum_{\beta \in p(\alpha)} \eta_{\beta}\left(\xi^{\prime}\left(q_{|\beta|}\right)-\xi^{\prime}\left(q_{|\beta|-1}\right)\right)^{1 / 2}, \tag{4.56}
\end{equation*}
$$
where $\eta_{0},\left(\eta_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ are i.i.d. standard Gaussian random variables. This means that, in this case, Eq. (4.34) corresponds to Eq. (4.54) with the choice of
$$
\begin{equation*}
X_{r}\left(\eta_{0},\left(\eta_{\beta}\right)_{\beta \in p(\alpha)}\right)=\log \operatorname{ch} g_{\xi^{\prime}}\left(h_{\alpha}\right) . \tag{4.57}
\end{equation*}
$$
If we fix $\eta_{0}$ and identify $\left(\eta_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ with the process $\left(z_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ in the above construction then we can apply Theorem 4.4 conditionally on $\eta_{0}$ to obtain Eq. (4.36) with
$$
\begin{equation*}
g_{\xi^{\prime}}^{\prime}\left(h_{\alpha}\right)=\eta_{0} \xi^{\prime}(0)^{1 / 2}+\sum_{\beta \in p(\alpha)} \eta_{\beta}^{\prime}\left(\xi^{\prime}\left(q_{|\beta|}\right)-\xi^{\prime}\left(q_{|\beta|-1}\right)\right)^{1 / 2}, \tag{4.58}
\end{equation*}
$$
where the random variables $\left(\eta_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ are generated recursively according to some new transition functions (4.43) that now also depend on $\eta_{0}$. Of course, these transition functions cannot be computed in a closed form because, from the very first step, the recursive construction (4.40) involves computing integrals of the type $\mathbb{E c h}^{\zeta}(a+b \eta)$ for a standard Gaussian random variable $\eta$, but in principle, they can be computed. It should be obvious that, with the choice of the function $X_{r}$ in Eq. (4.57), all the functions in the recursive construction (4.40) are well defined. In the general case, $n \geq 1$, Eq. (4.34) corresponds to Eq. (4.54) with the choice of
$$
X_{r}=\sum_{i \leq n} \log \operatorname{ch} g_{\xi^{\prime}, i}\left(h_{\alpha}\right),
$$
for independent copies $g_{\xi^{\prime}, i}$ of the process (4.58). Of course, in this case, each $z_{\alpha}$ can be identified with the vector $\left(\eta_{\alpha, i}\right)_{i \leq n}$ of independent copies of $\eta_{\alpha}$, and the space $\mathscr{X}$ on which $z_{\alpha}$ are defined is now $\mathbb{R}^{n}$. It is easy to check that independent copies of $\left(\eta_{\alpha}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ will become independent copies of $\left(\eta_{\alpha}^{\prime}\right)_{\alpha \in \mathscr{A} \backslash \mathbb{N}^{0}}$ under the new transition functions (4.43), because, in this case, all the changes of density in Eq. (4.42) will be written as a product of densities in terms of different coordinates for $i \leq n$. One can see this by induction in the recursive construction (4.40), similarly to the computation in Eq. (2.59). This means that the processes $g_{\xi^{\prime}, i}^{\prime}$ will be independent copies of Eq. (4.58) and, therefore, Eq. (4.36) still holds, which completes the description of the asymptotic spin distributions in the mixed $p$-spin models in terms of the Ruelle probability cascades.

A general conjecture in physics states that in many mean-field models, such as the random $K$-sat and random $p$-spin models, one should be able to approximate the asymptotic distributions of spins by generating the array of means $\bar{\sigma}_{i, l}$ exactly the same way as in Eq. (4.37); only the particular process $g_{\xi^{\prime}}^{\prime}\left(h_{\alpha}\right)$, which appears in the setting of the mixed $p$-spin models, is replaced by a more general process of the type $X_{r}\left(Z_{\alpha}\right)$, for general functions of $\left(Z_{\alpha}\right)_{\alpha \in \mathbb{N}^{r}}$ generated recursively as in Eq. (4.39) using some sequences of transition functions (4.38). In the mixed $p$-spin models, the invariance property (4.25), which allowed us to express the joint moments of all spins in terms of the distribution of the overlaps, was the consequence of the very special Gaussian nature of the Hamiltonian in these models. However, in other models, there is no such obvious relation between the spins and the overlaps and some new ideas are needed.

\section*{Appendix}

\section*{A. 1 The Aldous-Hoover Representation II}

In this section, we will prove the Aldous-Hoover representation for exchangeable arrays stated in Theorem 1.4 using a different approach based on the ideas of Lovász and Szegedy in the framework of limits of dense graph sequences. For convenience, let us recall that an infinite random array $s=\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$ is called an exchangeable array if for any permutations $\pi$ and $\rho$ of finitely many indices we have equality in distribution
$$
\begin{equation*}
\left(s_{\pi(l), \rho\left(l^{\prime}\right)}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} . \tag{A.1}
\end{equation*}
$$
We will prove the following.
Theorem A. 1 (Aldous-Hoover). For any infinite exchangeable array $\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1}$,
$$
\begin{equation*}
\left(s_{l, l^{\prime}}\right)_{l, l^{\prime} \geq 1} \stackrel{d}{=}\left(\sigma\left(w, u_{l}, v_{l^{\prime}}, x_{l, l^{\prime}}\right)\right)_{l, l^{\prime} \geq 1} \tag{A.2}
\end{equation*}
$$
for some measurable function $\sigma:[0,1]^{4} \rightarrow \mathbb{R}$ and i.i.d. random variables $w,\left(u_{l}\right)$, $\left(v_{l^{\prime}}\right)$, and $\left(x_{l, l^{\prime}}\right)$ that have the uniform distribution on [0, 1].

As was explained in Sect. 1.4, we only need to consider the case when the entries $s_{l, l^{\prime}}$ take values in [0, 1]. In fact, on first reading, one can even suppose that the entries take two values 0 and 1 , since this case already illustrates all the main ideas, while simplifying the argument. Since two such arrays are equal in distribution if and only if all the joint moments of their entries are equal, we would like to show that for some function $\sigma$, for any $n \geq 1$ and any integer $k_{l, l^{\prime}} \geq 0$,
$$
\begin{align*}
\mathbb{E} \prod_{l, l^{\prime} \leq n} s_{l, l^{\prime}}^{k_{l, l^{\prime}}} & =\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma\left(w, u_{l}, v_{l^{\prime}}, x_{l, l^{\prime}}\right)^{k_{l, l^{\prime}}} \\
& =\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma^{\left(k_{l, l^{\prime}}\right)}\left(w, u_{l}, v_{l^{\prime}}\right), \tag{A.3}
\end{align*}
$$
where we introduced the notation
$$
\begin{equation*}
\sigma^{(k)}(w, u, v)=\int_{0}^{1} \sigma(w, u, v, x)^{k} d x . \tag{A.4}
\end{equation*}
$$
When $s_{l, l^{\prime}} \in\{0,1\}$, it is enough to consider only $k=0,1$. We will construct such function $\sigma$ from the array $\left(s_{l, l^{\prime}}\right)$ itself, using the exchangeability condition (A.1) in the following way. We know that the joint distribution of the entries of $\left(s_{l, l^{\prime}}\right)$ is not affected by permutations and
$$
\mathbb{E} \prod_{l, l^{\prime} \leq n} s_{l, l^{\prime}}^{k_{l, l^{\prime}}}=\mathbb{E} \prod_{l, l^{\prime} \leq n} s_{\pi(l), \rho\left(l^{\prime}\right)}^{k_{l, l^{\prime}}} .
$$
Then, this equality also holds for random permutations and we can take $\pi$ and $\rho$ to be independent uniform random permutations of $\{1, \ldots, N\}$ for $N \geq n$ keeping all other indices fixed. When $N$ is much larger than $n$, the random indices $\pi(l)$ and $\rho(l)$ for $l \leq n$ behave almost like independent uniform random variables on $\{1, \ldots, N\}$. More precisely, if we redefine $\pi(l)$ and $\rho(l)$ for $l \leq n$ to be independent and uniform on $\{1, \ldots, N\}$ then, conditionally on the event
$$
\left\{\pi(l) \neq \pi\left(l^{\prime}\right), \rho(l) \neq \rho\left(l^{\prime}\right) \text { for } 1 \leq l \neq l^{\prime} \leq n\right\},
$$
they will have the same distribution as the first $n$ coordinates of a random permutation. Since, for large $N$, this event has overwhelming probability,
$$
\mathbb{E} \prod_{l, l^{\prime} \leq n} s_{l, l^{\prime}}^{k_{l, l^{\prime}}}=\lim _{N \rightarrow \infty} \mathbb{E} \prod_{l, l^{\prime} \leq n} s_{\pi(l), \rho\left(l^{\prime}\right)}^{k_{l, l^{\prime}}} .
$$
This already resembles Eq. (A.3) if we represent the random variables $\pi(l)$ and $\rho\left(l^{\prime}\right)$ as functions of i.i.d. random variables $u_{l}$ and $v_{l^{\prime}}$, uniform on [0, 1]. If we generate the random array $s=s(w)$ as a function of a uniform random variable $w$ on [0, 1] and define
$$
\begin{equation*}
\sigma_{N}(w, u, v)=s_{l, l^{\prime}}(w) \text { when } u \in\left[\frac{l-1}{N}, \frac{l}{N}\right), v \in\left[\frac{l^{\prime}-1}{N}, \frac{l^{\prime}}{N}\right) \tag{A.5}
\end{equation*}
$$
for $l, l^{\prime} \in\{1, \ldots, N\}$, then we can rewrite the equation above as
$$
\begin{equation*}
\mathbb{E} \prod_{l, l^{\prime} \leq n} s_{l, l^{\prime}}^{k_{l, l^{\prime}}}=\lim _{N \rightarrow \infty} \mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma_{N}\left(w, u_{l}, v_{l^{\prime}}\right)^{k_{l, l^{\prime}}} . \tag{A.6}
\end{equation*}
$$
Exchangeability had played its role. Now, a difficult question arises, how to extract a function $\sigma$ from a (sub)sequence of functions $\sigma_{N}$, so that the limit (A.6) can be written as Eq. (A.3). The key idea is to think of $\sigma_{N}(w, \cdot, \cdot)$ as a (random) function on $[0,1]^{2}$ and to define a distance between such functions that is weak enough to allow us to find a converging subsequence but, at the same time, strong enough to imply the convergence of the joint moments in Eq. (A.6). Another subtle point is that the limiting function $\sigma$ depends on one more coordinate $x \in[0,1]$, so we will, in fact,
be defining simultaneous convergence of the powers $\sigma_{N}(w, \cdot, \cdot)^{k}$ to some functions $\sigma^{(k)}(w, \cdot, \cdot)$ for all $k \geq 1$ that will then be related to one function $\sigma$ via the Eq. (A.4). To motivate the definition of a distance, let us see how we can control the difference between the joint moments
$$
\begin{equation*}
\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma_{N}\left(w, u_{l}, v_{l^{\prime}}\right)^{k_{l, l^{\prime}}}-\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma^{\left(k_{l, l^{\prime}}\right)}\left(w, u_{l}, v_{l^{\prime}}\right) \tag{A.7}
\end{equation*}
$$
in terms of some distance between the functions $\sigma_{N}^{k}$ and $\sigma^{(k)}$. If we consider a pair $T=\left(T_{1}, T_{2}\right)$ of measurable functions $T_{j}:[0,1]^{2} \rightarrow[0,1]$ such that for all $w \in[0,1]$,
$$
T_{1}(w, \cdot), T_{2}(w, \cdot):[0,1] \rightarrow[0,1]
$$
are (Lebesgue) measure-preserving transformations, then, conditionally on $w$, the sequences $\left(T_{1}\left(w, u_{l}\right)\right)_{l \geq 1},\left(T_{2}\left(w, v_{l}\right)\right)_{l \geq 1}$ are i.i.d. with the uniform distribution on [0, 1] and, therefore, the difference in Eq. (A.7) equals
$$
\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma_{N}\left(w, T_{1}\left(w, u_{l}\right), T_{2}\left(w, v_{l^{\prime}}\right)\right)^{k_{l, l^{\prime}}}-\mathbb{E} \prod_{l, l^{\prime} \leq n} \sigma^{\left(k_{l, l^{\prime}}\right)}\left(w, u_{l}, v_{l^{\prime}}\right) .
$$
In other words, from the point of view of the joint moments, we have a freedom to redefine how the function $\sigma_{N}$ depends on the uniform random variables $u$ and $v$ on $[0,1]$. For simplicity of notation, given a function $f:[0,1]^{3} \rightarrow \mathbb{R}$, let us write
$$
\begin{equation*}
f_{T}(w, u, v)=f\left(w, T_{1}(w, u), T_{2}(w, v)\right) . \tag{A.8}
\end{equation*}
$$
The next idea is crucial. If we arrange all pairs $\left(l, l^{\prime}\right)$ for $1 \leq l, l^{\prime} \leq n$ in some linear order $\leq$ and denote
$$
f_{l, l^{\prime}}=\prod_{\left(j, j^{\prime}\right)<\left(l, l^{\prime}\right)} \sigma_{N, T}\left(w, u_{j}, v_{j^{\prime}}\right)^{k_{j, j^{\prime}}} \prod_{\left(j, j^{\prime}\right)>\left(l, l^{\prime}\right)} \sigma^{\left(k_{j, j^{\prime}}\right)}\left(w, u_{j}, v_{j^{\prime}}\right)
$$
then the above difference can be written as a telescopic sum:
$$
\begin{equation*}
\sum_{l, l^{\prime}} \mathbb{E}\left(\sigma_{N, T}\left(w, u_{l}, v_{l^{\prime}}\right)^{k_{l, l^{\prime}}}-\sigma^{\left(k_{l, l^{\prime}}\right)}\left(w, u_{l}, v_{l^{\prime}}\right)\right) f_{l, l^{\prime}} . \tag{A.9}
\end{equation*}
$$
Let us first integrate one term in $u_{l}$ and $v_{l^{\prime}}$, conditionally on all the other random variables. Notice that each factor in $f_{l, l^{\prime}}$ depends only on $u_{l}$, or $v_{l^{\prime}}$, or neither, but not on both, and all factors are bounded in absolute value by 1. Therefore, if we define a distance between two functions $\sigma_{1}, \sigma_{2}:[0,1]^{2} \rightarrow \mathbb{R}$ by
$$
\begin{equation*}
\left\|\sigma_{1}-\sigma_{2}\right\|_{\square}=\sup _{\|f\|_{\infty},\|g\|_{\infty} \leq 1}\left|\iint_{[0,1]^{2}}\left(\sigma_{1}(u, v)-\sigma_{2}(u, v)\right) f(u) g(v) d u d v\right|, \tag{A.10}
\end{equation*}
$$
then the sum in Eq. (A.9) can be bounded in absolute value by
$$
\begin{equation*}
\sum_{l, l^{\prime} \leq n} \mathbb{E}\left\|\sigma_{N, T}(w, \cdot, \cdot)^{k_{l, l^{\prime}}}-\sigma^{\left(k_{l, l^{\prime}}\right)}(w, \cdot, \cdot)\right\|_{\square} . \tag{A.11}
\end{equation*}
$$

Since the difference in Eq. (A.7) does not depend on $T$, we can minimize the bound (A.11) over $T$, which means that, in order to prove Eq. (A.3) and the Aldous-Hoover representation, it is enough to show the following.

Theorem A. 2 (Lovász-Szegedy). For any sequence of functions $\sigma_{N}:[0,1]^{3} \rightarrow$ $[0,1]$, there exists a function $\sigma:[0,1]^{4} \rightarrow[0,1]$ such that
$$
\begin{equation*}
\liminf _{N \rightarrow \infty} \inf _{T} \sum_{k \geq 1} 2^{-k} \mathbb{E}\left\|\sigma_{N, T}(w, \cdot, \cdot)^{k}-\sigma^{(k)}(w, \cdot, \cdot)\right\|_{\square}=0, \tag{A.12}
\end{equation*}
$$
where the functions $\sigma^{(k)}$ are defined in Eq. (A.4).
The distance $\|\cdot\|_{\square}$ is called the cut norm or rectangle norm. It also equals to
$$
\begin{equation*}
\left\|\sigma_{1}-\sigma_{2}\right\|_{\square}=\sup _{A_{1}, A_{2} \subseteq[0,1]}\left|\iint_{A_{1} \times A_{2}}\left(\sigma_{1}(u, v)-\sigma_{2}(u, v)\right) d u d v\right|, \tag{A.13}
\end{equation*}
$$
which is easy to see by approximating the functions $f(u), g(v)$ in Eq. (A.10) by the symmetric convex combinations of indicators of measurable sets in [0, 1]. The distance (A.13) possesses good properties that will allow us to extract a limiting object $\sigma$ along some subsequence of $\left(\sigma_{N}\right)$ in the sense of Eq. (A.12). Its main property will be expressed in the regularity lemma below which will be based on the following.

Lemma A.1. Let $H$ be a Hilbert space and let $\left(H_{n}\right)_{n \geq 1}$ be a sequence of arbitrary subsets $H_{n} \subseteq H$. For any $h \in H$ and $\varepsilon>0$, there exist $n \leq 1+\varepsilon^{-2}$ and $h_{i} \in H_{i}, \lambda_{i} \in \mathbb{R}$ for $i \leq n$ such that for all $h^{\prime} \in H_{n+1}$,
$$
\begin{equation*}
\left|\left\langle h^{\prime}, h-\sum_{i \leq n} \lambda_{i} h_{i}\right\rangle\right| \leq \varepsilon\left\|h^{\prime}\right\|\|h\| . \tag{A.14}
\end{equation*}
$$

Proof. Given $h \in H$ and $n \geq 1$, let us define
$$
\delta_{n}=\inf \left\{\left\|h-h^{*}\right\|^{2}: h^{*}=\sum_{i \leq n} \lambda_{i} h_{i}, h_{i} \in H_{i}, \lambda_{i} \in \mathbb{R}\right\} .
$$

Since $\|h\|^{2} \geq \delta_{1} \geq \delta_{2} \geq \ldots \geq 0$, this implies that
$$
\delta_{n}<\delta_{n+1}+\varepsilon^{2}\|h\|^{2}
$$
for some $n \leq 1+\varepsilon^{-2}$, because, otherwise, for $\varepsilon^{-2}<n_{0} \leq 1+\varepsilon^{-2}$,
$$
\|h\|^{2} \geq \delta_{1} \geq \sum_{1 \leq i \leq n_{0}}\left(\delta_{i}-\delta_{i+1}\right) \geq n_{0} \varepsilon^{2}\|h\|^{2}>\|h\|^{2} .
$$
For such $n$, let us choose $h^{*}=\sum_{i \leq n} \lambda_{i} h_{i}$ such that $\left\|h-h^{*}\right\|^{2} \leq \delta_{n+1}+\varepsilon^{2}\|h\|^{2}$. Then, by the definition of $\delta_{n+1}$, for any $h^{\prime} \in H_{n+1}$ and $t \in \mathbb{R}$,
$$
\left\|h-h^{*}\right\|^{2} \leq\left\|h-h^{*}-t h^{\prime}\right\|^{2}+\varepsilon^{2}\|h\|^{2},
$$
and it is easy to check that this can hold only if Eq. (A.14) holds. \(\square\)

Lemma A. 1 applied to the Hilbert space $H=L^{2}\left([0,1]^{2}, d u d v\right)$ will yield a very useful approximation property with respect to the norm $\|\cdot\|_{\square}$. We will say that $\mathscr{D}$ is a finite product $\sigma$-algebra on $[0,1]^{2}$ if there exist two finite measurable partitions $\mathscr{P}_{1}$ and $\mathscr{P}_{2}$ of [0,1] such that $\mathscr{D}$ is generated by the rectangles $P_{1} \times P_{2}$ such that $P_{1} \in \mathscr{P}_{1}$ and $P_{2} \in \mathscr{P}_{2}$. Let us define the size
$$
\begin{equation*}
|\mathscr{D}|=\max \left(\left|\mathscr{P}_{1}\right|,\left|\mathscr{P}_{2}\right|\right) \tag{A.15}
\end{equation*}
$$
of the partition $\mathscr{D}$ by the largest of the cardinalities of the partitions $\mathscr{P}_{1}, \mathscr{P}_{2}$. Given $h \in H$, let us denote by $h_{\mathscr{D}}$ the conditional expectation $\mathbb{E}(h \mid \mathscr{D})$ of $h$ given $\mathscr{D}$ with respect to the Lebesgue measure,
$$
\begin{equation*}
h_{\mathscr{D}}(u, v)=\frac{1}{\left|P_{1}\right|\left|P_{2}\right|} \iint_{P_{1} \times P_{2}} h(x, y) d x d y, \tag{A.16}
\end{equation*}
$$
for $(u, v) \in P_{1} \times P_{2}$ whenever $\left|P_{1}\right|\left|P_{2}\right|>0$; otherwise, $h_{\mathscr{D}}(u, v)=0$. The following lemma describes a property of the rectangle norm $\|\cdot\|_{\square}$ which will be the key to proving Eq. (A.12). Let $\|\cdot\|$ denote the $L^{2}$-norm on $H$.

Lemma A. 2 (Regularity Lemma). For any $\varepsilon>0$ and any function $h \in H$, there exists a finite product $\sigma$-algebra $\mathscr{D}$ on $[0,1]^{2}$ such that
$$
\begin{equation*}
\left\|h-h_{\mathscr{D}}\right\|_{\square} \leq 2 \varepsilon\|h\| \tag{A.17}
\end{equation*}
$$
and the size $|\mathscr{D}| \leq 2^{1+1 / \varepsilon^{2}}$.
This means that any $h$ can be approximated within $\varepsilon\|h\|$ in the cut norm by a simple step function $h_{\mathscr{D}}$ with the number of steps $|\mathscr{D}|$ controlled uniformly over all $h$. Of course, $\mathscr{D}$ itself can depend on $h$, but its size (A.15) is bounded independently of $h$. To appreciate this result, let us notice that we can, of course, approximate any $h \in H$ by a step function even in the stronger $L^{2}$-norm, but the number of steps, in general, will not be independent of $h$.

Proof (Lemma A.2). Given a rectangle $A=A_{1} \times A_{2} \subseteq[0,1]^{2}$, let us denote by $\mathscr{D}(A)$ a finite product $\sigma$-algebra generated by the rectangles $A_{1} \times[0,1]$ and $[0,1] \times A_{2}$. Let
$$
H_{1}=\{h \in H: h \text { is } \mathscr{D}(A) \text {-measurable for some rectangle } A\} .
$$
Here, the choice of a rectangle $A$ can depend on $h$. Let $H_{n}:=H_{1}$ for all $n \geq 2$. By Lemma A.1, for any $h \in H$, we can find $n \leq 1+\varepsilon^{-2}$ and a linear combination
$$
h^{*}=\sum_{i \leq n} \lambda_{i} h_{i}
$$
with some $h_{i} \in H_{i}, \lambda_{i} \in \mathbb{R}$ for $i \leq n$, such that for all $h^{\prime} \in H_{n+1}$,
$$
\left|\left\langle h^{\prime}, h-h^{*}\right\rangle\right| \leq \varepsilon\left\|h^{\prime}\right\|\|h\| .
$$

Since, for any rectangle $A \subseteq[0,1]^{2}$, its indicator $h^{\prime}=I_{A}$ belongs to $H_{n+1}=H_{1}$, the definition (A.13) implies that
$$
\left\|h-h^{*}\right\|_{\square}=\sup _{A}\left|\left\langle I_{A}, h-h^{*}\right\rangle\right| \leq \varepsilon\|h\| .
$$
If $A^{i}=A_{1}^{i} \times A_{2}^{i}$ is the rectangle corresponding to $h_{i} \in H_{i}=H_{1}$, then the linear combination $h^{*}$ is, obviously, measurable with respect to the $\sigma$-algebra $\mathscr{D}$ generated by $\left\{A^{i}: i \leq n\right\}$. If for $j=1,2, \mathscr{P}_{j}$ is the partition of [0,1] generated by the sets $\left(A_{j}^{i}\right)_{i \leq n}$ then $\mathscr{D}$ is obviously a finite product $\sigma$-algebra generated by the partitions $\mathscr{P}_{1}$ and $\mathscr{P}_{2}$ and its size $|\mathscr{D}|$, defined in Eq. (A.15), is bounded by $2^{n}$. Let us now consider two functions $f=f(u)$ and $g=g(v)$ such that $\|f\|_{\infty},\|g\|_{\infty} \leq 1$. Since Eq. (A.16) implies that $(f g)_{\mathscr{D}}=f_{\mathscr{D}} g_{\mathscr{D}}$ and since both $h_{\mathscr{D}}$ and $h^{*}$ are $\mathscr{D}$-measurable,
$$
\begin{aligned}
\left|\iint\left(h^{*}-h_{\mathscr{D}}\right) f g d u d v\right| & =\left|\iint\left(h^{*}-h_{\mathscr{D}}\right) f_{\mathscr{D}} g_{\mathscr{D}} d u d v\right| \\
& =\left|\iint\left(h^{*}-h\right) f_{\mathscr{D}} g_{\mathscr{D}} d u d v\right| \leq\left\|h^{*}-h\right\|_{\square} \leq \varepsilon\|h\| .
\end{aligned}
$$
Therefore, by Eq. (A.10), $\left\|h^{*}-h_{\mathscr{D}}\right\|_{\square} \leq \varepsilon\|h\|$ and $\left\|h-h_{\mathscr{D}}\right\|_{\square} \leq 2 \varepsilon\|h\|$. \(\square\)

It is worth writing down a simple observation at the end of the above proof as a separate statement.

Lemma A.3. If $h^{*}$ is measurable with respect to some finite product $\sigma$-algebra $\mathscr{D}$ then $\left\|h-h_{\mathscr{D}}\right\|_{\square} \leq 2\left\|h-h^{*}\right\|_{\square}$.

Suppose that, using the regularity lemma, we found a finite product $\sigma$-algebra $\mathscr{D}$ such that $\left\|h-h_{\mathscr{D}}\right\|_{\square} \leq \varepsilon$ and $\mathscr{D}$ is generated by some finite partitions $\mathscr{P}_{1}$ and $\mathscr{P}_{2}$ of $[0,1]$. Since in Eq. (A.12) we have the freedom of applying a measure-preserving transformation to the coordinates $u$ and $v$, before we proceed to prove Theorem A.2, let us first observe that we can "transfer" measurable sets in the partitions $\mathscr{P}_{1}$ and $\mathscr{P}_{2}$ into proper intervals by some measure-preserving transformation without losing control of $\left\|h-h_{\mathscr{D}}\right\|_{\square}$.

Lemma A.4. Suppose we are given two partitions of $[0,1]$ into measurable sets $\left\{P_{1}, \ldots, P_{k}\right\}$ and intervals $\left\{I_{1}, \ldots, I_{k}\right\}$ such that their measures $\left|P_{j}\right|=\left|I_{j}\right|$ for $j \leq k$. Then, there exists a measure-preserving transformation $T$ such that $T\left(I_{j}\right) \subseteq P_{j}$ for $j \leq k$ and $T$ is one-to-one outside a set of measure zero.

Proof. Since this is a very basic exercise in probability, we will only give a brief sketch. For each $j \leq k$, the restriction of the uniform distribution on [0, 1] to $P_{j}$ can be realized by the quantile transformation on the interval $I_{j}$ of the same measure. Since this restriction is a continuous measure, the quantile will be one-to-one. It is not necessarily into $P_{j}$, but the measure of points mapped outside of $P_{j}$ will, obviously, be zero and we can redefine the transformation to map them into a fixed point in $P_{j}$. Define $T$ on $I_{j}$ by this redefined quantile transformation. \(\square\)

Let $T_{1}, T_{2}$ be two such measure-preserving transformations that transfer the partitions $\mathscr{P}_{1}, \mathscr{P}_{2}$ that generate $\mathscr{D}$ in Lemma A. 2 into interval partitions $\mathscr{I}_{1}, \mathscr{I}_{2}$. Let $\mathscr{F}$ be the finite product $\sigma$-algebra generated by $\mathscr{I}_{1}$ and $\mathscr{I}_{2}$. Similarly to Eq. (A.8), for a function $f:[0,1]^{2} \rightarrow \mathbb{R}$ let us define
$$
\begin{equation*}
f_{T}(u, v)=f\left(T_{1}(u), T_{2}(v)\right) . \tag{A.18}
\end{equation*}
$$
Notice that $h_{\mathscr{D}, T}:=\left(h_{\mathscr{D}}\right)_{T}$ is now measurable with respect to $\mathscr{F}$, since its value on the rectangle $I_{1} \times I_{2}$ is given by the value of $h_{\mathscr{D}}$ on the rectangle $P_{1} \times P_{2}$ such that $T_{1}\left(I_{1}\right) \subseteq P_{1}$ and $T_{2}\left(I_{2}\right) \subseteq P_{2}$, i.e.
$$
h_{\mathscr{D}, T}(u, v)=\frac{1}{\left|P_{1}\right|\left|P_{2}\right|} \iint_{P_{1} \times P_{2}} h(x, y) d x d y
$$
for $(u, v) \in I_{1} \times I_{2}$. This means that $h_{\mathscr{D}, T}$ is a step function with steps given by "geometric" and not just measurable rectangles, which will be helpful in the proof of Theorem A. 2 below. On the other hand, $h_{\mathscr{D}, T}$ approximates $h_{T}$ just as well as $h_{\mathscr{D}}$ approximated $h$.

Lemma A.5. If the measure-preserving transformations $T_{1}$ and $T_{2}$ are one-to-one outside a set of measure zero then
$$
\begin{equation*}
\left\|h_{T}-f_{T}\right\|_{\square}=\|h-f\|_{\square} . \tag{A.19}
\end{equation*}
$$

Proof. By the definition (A.18), for any measurable sets $A_{1}, A_{2} \subseteq[0,1]$,
$$
\iint_{A_{1} \times A_{2}}\left(h_{T}-f_{T}\right) d u d v=\iint_{A_{1} \times A_{2}}\left(h\left(T_{1}(u), T_{2}(v)\right)-f\left(T_{1}(u), T_{2}(v)\right)\right) d u d v .
$$
Since the map $T_{1}$ is one-to-one outside a set of measure zero, the sets $\left\{u \in A_{1}\right\}$ and $\left\{T_{1}(u) \in T_{1}\left(A_{1}\right)\right\}$ differ by a set of measure zero and in the above integral we can replace $A_{1}$ by $T_{1}^{-1}\left(T_{1}\left(A_{1}\right)\right)$ and, similarly, $A_{2}$ by $T_{2}^{-1}\left(T_{2}\left(A_{2}\right)\right)$. Then, making the change of variables, we get
$$
\iint_{A_{1} \times A_{2}}\left(h_{T}-f_{T}\right) d u d v=\iint_{T_{1}\left(A_{1}\right) \times T_{2}\left(A_{2}\right)}(h(u, v)-f(u, v)) d u d v .
$$
By the definition (A.13), this implies $\left\|h_{T}-f_{T}\right\|_{\square} \leq\|h-f\|_{\square}$. To obtain the opposite inequality in Eq. (A.19), we start with the sets $T_{1}^{-1}\left(A_{1}\right)$ and $T_{2}^{-1}\left(A_{2}\right)$ to get
$$
\iint_{T_{1}^{-1}\left(A_{1}\right) \times T_{2}^{-1}\left(A_{2}\right)}\left(h_{T}-f_{T}\right) d u d v=\iint_{A_{1} \times A_{2}}(h(u, v)-f(u, v)) d u d v .
$$
By the definition (A.13), this implies $\left\|h_{T}-f_{T}\right\|_{\square} \geq\|h-f\|_{\square}$. \(\square\)

On first reading, one can assume that functions $\sigma, \sigma_{N}$ in the proof below take values in $\{0,1\}$, in which case we only need to consider $k=1$.

Proof (Theorem A.2). First, consider a function $\sigma:[0,1]^{2} \rightarrow[0,1]$. Using the regularity Lemma A.2, for each $m \geq 1$ and each $k \leq m$, let us find a finite product $\sigma$-algebra $\mathscr{D}_{m k}$ such that
$$
\left\|\sigma^{k}-\left(\sigma^{k}\right)_{\mathscr{D}_{m k}}\right\|_{\square} \leq \frac{1}{2 m},
$$
where $\sigma^{k}$ is the $k$ th power of $\sigma$. For each $m \geq 1$, let $\mathscr{D}_{m}=\vee_{n \leq m} \vee_{k \leq n} \mathscr{D}_{n k}$. This definition implies that
$$
\begin{equation*}
\mathscr{D}_{1} \subseteq \mathscr{D}_{2} \subseteq \ldots \subseteq \mathscr{D}_{m} \subseteq \ldots \tag{A.20}
\end{equation*}
$$
and, since $\mathscr{D}_{m}$ is a refinement of $\mathscr{D}_{m k}$ for $k \leq m$, Lemma A. 3 implies that
$$
\left\|\sigma^{k}-\left(\sigma^{k}\right)_{\mathscr{D}_{m}}\right\|_{\square} \leq \frac{1}{m} \text { for } k \leq m .
$$
Finally, for each $m \geq 1$, let us utilize Lemma A. 4 and find a pair of measurepreserving transformations $T_{m}=\left(T_{m 1}, T_{m 2}\right)$ that transfer $\mathscr{D}_{m}$ into a finite product $\sigma$ algebra $\mathscr{F}_{m}$ generated by some partitions into intervals $\mathscr{I}_{1}^{m}$ and $\mathscr{J}_{2}^{m}$. By Eq. (A.20), partitions generating $\left(\mathscr{D}_{m}\right)$ are being refined as $m$ increases and when we define $\left(T_{m}\right)$ that transfer sets in these partitions into intervals we can define $\left(T_{m}\right)$ recursively in a way that preserves the inclusion relation. In other words, if $\mathscr{D}_{m}$ is generated by the partitions $\mathscr{P}_{1}^{m}$ and $\mathscr{P}_{2}^{m}$ and if an element, say $P \in \mathscr{P}_{1}^{m}$, is broken into a disjoint union of sets at the next step $m+1$,
$$
P=P_{1} \cup \ldots \cup P_{r} \text { for some } P_{1}, \ldots, P_{r} \in \mathscr{P}_{1}^{m+1},
$$
then, if $P$ is transferred into an interval $I$ by the transformation $T_{m 1}, T_{m 1}(I) \subseteq P$, then $P_{1}, \ldots, P_{r}$ are transferred into some intervals $I_{1}, \ldots, I_{r}$ by the transformation $T_{(m+1) 1}$ such that $I$ is the disjoint union of $I_{1}, \ldots, I_{r}$. The inclusion structure of the partitions generating Eq. (A.20) should be preserved after we transfer them into intervals. In particular,
$$
\begin{equation*}
\mathscr{F}_{1} \subseteq \mathscr{F}_{2} \subseteq \ldots \subseteq \mathscr{F}_{m} \subseteq \ldots \tag{A.21}
\end{equation*}
$$
Let us recall that each function $\left(\sigma^{k}\right)_{\mathscr{D}_{m}, T_{m}}$ is now measurable with respect to $\mathscr{F}_{m}$ and, by Eq. (A.19), we will have
$$
\left\|\left(\sigma^{k}\right)_{T_{m}}-\left(\sigma^{k}\right)_{\mathscr{D}_{m}, T_{m}}\right\|_{\square} \leq \frac{1}{m} \text { for } k \leq m .
$$
Notice that, for each $k \geq 1$, the sequence $\left(\left(\sigma^{k}\right)_{\mathscr{D}_{m}}, \mathscr{D}_{m}\right)_{m \geq 1}$ is a martingale and, since the transformations $\left(T_{m}\right)$ preserve the inclusion structure and the measure of the elements of the partitions, the sequence $\left(\left(\sigma^{k}\right)_{\mathscr{D}_{m}, T_{m}}, \mathscr{F}_{m}\right)_{m \geq 1}$ is also a martingale. To simplify the notation, let us now denote
$$
\begin{equation*}
\sigma_{m k}=\left(\sigma^{k}\right)_{\mathscr{D}_{m}, T_{m}} . \tag{A.22}
\end{equation*}
$$

To summarize, given a function $\sigma:[0,1]^{2} \rightarrow[0,1]$, we constructed a sequence of pairs of measure-preserving transformations $\left(T_{m}\right)$, a sequence $\left(\mathscr{F}_{m}\right)$ of finite product $\sigma$-algebras generated by partitions into intervals and, for each $k \geq 1$, a martingale sequence $\left(\sigma_{m k}, \mathscr{F}_{m}\right)_{m \geq 1}$ such that
$$
\begin{equation*}
\left\|\left(\sigma^{k}\right)_{T_{m}}-\sigma_{m k}\right\|_{\square} \leq \frac{1}{m} \text { for } k \leq m . \tag{A.23}
\end{equation*}
$$
In particular, this implies that
$$
\begin{equation*}
\inf _{T} \sum_{1 \leq k \leq m} 2^{-k}\left\|\left(\sigma^{k}\right)_{T}-\sigma_{m k}\right\|_{\square} \leq \frac{1}{m} . \tag{A.24}
\end{equation*}
$$
Another important feature of the sequence $\left(\sigma_{m k}\right)$ is that, for any fixed $m$ and any $u, v \in[0,1]$, the sequence $\sigma_{m k}(u, v)$ for $k \geq 1$ is a sequence of moments of some probability distribution on [0, 1]. This is because for any $(u, v) \in P_{1} \times P_{2}$ in some measurable rectangle in $\mathscr{D}_{m}$,
$$
\begin{equation*}
\left(\sigma^{k}\right)_{\mathscr{D}_{m}}(u, v)=\frac{1}{\left|P_{1}\right|\left|P_{2}\right|} \iint_{P_{1} \times P_{2}} \sigma^{k}(x, y) d x d y \tag{A.25}
\end{equation*}
$$
is the sequence of moments of $\sigma$ viewed as a random variable on $P_{1} \times P_{2}$ with the uniform distribution, and $\sigma_{m k}$ are obtained from $\left(\sigma^{k}\right)_{\mathscr{D}_{m}}$ for all $k \geq 1$ by the same change of variables (A.22). Let us observe a simple fact that will be used below that, if for each $N \geq 1,\left(\mu_{k}^{N}\right)_{k \geq 0}$ is a sequence of moments of some probability distribution on $[0,1]$ and it converges to $\left(\mu_{k}\right)_{k \geq 0}$ as $N \rightarrow \infty$ then, by the selection theorem, the limiting sequence is also a sequence of moments of some probability distribution on $[0,1]$. Finally, we come to the main argument. Given a function $\sigma_{N}:[0,1]^{3} \rightarrow[0,1]$, for each fixed $w \in[0,1]$, we can think of $\sigma_{N}(w, \cdot, \cdot)$ as a function on $[0,1]^{2}$ and, as above, find a sequence of functions $\sigma_{N, m k}(w, \cdot, \cdot)$ such that
$$
\begin{equation*}
\inf _{T} \sum_{1 \leq k \leq m} 2^{-k}\left\|\sigma_{N, T}^{k}(w, \cdot, \cdot)-\sigma_{N, m k}(w, \cdot, \cdot)\right\|_{\square} \leq \frac{1}{m} . \tag{A.26}
\end{equation*}
$$
Of course, the sequence $\left(\mathscr{F}_{N, m}(w)\right)$ of corresponding finite product $\sigma$-algebras will now depend on $w$ but, otherwise, $\left(\sigma_{N, m k}(w, \cdot, \cdot)\right)$ will satisfy the same properties as $\left(\sigma_{m k}\right)$ for each $N \geq 1$ and all $w \in[0,1]$. (Remark: There is a minor issue here of whether the functions $\sigma_{N, m k}$ are jointly measurable. However, this issue can be avoided if we first approximate $\sigma_{N}$ arbitrarily well in the $L^{2}$-norm by a step function on $[0,1]^{3}$ and then apply the above construction to this discretized approximation.) Even though the sequence $\left(\mathscr{F}_{N, m}(w)\right)$ depends on $w$, the size of each $\sigma$-algebra $\mathscr{F}_{N, m}(w)$, in the sense of the definition (A.15), is bounded by a function of $m$ only, which was the key point of the regularity Lemma A.2. Therefore, the $\sigma$-algebra $\mathscr{F}_{N, m}(w)$ can be described by a finite collection of random variables (functions of $w)$ that encode the number of intervals in the partitions $\mathscr{I}_{1}, \mathscr{I}_{2}$ generating this finite product $\sigma$-algebra and the Lebesgue measures of all these intervals. The functions $\sigma_{N, m k}(w, \cdot, \cdot)$ can be similarly described by random variables given by their values on the rectangles that generate $\mathscr{F}_{N, m}(w)$. We can find a subsequence $\left(N_{j}\right)$ along
which all these random variables, for all $k, m \geq 1$, converge almost surely and, since for each $m \geq 1$ the number of intervals in the partitions stays bounded, the limiting random variables can be used in a natural way to define a sequence of finite product $\sigma$-algebras $\left(\mathscr{F}_{m}(w)\right)$ and functions $\left(\sigma_{m k}(w, \cdot, \cdot)\right)$. It is clear from this construction that, for all $m, k \geq 1$,
$$
\lim _{j \rightarrow \infty}\left\|\sigma_{N_{j}, m k}(w, \cdot, \cdot)-\sigma_{m k}(w, \cdot, \cdot)\right\|_{\square}=0
$$
almost surely (in fact, here we could use a stronger $L^{2}$-norm) and Eq. (A.26) implies that
$$
\begin{equation*}
\limsup _{j \rightarrow \infty} \inf _{T} \sum_{1 \leq k \leq m} 2^{-k}\left\|\sigma_{N_{j}, T}^{k}(w, \cdot, \cdot)-\sigma_{m k}(w, \cdot, \cdot)\right\|_{\square} \leq \frac{1}{m} \tag{A.27}
\end{equation*}
$$
almost surely. It is also clear from the construction that the limiting sequence $\sigma_{m k}$ will satisfy the same properties as $\sigma_{N, m k}$ for almost all $w$. First of all, for each $k \geq 1$, the sequence
$$
\left(\sigma_{m k}(w, \cdot, \cdot), \mathscr{F}_{m}(w)\right)_{m \geq 1}
$$
is again a martingale, since, in the limit, a value of $\sigma_{m k}(w, \cdot, \cdot)$ on any rectangle in the $\sigma$-algebra $\mathscr{F}_{m}(w)$ will still be obtained by averaging the values of $\sigma_{(m+1) k}(w, \cdot, \cdot)$ over sub-rectangles from the $\sigma$-algebra $\mathscr{F}_{m+1}(w)$. Moreover, for each $m \geq 1$ and almost all $w, u, v \in[0,1]$, the sequence $\left(\sigma_{m k}(w, u, v)\right)_{k \geq 1}$ is a sequence of moments of a probability distribution on [0, 1], since such sequences are closed under taking limits, as we mentioned above. By the martingale convergence theorem, for all such $w$, the limits
$$
\begin{equation*}
\sigma^{(k)}(w, \cdot, \cdot)=\lim _{m \rightarrow \infty} \sigma_{m k}(w, \cdot, \cdot) \tag{A.28}
\end{equation*}
$$
exist almost surely and in $L^{2}\left([0,1]^{2}, d u d v\right)$ for all $k \geq 1$ and, therefore,
$$
\lim _{m \rightarrow \infty} \sum_{1 \leq k \leq m} 2^{-k}\left\|\sigma_{m k}(w, \cdot, \cdot)-\sigma^{(k)}(w, \cdot, \cdot)\right\|_{\square}=0 .
$$
Combining with Eq. (A.27), we obtain that
$$
\begin{equation*}
\liminf _{j \rightarrow \infty} \sum_{k \geq 1} 2^{-k}\left\|\sigma_{N_{j}, T}^{k}(w, \cdot, \cdot)-\sigma^{(k)}(w, \cdot, \cdot)\right\|_{\square}=0 . \tag{A.29}
\end{equation*}
$$
This holds almost surely and, hence, on average over $w$. Finally, by Eq. (A.28), for almost all $(w, u, v)$, the sequence $\left(\sigma^{(k)}(w, u, v)\right)_{k \geq 1}$ is again a sequence of moments of a probability distribution on [0, 1], and we can redefine these limits on the set of measure zero to have this property for all $(w, u, v)$. This precisely means that there exists a function $\sigma:[0,1]^{4} \rightarrow[0,1]$ such that Eq. (A.4) holds, which finishes the proof. (Remark: Again, there is a minor issue of measurability of the function $\sigma$ on $[0,1]^{4}$. First of all, all moments $\sigma^{(k)}$ are measurable on $[0,1]^{3}$ as the limits of measurable functions, and there is a standard way to approximate a distribution
on [0, 1] and its quantile in terms of finitely many moments at a time (see, e.g., Hausdorff moment problem in Sect. 7.3 in [24]). It is easy to check that, using such approximation procedure, one can define $\sigma$ in terms of the sequence $\sigma^{(k)}$ in a measurable way.) \(\square\)

\section*{Bibliography}

\section*{Notes and Comments}

Chapter 1. As we mentioned in the preface, the Sherrington-Kirkpatrick model was introduced by Sherrington and Kirkpatrick [58] in 1975 and the formula for the free energy was invented in a celebrated work of Parisi [51,52].

The concentration (self-averaging) of the free energy type functionals in Theorem 1.2 is just one example of a general Gaussian concentration phenomenon (see, e.g., [33]). The concentration of the free energy in the SK model given in Eq. (1.42) was first observed by Pastur and Shcherbina in [55]. Guerra and Toninelli [26] proved the existence of the limit of the free energy in the Sherrington-Kirkpatrick model in Theorem 1.1. Aizenman et al. [2] invented the scheme leading to the representation (1.58) in Sect. 1.3. The proof of Theorem 1.3 is from Panchenko [48], but it was shown to me earlier by Talagrand. The Aldous-Hoover representation in Sect. 1.4 was proved by Aldous [3] and Hoover [29] (see also [4,30]). A very nice modern overview of the topic of exchangeability can be found in Austin [7], and the proof of the Aldous-Hoover representation for weakly exchangeable arrays in Sect. 1.4 essentially follows [7]. Dovbysh and Sudakov [22] proved the representation result for Gram-de Finetti arrays that appears in Sect. 1.5 and another proof can be found in Panchenko [44], where some of the ideas are taken from Hestir [28]. The short and elegant proof we give here was discovered by Tim Austin in [8]. The relevance of these representation results in the analysis of the Sherrington-Kirkpatrick model was first brought to light by Arguin and Aizenman [5].

Chapter 2. The Ruelle probability cascades were introduced by Ruelle in [56] and, as the title of [56] suggests, their definition was motivated by Derrida's random energy model (REM) [16, 17] and the generalized random energy model (GREM) [18, 19], which are two simplified mean-field models of spin glasses. As we mentioned in the preface, the random measures in Sect. 2.2 describe to the asymptotic Gibbs measures of the REM (this is explained very well in Sect. 1.2 in [62]) and the random measures in Sect. 2.3 (the Ruelle probability cascades) describe to the asymptotic Gibbs measures of the GREM, which was rigorously proved by Bovier
and Kurkova [11]. An overview of the Poisson processes in Sect. 2.1 follows the classical text by Kingman [32]. Theorem 2.6, which plays a key role in the proof of all the invariance properties in this chapter, as well as Theorem 2.12, was proved in the seminal work of Bolthausen and Sznitman [10]. Talagrand [62] first discovered the identities (2.39), which express the Ghirlanda-Guerra identities in the setting of the Poisson-Dirichlet processes. Following a similar idea, the Ghirlanda-Guerra identities in the setting of the Ruelle probability cascades were proved by Bovier and Kurkova [11]. The current approach to both results in Theorems 2.8 and 2.10 is due to Talagrand [66]. The material in Sect. 2.4-the result in Theorem 2.13 that the Ghirlanda-Guerra identities and ultrametricity together uniquely determine the distribution of the overlap array-was well known following the proof of the Ghirlanda-Guerra identities in [25] and can be found, for example, in Baffioni and Rosati [9], Bovier and Kurkova [11], or Talagrand [66]. Theorem 2.15 is from Panchenko [43]. The fact that the Ghirlanda-Guerra identities imply ultrametricity of the overlaps, Theorem 2.14, was proved in Panchenko [50]. A partial result, which jump-started most of the research in this direction, was proved in a paper of Arguin and Aizenman [5], where, instead of the Ghirlanda-Guerra identities, the authors used the stochastic stability property discovered by Aizenman and Contucci [1]. Several other partial results, based on the Ghirlanda-Guerra identities, can be found in Panchenko [43, 47], Parisi and Talagrand [54] and Talagrand [65].

Chapter 3. The Parisi formula in Theorem 3.1 was first proved in the setting of the mixed even $p$-spin models in the famous work of Talagrand [64], following the breakthrough invention of the replica symmetry breaking interpolation by Guerra in [27]. The proof of the general case presented in Chap. 3, which also covers the case of odd $p$-spin interactions, follows the argument in Panchenko [48]; however, besides the main result in [50], all other ideas of the proof were well known to many people; see, e.g., Arguin and Chatterjee [6]. Ghirlanda and Guerra [25] proved the fundamental identities described in Sect. 3.2. Even though we do not use it here, a related property, called the stochastic stability, was discovered by Aizenman and Contucci around the same time in [1] and played an important role in the development of the area, for example, in the work of Arguin and Aizenman [5] that we mentioned above. Various proofs of the stochastic stability can be found in Contucci and Giardina [14] and Talagrand [65]. A stability property which unifies the Ghirlanda-Guerra identities and Aizenman-Contucci stochastic stability was proved in Panchenko [49] and, in some sense, it is an analogue of the Bolthausen-Sznitman invariance property (2.84) in the setting of the Ruelle probability cascades. The positivity principle, which appears in Theorems 2.16 under the exact Ghirlanda-Guerra identities and in Theorem 3.4 under the approximate Ghirlanda-Guerra identities, was originally proved by Talagrand in [62]. The current proof is new and much simplified, and it was also pointed out to me by Talagrand. As we mentioned above, the replica symmetry breaking interpolation in Sect. 3.4 was first invented by Guerra in [27], but the original proof did not utilize the Ruelle probability cascades. The general idea of the current proof in terms of the Ruelle probability cascades, which allows to simplify the computations, appears in Aizenman et al. [2]. The role of the positivity principle in the Guerra replica
symmetry breaking interpolation, in the case when odd $p$-spin terms are present, was observed by Talagrand in [60], and the presentation here follows Panchenko [41]. We already mentioned that the cavity computation scheme in Sect. 3.5 was discovered by Aizenman, Sims, and Starr in [2]. The differentiability of the Parisi formula in Theorem 3.7 was proved by Talagrand in [61, 63], and the proof we give here is a simplification of the argument in Panchenko [42]. Strong version of the Ghirlanda-Guerra identities for the mixed $p$-spin models in Theorem 3.8 is from Panchenko [45]. Arguin and Chatterjee [6] proved a similar strong version of the Aizenman-Contucci stochastic stability. An application of the strong version of the Ghirlanda-Guerra identities to the chaos problem can be found in Chen and Panchenko [13]. Carmona and Hu [12] proved universality in the disorder result in Sect. 3.8, generalizing an earlier result of Talagrand [59] in the case of the Bernoulli disorder.

Chapter 4. This chapter covers about half of the material in Panchenko [46]. The other half, which concerns diluted models, is not considered here and is the main motivation to study the asymptotic distributions of all spins. In [46] one can also find the details of how the generalized Parisi ansatz is related to the computation of the free energy in some family of diluted models.

Appendix. The proof of the Aldous-Hoover representation for exchangeable arrays presented in Sect. A. 1 follows the ideas of Lovász and Szegedy [34, 35, 36] in the framework of limits of dense graph sequences. A connection between the Aldous-Hoover representation and the Lovász-Szegedy representation was first explained by Diaconis and Janson in [21].

\section*{References}
\begin{itemize}
\item[1.] Aizenman, M., Contucci, P.: On the stability of the quenched state in mean-field spin-glass models. J. Statist. Phys. 92(5-6), 765-783 (1998)
\item[2.] Aizenman, M., Sims, R., Starr, S.L.: An extended variational principle for the SK spin-glass model. Phys. Rev. B 68, 214403 (2003)
\item[3.] Aldous, D.: Representations for partially exchangeable arrays of random variables. J. Multivariate Anal. 11(4), 581-598 (1981)
\item[4.] Aldous, D.: Exchangeability and related topics. École d'été Probabilités de Saint-Flour, XIII-1983, Lecture Notes in Math., vol. 1117, pp. 1-198. Springer, Berlin (1985)
\item[5.] Arguin, L.-P., Aizenman, M.: On the structure of quasi-stationary competing particles systems. Ann. Probab. 37(3), 1080-1113 (2009)
\item[6.] Arguin, L.-P., Chatterjee, S.: Random overlap structures: properties and applications to spin glasses. Probab. Theory Related Fields (2012) doi: 10.1007/s00440-012-0431-6
\item[7.] Austin, T.: On exchangeable random variables and the statistics of large graphs and hypergraphs. Probab. Surv. 5, 80-145 (2008)
\item[8.] Austin, T.: Exchangeable random measures. Preprint (2013)
\item[9.] Baffioni, F., Rosati, F.: Some exact results on the ultrametric overlap distribution in mean field spin glass models. Eur. Phys. J. B 17, 439-447 (2000)
\item[10.] Bolthausen, E., Sznitman, A.-S.: On Ruelle's probability cascades and an abstract cavity method. Comm. Math. Phys. 197(2), 247-276 (1998)
\item[11.] Bovier, A., Kurkova, I.: Derrida's generalized random energy models I. Models with finitely many hierarchies. Ann. Inst. H. Poincaré Probab. Statist. 40(4), 439-480 (2004)
\end{itemize}
\begin{itemize}
\item[12.] Carmona, P., Hu, Y.: Universality in Sherrington-Kirkpatrick's spin glass model. Ann. Inst. H. Poincaré Probab. Statist. 42(2), 215-222 (2006)
\item[13.] Chen, W.-K., Panchenko, D.: An approach to chaos in some mixed p-spin models. Probab. Theory Related Fields (2012) doi: 10.1007/s00440-012-0460-1
\item[14.] Contucci, P., Giardina, C.: Spin-glass stochastic stability: a rigorous proof. Ann. Henri Poincaré 6(5), 915-923 (2005)
\item[15.] de Dominicis, C., Hilhorst, H.: Random (free) energies in spin glasses. J. Phys. Lett. 46, L909-L914 (1985)
\item[16.] Derrida, B.: Random-energy model: limit of a family of disordered models. Phys. Rev. Lett. 45(2), 79-82 (1980)
\item[17.] Derrida, B.: Random-energy model: an exactly solvable model of disordered systems. Phys. Rev. B (3) 24(5), 2613-2626 (1981)
\item[18.] Derrida, B.: A generalization of the random energy model that includes correlations between the energies. J. Phys. Lett. 46, 401-407 (1985)
\item[19.] Derrida, B., Gardner, E.: Solution of the generalised random energy model. J. Phys. C 19, 2253-2274 (1986)
\item[20.] Derrida, B., Toulouse, G.: Sample to sample fluctuations in the random energy model. J. Phys. Lett. 46, L223-L228 (1985)
\item[21.] Diaconis, P., Janson, S.: Graph limits and exchangeable random graphs. Rend. Mat. Appl. (7) 28(1), 33-61 (2008)
\item[22.] Dovbysh, L.N., Sudakov, V.N.: Gram-de Finetti matrices. Zap. Nauchn. Sem. Leningrad. Otdel. Mat. Inst. Steklov. 119, 77-86 (1982)
\item[23.] Dudley, R.M.: Real analysis and probability. In: Cambridge Studies in Advanced Mathematics, vol. 74. Cambridge University Press, Cambridge (2002)
\item[24.] Feller, W.: An Introduction to Probability Theory and Its Applications, vol. II. Wiley, New York (1966)
\item[25.] Ghirlanda, S., Guerra, F.: General properties of overlap probability distributions in disordered spin systems. Towards Parisi ultrametricity. J. Phys. A 31(46), 9149-9155 (1998)
\item[26.] Guerra, F., Toninelli, F.L.: The thermodynamic limit in mean field spin glass models. Comm. Math. Phys. 230(1), 71-79 (2002)
\item[27.] Guerra, F.: Broken replica symmetry bounds in the mean field spin glass model. Comm. Math. Phys. 233(1), 1-12 (2003)
\item[28.] Hestir, K.: A representation theorem applied to weakly exchangeable nonnegative definite arrays. J. Math. Anal. Appl. 142(2), 390-402 (1989)
\item[29.] Hoover, D.N.: Relations on probability spaces. Preprint (1979)
\item[30.] Hoover, D.N.: Row-column exchangeability and a generalized model for probability. In: Exchangeability in Probability and Statistics (Rome, 1981), pp. 281-291, North-Holland, Amsterdam (1982)
\item[31.] Kallenberg, O.: Foundations of Modern Probability, Probability and Its Applications. Springer, New York (1997)
\item[32.] Kingman, J.F.C.: Poisson Processes. Oxford University Press, New York (1993)
\item[33.] Ledoux, M.: The concentration of measure phenomenon. In: Mathematical Surveys and Monographs, vol. 89. American Mathematical Society, Providence (2001)
\item[34.] Lovász, L., Szegedy, B.: Limits of dense graph sequences. J. Combin. Theory Ser. B 96(6), 933-957 (2006)
\item[35.] Lovász, L., Szegedy, B.: Szemerédi's lemma for the analyst. Geom. Funct. Anal. 17(1), 252-270 (2007)
\item[36.] Lovász, L., Szegedy, B.: Limits of compact decorated graphs. arXiv:1010.5155 (2010)
\item[37.] Mézard, M., Parisi, G., Sourlas, N., Toulouse, G., Virasoro, M.A.: On the nature of the spinglass phase. Phys. Rev. Lett. 52, 1156 (1984)
\item[38.] Mézard, M., Parisi, G., Sourlas, N., Toulouse, G., Virasoro, M.A.: Replica symmetry breaking and the nature of the spin-glass phase. J. de Physique 45, 843 (1984)
\item[39.] Mézard, M., Parisi, G., Virasoro, M.: Random free energies in spin glasses. J. Phys. Lett. 46, L217-L222 (1985)
\end{itemize}
\begin{itemize}
\item[40.] Mézard, M., Parisi, G., Virasoro, M.A.: Spin glass theory and beyond. In: World Scientific Lecture Notes in Physics, vol. 9. World Scientific, Teaneck (1987)
\item[41.] Panchenko, D.: A note on Talagrand's positivity principle. Electron. Comm. Probab. 12, 401-410 (2007)
\item[42.] Panchenko, D.: On differentiability of the Parisi formula. Elect. Comm. in Probab. 13, 241-247 (2008)
\item[43.] Panchenko, D.: A connection between Ghirlanda-Guerra identities and ultrametricity. Ann. Probab. 38(1), 327-347 (2010)
\item[44.] Panchenko, D.: On the Dovbysh-Sudakov representation result. Electron. Comm. Probab. 15, 330-338 (2010)
\item[45.] Panchenko, D.: The Ghirlanda-Guerra identities for mixed $p$-spin model. C. R. Acad. Sci. Paris Ser. I 348, 189-192 (2010)
\item[46.] Panchenko, D.: Spin glass models from the point of view of spin distributions. To appear in Ann. of Probab. arXiv: 1005.2720 (2010)
\item[47.] Panchenko, D.: Ghirlanda-Guerra identities and ultrametricity: An elementary proof in the discrete case. C. R. Acad. Sci. Paris Ser. I 349, 813-816 (2011)
\item[48.] Panchenko, D.: The Parisi formula for mixed p-spin models. To appear in Ann. of Probab. arXiv:1112.4409 (2011)
\item[49.] Panchenko, D.: A unified stability property in spin glasses. Comm. Math. Phys. 313(3), 781-790 (2012)
\item[50.] Panchenko, D.: The Parisi ultrametricity conjecture. Ann. of Math. (2) 177(1), 383-393 (2013)
\item[51.] Parisi, G.: Infinite number of order parameters for spin-glasses. Phys. Rev. Lett. 43, 1754-1756 (1979)
\item[52.] Parisi, G.: A sequence of approximate solutions to the S-K model for spin glasses. J. Phys. A 13, L-115 (1980)
\item[53.] Parisi, G.: Order parameter for spin glasses. Phys. Rev. Lett. 50, 1946 (1983)
\item[54.] Parisi, G., Talagrand, M.: On the distribution of the overlaps at given disorder. C. R. Math. Acad. Sci. Paris 339(4), 303-306 (2004)
\item[55.] Pastur, L.A., Shcherbina, M.V.: Absence of self-averaging of the order parameter in the Sherrington-Kirkpatrick model. J. Statist. Phys. 62(1-2), 1-19 (1991)
\item[56.] Ruelle, D.: A mathematical reformulation of Derrida's REM and GREM. Comm. Math. Phys. 108(2), 225-239 (1987)
\item[57.] Schechter, M.: Principles of Functional Analysis. Academic, New York (1971)
\item[58.] Sherrington, D., Kirkpatrick, S.: Solvable model of a spin glass. Phys. Rev. Lett. 35, 1792-1796 (1975)
\item[59.] Talagrand, M.: Gaussian averages, Bernoulli averages, and Gibbs' measures. Random Struct. Algorithms 21(3-4), 197-204 (2002)
\item[60.] Talagrand, M.: On Guerra's broken replica-symmetry bound. C. R. Math. Acad. Sci. Paris 337(7), 477-480 (2003)
\item[61.] Talagrand, M.: On the meaning of Parisi's functional order parameter. C. R. Math. Acad. Sci. Paris 337(9), 625-628 (2003)
\item[62.] Talagrand, M.: Spin Glasses: A Challenge for Mathematicians. Ergebnisse der Mathematik und ihrer Grenzgebiete 3. Folge A Series of Modern Surveys in Mathematics, vol. 43. Springer (2003)
\item[63.] Talagrand, M.: Parisi measures. J. Funct. Anal. 231(2), 269-286 (2006)
\item[64.] Talagrand, M.: The Parisi formula. Ann. Math. (2) 163(1), 221-263 (2006)
\item[65.] Talagrand, M.: Construction of pure states in mean-field models for spin glasses. Probab. Theory Relat. Fields 148(3-4), 601-643 (2010)
\item[66.] Talagrand, M.: Mean-Field Models for Spin Glasses. Ergebnisse der Mathematik und ihrer Grenzgebiete 3. Folge A Series of Modern Surveys in Mathematics, vol. 54, 55. Springer (2011)
\end{itemize}

\section*{Index}

A
Aizenman-Sims-Starr scheme, 15
Aizenman-Contucci stability, 150
Aizenman-Sims-Starr scheme, 82, 96
Aldous-Hoover representation, 22, 118
approximation, 18, 67, 129

B
Bolthausen-Sznitman invariance, 56
Bolthausen-Sznitman coalescent, 59
Bolthausen-Sznitman invariance, 43

C
cavity computation, 16, 123, 127
continuity, 18, 63
cut norm, 140

D
de Finetti theorem, 23
disorder, 114
Dovbysh-Sudakov representation, 21, 28, 67, 101

E
Exchangeability, 22, 23
weak, 22, 28

F
free energy, 3, 5, 81
functional order parameter, 56, 80

G
Gaussian
concentration, 11, 19, 127
integration by parts, 6, 45, 54, 92, 97
interpolation, 9, 11, 91, 96

Ghirlanda-Guerra identities, 46, 56, 85, 101
strong version, 108
Gibbs measure, 4
asymptotic, 21, 119
Gram-de Finetti array, 28, 101
Guerra's RSB bound, 91
Guerra-Toninelli theorem, 9

H
Hamiltonian
$p$-spin model, 5, 79
SK model, 2

I
invariance, 69, 126

L
Lovász-Szegedy theorem, 140
M
mean-field models, 118
multi-overlap, 119
O
overlap, 2, 44, 54
P
Parisi formula, 81
Parisi functional, 80
perturbation, 83, 92, 94, 121
Poisson process, 34, 36
existence, 36
mapping, 34, 41, 60
marking, 35, 41
mean measure, 34
superposition, 35, 61
Poisson-Dirichlet process, 40

R
random measure, 21, 28, 63
reconstruction, 30
Regularity Lemma, 141
replicas, 17
Ruelle probability cascades, 53, 81, 82, 91, 102, 125, 130

S
superadditivity, 10
Fekete's lemma, 11
symmetry between sites, 117

T
Talagrand's identities, 47
Talagrand's positivity principle, 65, 89, 93
thermodynamic limit, 2
transition function, 35, 131

U
Ultrametricity, 63
ultrametric inequality, 53
universality, 113
