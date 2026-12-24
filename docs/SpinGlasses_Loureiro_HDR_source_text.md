\section*{DE L'UNIVERSITÉ PSL}

\section*{Présentée à l'École normale supérieure}

\section*{Statistical Physics of two-layer neural networks: from kernels to feature learning}

Présentation des travaux par

\section*{Bruno LOUREIRO}

Le 16 Septembre 2025

\section*{Discipline \\ Informatique}

\section*{Composition du jury :}

\section*{Gérard BEN AROUS \\ Professeur, NYU}

Rapporteur

\section*{Jamal NAJIM}

Directeur de Recherche, CNRS
Rapporteur

\section*{Nathan SREBRO}

\section*{Professeur, TTIC}

Rapporteur

\section*{Francis BACH}

\section*{Directeur de Recherche, INRIA}

Examinateur

\section*{Julie DELON}

\section*{Professeure, ENS Paris}

Examinatrice

\section*{Rémi GRIBONVAL}

Directeur de Recherche, INRIA
Examinateur

\section*{Julia KEMPE}

Professeure, NYU \& META
Examinatrice

\section*{Marc MÉZARD}

Professeur, Bocconi U
Examinateur

\section*{Gabriel PEYRÉ}

Directeur de Recherche, CNRS
Examinateur

Everybody knows that it's so hard to dig and get to the root.

Caetano Veloso in Maria Bethânia.

\section*{Acknowledgments}

First and foremost, I wish to express my gratitude to my collaborators. Science is, above all, a collective endeavour, and what I value most in this profession is the opportunity to engage with colleagues. The intellectually stimulating exchanges, the chance both to challenge and to be challenged by talented minds on a daily basis, the sense of belonging to a scholarly community, and the satisfaction that comes with finally grasping an idea after hours, days, or even months of persistent thought, are all but privileges. They are, without question, a major source of motivation.

I am deeply indebted to Florent Krzakala and Lenka Zdeborová, from whom I learned much about our craft, statistical physics and mushrooms. I am also grateful to Hugo Cui, Ludovic Stephan, Cédric Gerbelot, Yue Lu, Marc Mézard, Sebastian Goldt, Federica Gerace, Antoine Maillard, Gabriele Sicuro, Marylou Gabrié, Theodor Misiakiewicz, Rodrigo Veiga, Francesca Mignacco, Zhou Fan, Elisabetta Cornacchia, Yatin Dandi, Luca Pesce, Luca Arnaboldi, Lucas Clarté, Matteo Vilucchio, Daniil Dmitriev, Emanuele Troiani, and Benjamin Aubin. Thank you for the richness of our exchanges; I hope you found the process of uncovering the results presented here as rewarding as I did.

Secondly, I thank my colleagues at the Centre for Data Science at ENS, who make this an intellectually stimulating, supportive, and enjoyable place to work. I am grateful to Gabriel Peyré, our director and indefatigable VP of all matters; Olivier Cappé, for his HDR encouragement and halloumi connaisseur advice; Kimia Nadjahi, office mate and Persian cuisine adviser; Giulio Biroli and Marylou Gabrié, companions in food and physics; Stéphane Mallat, for many enriching discussions; and Julie Delon, already a valued ally in eating out. I also thank my colleagues at the Département d'Informatique, and in particular Lise-Marie Bivard, whose guidance was invaluable in navigating French bureaucracy.

Thirdly, I am grateful to my group — Leonardo Defilippis, Arie Wortsman, Alexis Aymé, Clément Loup-Forest, and Luigi Fogliani - for their trust, hard work, and understanding during my absence while writing this manuscript.

Finally, I thank my family and friends, whose encouragement sustained me throughout this journey. Above all, I am profoundly grateful to my partner in life and academia, Lavinia Maddaluno, as well as to my mother, Marcia Loureiro, and my father, Hugo Vermandel. Without their unwavering support, none of this work would have been possible.

\section*{Contents}
Nomenclature ..... 9
Preface ..... 10
1 Introduction and overview ..... 17
1.1 Why Statistical Physics? ..... 17
1.2 The case for a typical-case analysis ..... 21
1.3 Preliminaries ..... 25
2 Network at initialisation ..... 33
2.1 Random features ridge regression ..... 34
2.2 The double descent phenomenon ..... 42
2.3 Scaling laws ..... 44
2.4 High-dimensional bottlenecks ..... 53
2.5 Beyond ridge: convex ERM ..... 55
2.6 Towards realistic data ..... 61
2.7 Going deeper ..... 65
3 Networks away from initialisation ..... 69
3.1 Learning features, one step at a time ..... 69
3.2 Weak learnability ..... 71
3.3 From weak recovery to generalisation ..... 77
3.4 Sharp asymptotics ..... 78
4 Fundamental limitations ..... 85
4.1 Approximate message passing ..... 85
4.2 Trivial, easy and hard subspaces ..... 88
4.3 The grand staircase ..... 93
4.4 Spectral methods ..... 95

\section*{Nomenclature}

\section*{Abbreviations}
(c)GET (conditional) Gaussian equivalence theorem
(C)SQ (Correlational) Statistical query
(S)GD (Stochastic) Gradient descent
(s)RF (Spiked) Random features

AMP Approximate message massing
Eq(s). equation(s)
ERM Empirical risk minimisation
GMIM Gaussian multi-index model
i.i.d. Independent and identically distributed

KRR Kernel ridge regression
ML Machine learning
p.s.d. Positive semi-definite

RFRR Random features ridge regression
RMT Random matrix theory

\section*{Symbols}
$1_{d}$ All-ones vector in dimension $d$
$\gamma_{d} \quad$ The $d$-dimensional standard normal probability density function.
$\mathbb{E}[\cdots]$ Expected value
$\mathbb{I}(A)$ Indicator function of a set $A$.
$\mathbb{R}^{d} \quad d$-dimensional Euclidean space
$\mathcal{N}(\mu, \Sigma)$ Multi-variate Gaussian distribution with mean $\mu$ and covariance $\Sigma$.
$\mathcal{S}_{r}^{+} \quad$ The cone of positive semi-definite symmetric matrices.
$\|A\|_{\mathrm{F}}$ The Fröbenius norm of a matrix.
$\|A\|_{\text {op }}$ The operator norm of a matrix.
$\|x\|_{p}$ The $\ell^{p}$ norm of a vector or a sequence.
$a \wedge b=\min (a, b)$ The minimum between $a, b \in \mathbb{R}$.
$I_{d} \quad d \times d$ identity matrix.
$L^{2}(\mu)$ The space of square integrable functions with respect to the measure $\mu$.
$\operatorname{Lip}_{d}(L)$ The space of L-Lipschitz functions over $\mathbb{R}^{d}$.

\section*{Preface}

The non-French-speaking readers of this manuscript will sympathise with my first thoughts upon discovering that I had to write a mémoire de recherche. Often used in its literary sense in other languages, the prospect of writing a mémoire about one's own research can sound daunting to the scientifically minded. Behind every paper there is a story, and although stories inhabit the same mental space as the ideas from which papers are made, they do not, understandably, belong to the same written space. Nevertheless, the idea of recording the research memories behind the research ideas discussed here grew irresistibly enticing. I do not expect, however, that all readers will be interested in these memories. If you are among them, I suggest skipping directly to the science in Chapter 1.

If I had to synthesise my research path thus far in a single word, this word would be interdisciplinary. Trained as a high-energy theoretical physicist during my undergraduate and master's studies, I joined the Theory of Condensed Matter (TCM) group at the University of Cambridge for my doctoral thesis in 2014. At the time, a mathematical duality connecting two very different fields of physics - gravity and quantum field theory - was beginning to make its way into condensed matter theory, with the promise that hard problems on one side could be mapped to more tractable problems on the other. My supervisor, Antonio Miguel García-García, was looking for a student with a high-energy background to engage with this programme, and that's how I crossed the street from the Department of Mathematics to the Cavendish Laboratory.

Continuous exposure to condensed matter research during my TCM years grew into an interest in statistical physics, and by the end of my PhD in 2018 I was determined to move into this field. Casually googling for "postdoctoral positions in statistical physics" led me to the webpage of Lenka Zdeborová, who was announcing a position at the crossroads of statistical physics and machine learning. My first day of work in my new postdoc position was at the Institut d'Études Scientifiques in Cargèse, where Lenka was organising, together with Florent Krzakala, a conference "Statistical Physics and Machine Learning back together". My main recollection of this conference is the overwhelming feeling of watching a full-day programme on topics I had barely heard of, but that I was supposed to work on in the weeks to follow.

I particularly remember being struck by how many problems fit within a single posterior distribution: Stochastic Block Model, planted PCA, $\mathbb{Z}_{2}$ synchronisation, Restricted Boltzmann Machine, Sherrington-Kirkpatrick model, Hopfield model, low-rank matrix factorisation, etc. - making me strongly appreciate the universality of the statistical physics approach. But as important as the science, it was on the beach of the institute that I first met some of my future collaborators, such as Marylou Gabrié, Sebastian Goldt and Marc Mézard, and some of my current colleagues at ENS, such as Giulio Biroli, Stéphane Mallat and Guilhem Semerjian.

IPhT years (2018-2020) - My first two years of postdoc, from 2018-2020, focused on studying non-convex inverse problems such as sparse PCA and phase retrieval. From a probabilistic perspective, families of inverse problems can be classified by their factor graphs, and the statistical physics approach provides tools to characterise the asymptotic properties of the associated free energy (or, equivalently, the mutual information). There are not many factor graphs for which these quantities can be explicitly computed. For this reason, Lenka and I were interested in studying the modularity of this approach: given two factor graphs for which the free energy is computable, can we compute the free energy of the composed factor graph? Recent results at the time suggested a positive answer [Man+17; FRS18; Gab+18], and what I was able to show is that these particular results follow from a general composability rule, where the free energy of a composite graph can be systematically obtained from the free energy of the individual factor graphs. This result was particularly relevant to the emerging field of using pre-trained deep networks as priors to solve hard inverse problems, also known as generative priors. Leveraging this result, we were able to show that random deep generative priors were computationally more favourable than classically employed compression schemes, such as sparse priors [Aub+19; Aub+20]. We presented our results at both the main conference and the first Deep Inverse workshop, a workshop at NeurIPS entirely dedicated to this problem.

The problem of composability of graphical models naturally led us to explore the same question for the quenched disorder. Indeed, one of the major drawbacks of the statistical physics approach is that it strongly relies on the randomness in the model, ${ }^{1}$ for instance in the form of a random graph in the context of constraint satisfaction problems, or a random data distribution in the context of learning. Understanding how to deal with more structured disorder without breaking mathematical tractability was, and still is, an important question in the field (c.f. this excellent review by Marc Mézard on the topic [Méz24]). Sebastian Goldt, who was also a postdoc in Lenka's group at the time, was exploring this question in the context of one-pass SGD. Together with Lenka, Marc and Florent, he introduced a random model for data generated from a latent space: the Hidden Manifold Model (HMM)

\footnotetext{
${ }^{1}$ Also known as the disorder in the statistical physics parlance.
}
[Gol+20]. I began working on a replica computation for this model during a one-month visit to the Kavli Institute of Theoretical Physics (KITP) for a programme on machine learning and physics, where I shared a kitchen with Sebastian and had many great discussions between cooking and dinner. ${ }^{2}$ Solving this problem led us to the notion of Gaussian universality: the idea that since data is only seen by these models through a low-dimensional projection, ${ }^{3}$ only lower order statistics matter in the asymptotic limit [Ger+20; Gol+22]. Exploring the extents and limitations of Gaussian universality permeated a lot of my subsequent research, which will be discussed in depth in Chapter 2.

EPFL years (2020-2022) - In September 2020, after enduring a long COVID lockdown in a small and damp Parisian apartment, Florent Krzakala proposed that I move with him to Lausanne and join the newly established Information, Learning \& Physics Laboratory at EPFL. I have fond memories of that first autumn in Lausanne, which I spent helping Florent set up the new lab - in particular choosing a coffee machine - and finishing some ongoing work I had started in Paris on the extent to which the asymptotic formulas we had derived capture the behaviour of learning curves for real data [Gol+22; Lou+21a]. The observation that sometimes the asymptotic formulas extended well beyond Gaussian data led me to think about universality, and the extent to which it holds as a function of the task. With Gabriele Sicuro, we had derived formulas for the Gaussian mixture model [Lou+21b], which became a playground to study the limitations of universality [Ger+24; Pes+23].

This was also the period when I first learned about the source \& capacity literature - or scaling laws, as they are referred to nowadays. At the time, there was an ongoing discussion between the groups of Matthieu Wyart at EPFL and Cengiz Pehlevan at Harvard about the rates of convergence of kernel methods they had derived in concurrent works [SGW20a; BCP20a]. Loucas-Pillaud Vivien, who was moving from Paris to EPFL after a PhD with Alessandro Rudi and Francis Bach, attended the seminars we jointly organised with Matthieu Wyart's group to present his work on this topic [PRB18]. As he introduced the classical results of Caponetto and De Vito on the optimal rates for kernel ridge regression [CD07], we realised (after some annoying notation translation) that these rates were faster than those in [SGW20a; BCP20a], apparently contradicting optimality. Florent and Lenka had just bought a pizza stone for their new Swiss barbecue grill, and I was experimenting with Neapolitan-style pizza recipes. So we made Loucas an irresistible invitation: all you can eat pizza in exchange for a summary of the kernel source \& capacity literature. Together with Hugo Cui, who had just started his PhD at EPFL, we came to understand that the puzzle was due to the fact that the Pehlevan and Wyart result held in a data-limited regime where the rates are effectively noiseless, and that there exists a crossover to the rates of Caponetto and

\footnotetext{
${ }^{2}$ Those who have been to the KITP will probably also have fond memories of the blackboards in the kitchen of the Munger residence.
${ }^{3}$ Also known as the local fields.
}

De Vito as the amount of data increases beyond a certain threshold related to the noise level in the problem [Cui+21]. We also found the existence of new rates and associated crossovers, such as to plateau regimes which are of interest to the neural scaling law literature [Kap+20; Bah+24; MRS22].

The year 2021 also marked the beginning of my co-supervision of students, starting with the first cohort of Master's students at IdePHICS, Luca Pesce and Alessandro Pacco, followed by Lucas Clarté and Luca Arnaboldi (it became something of a tradition that many students were named Luca). In the same year, we welcomed Rodrigo Veiga, then a PhD student at the University of São Paulo, for a one-year research visit to IdePHICS. At the time, I had not worked on (S)GD and regarded this as an important gap in my toolbox. In brainstorming with Florent about possible projects for Rodrigo, I proposed to revisit the high-dimensional analysis of two-layer neural networks pioneered by David Saad and Sara Solla in the 1990s [SS95c; SS95b; SS95a], with the aim of extending it to the infinite-width limit and, in particular, bridging it with recent advances on the mean-field limit [CB18; MMN18; SS20; RV22]. Together with Ludovic Stéphan, who joined IdePHICS also as a postdoc later in 2021, we showed that the ODE description in terms of summary statistics could be derived in different complementary regimes, with the only structural difference in the equations being a single term proportional to the ratio between the learning rate and the network width [Vei+22]. This additional term, stemming from the variance of the SGD noise at finite learning rates, accounted for the asymptotic plateau observed at long times [SS96]. Francis Bach later pointed out to me that this plateau was the variance of the stationary distribution of SGD at finite learning rates, and had been characterised non-asymptotically in the least-squares settig [DB16]. A limitation of our first work was that the summary statistics were matrices whose size scaled with the width of the network. In a follow-up work with Luca Arnaboldi, we were able to simplify the equations further in the joint large-width and high-dimensional limit, obtaining a PDE for the evolution of the summary statistics that is consistent with the mean-field description [Arn+23]. Concurrently, Raphael Berthier, Andrea Montanari, and Kangjie Zhou reached the same conclusion from the opposite direction, by reducing the mean-field PDE in the high-dimensional limit to an ODE. Taken together, these results establish that the two limits commute [BMZ24].

Towards the end of my postdoc at EPFL in 2022, I began to take a strong interest in feature learning. It started in July 2021, when Denny Wu, then a PhD student in Toronto, wrote to me with questions about the scope of our results in [Lou+21a]. In particular, he wanted to know whether our universality results would still hold for a random features model in which the first-layer weights are correlated with the target directions - a setting motivated by gradient-step corrections to the initialisation of two-layer neural networks. In April 2022, Denny extended the Gaussian universality results and derived exact asymptotics for a random features model with trained weights in the $\Theta(1)$ learning-rate regime [Ba+22].

His analysis showed that in this regime, feature-learning corrections did not increase the expressivity of the model, which would instead require extensive learning rates. This result sparked my own interest in whether the asymptotic analysis of [Lou+21a] could be extended to the feature-learning regime. I invited Denny to EPFL in June 2022 to present his findings. One of Denny's result was that a single large gradient step is asymptotically equivalent to adding a spike correlated with the target weights. I realised that this was closely related to the Gaussian mixture model we had previously studied, which suggested that the large-step regime might also be analytically tractable. Excited by this connection, I proposed it as an open problem at the Les Houches 2022 summer school.

The ENS years (2022-to date) - I moved to my current position at the Département d'Informatique of ENS in October 2022. I dedicated my first months to the problem of feature learning together with Yatin Dandi, who had just started his PhD at IdePHICS. Motivated by the simpler setting of random features on a Gaussian mixture distribution, our first step was to generalise a proof scheme by Andrea Montanari and Basil Saeed [MS22] to mixture distributions, leading to a conditional form of Gaussian universality [Dan+23]. This advance was instrumental for addressing the one-step problem, as it established that whenever the non-Gaussian component of a high-dimensional distribution is low-dimensional (e.g. a spike), it can be factored out and treated separately. Building on this principle, which we termed conditional Gaussian equivalence, we progressively solved the problem of characterising large-step corrections to random features: first by deriving upper bounds [Dan+24b], then through a replica-based analysis [Cui+24], and finally with a rigorous random matrix theory proof [Dan+25]. These results precisely characterised feature learning after a large gradient step and clarified its effect on the performance. They will be discussed in detail in chapter 3.

In parallel, I began engaging with my new colleagues at ENS. In particular, Florentin Guth, then a PhD student with Stéphane Mallat, introduced me to their numerical experiments on rainbow networks - random networks with weights matching the statistics of trained ones - which surprisingly retained a large fraction of training performance [Gut+24]. Motivated by this observation, we extended the analysis of random features to the deep, correlated case in collaboration with Hugo Cui, Daniil Dmitriev, and Dominik Schröder, and demonstrated that in the proportional asymptotics the generalisation error of Gaussian rainbow networks is inherently limited [Sch+23; Sch+24b].

While the co-supervision of PhD students I started following during my postdoc at EPFL ensured the continuity of my collaborations with Florent and Lenka, I began to supervise my first full PhD students in Paris: Leonardo Defilippis in 2023, Arie Wortsmann in 2024, Clément Loup-Forest and Luigi Fogliani (co-supervised with Marylou Gabrié) in 2025. With Leonardo, I relaunched my collaboration with Gabriele Sicuro on heavy-tailed high-dimensional distributions [Ado+24], and initiated a project with Theodor Misiakiewicz
on a non-asymptotic analysis of random features [DLM24]. This work rigorously established the exact scaling laws of non-linear RF models, and showed that a previous result of Rudi and Rosasco on the minimal number of features required to achieve kernel minimax rates was not tight [RR17].

In the years that followed, I developed several other collaborations worth mentioning, though their results will not be discussed in detail in this manuscript. During a huddle organised by Jean Barbier, Manuel Saenz, Pragya Sur, and Subhabrata Sen in Trieste in the summer of 2023, Zhou Fan proposed using DMFT to analyse an adaptive Langevin algorithm employed in empirical Bayes methods. This led to fuitful collaboration with Zhou, Yandi Shen, Justin Ko, and Yue Lu [Fan+25a; Fan+25b], where I learned a lot about the challenges of mathematically formalising some ideas which are natural to physicists (and about Sichuanese food, too). Also in 2023, at a workshop in Tübingen, Marylou Gabrié (then at École Polytechnique) introduced me to the problem of model collapse in variational inference. Together we proposed an M2 project on the topic in 2024 and developed an analysis in a Gaussian mixture setting, showing that mode collapse corresponds to local minima of the variational inference objective that can trap the dynamics depending on the initialisation [SGL25]. With Luigi Fogliani, we are now investigating mitigation strategies for mode collapse. Finally, during their one-year visit to ENS, I worked with Julia Kempe and Nikos Tsilivis to compare their uniform convergence bounds for robust regression with exact asymptotic results I had derived with Matteo Vilucchio [Tan+25], showing that regularisation with respect to the dual norm of the attack is not always optimal in data-scarce regimes [Vil+24].

Rather than attempting to summarise all of my scientific work since 2018, I have chosen to focus on a single line of research that I believe is representative of my contributions over the past seven years, while also providing a coherent and compelling narrative. I have sought to present the discussion in an intuitive manner - retaining the mathematical detail necessary to understand the results, but without technicalities that might obscure the main message. Accordingly, most theorems are stated informally, with references to the original works for readers wishing a deeper treatment. I hope readers will find the account as engaging to read as it was to write.

\section*{1 Introduction and overview}

This manuscript discusses the research I have conducted since the end of my PhD. The common denominator of my different research lines are the challenges posed by the study of probability in high-dimensional spaces, particularly present in problems from the fields of computer science, statistics, signal processing and machine learning. Due to a choice for coherence and conciseness, the next chapters of this manuscript will focus mostly on one of my research lines, concerning the theory of generalisation and adaptativity in two-layer neural networks.

Although this line spans a considerable part of my research activity since the end of my PhD, it unfortunately leaves out both old and recent results which would deserve a manuscript of its own, and that showcase the diversity of my research interests. For instance, my research lines on uncertainty quantification [Cla+23c; Cla+23b; Cla+23a; Cla+24] and robustness robustness [Tan+25; Vil+24; VZL25] were left out, as well as earlier works on statistical-to-computational gaps in inference problems [Aub+19; Aub+20; Mai+20; Pes+22] and scaling limits of SGD for non-convex optimisation [Vei+22; Arn+23; Arn+24c; Arn+24a; Arn +25 ]. I refer the reader to the list of publications above for a complete account of my research since the end of my PhD.

The rest of this introduction sets the scientific context for what follows.

\subsection*{1.1 Why Statistical Physics?}

A natural question for an unfamiliar reader encountering the title of this manuscript for the first time is: what does physics have to do with neural networks - or, more broadly - with machine learning? Given the centrality of this connection to what follows, it is appropriate to begin by addressing this question directly.

Statistical physics is the branch of physics concerned with understanding how the macroscopic properties of materials - such as temperature, pressure, or magnetisation - emerge from the microscopic interactions of their underlying constituents, such as particles, atoms, or molecules, often referred to as degrees of freedom. Motivated by the central role of thermodynamics in the first industrial revolution, statistical physics was born from the endeavour to explain how the principles of thermodynamics emerge from the fundamental laws of physics
at the microscopic scale. At its core lies the idea of regarding the physical state of a collection of particles - referred to as a configuration - as a sample drawn from a probability distribution defined over the set of all possible configurations, the configuration space. ${ }^{4}$ From this perspective, a macroscopic property of the system is simply a sample statistic. Starting from the seminal works of Ludwig E. Boltzmann (1844-1906) and Josiah W. Gibbs (1839-1903) [Bol77; Gib02], physicists have developed mathematical tools to study the central question of statistical physics: how to characterise the statistical properties of this distribution when the number of degrees of freedom is large?. ${ }^{5}$

Mathematically, this problem is far from trivial. Early probability theory, as developed by Bernoulli and Laplace, focused primarily on the limiting behaviour of independent and identically distributed random variables, leading to classical results such as the law of large numbers and the central limit theorem. Statistical physics, by contrast, placed at its core the study of probability measures on systems of interacting particles, which mathematically corresponds to analysing limits of sequences of probability spaces rather than simple product measures. In this sense, the works of physicists such as J.W. Gibbs, L.E. Boltzmann, and A. Einstein laid the foundations for many concepts later formalised within modern probability theory, including stochastic processes [Lév40], concentration of measure [Led01], large deviations [Var66], and random matrix theory [Wig93].

Given the central role played by probability in the framing of machine learning theory, the connection between statistical physics and learning theory should thus come at no surprise to the reader. Indeed, the connection between these two fields is far from recent, and while an extensive historical account would take us way beyond the scope of this manuscript, I believe it is worth revisiting a few of the landmark works that laid ground for this connection.

Perhaps the first and most influential work to draw a precise analogy between statistical physics and optimisation was the paper by S. Kirkpatrick, C.D. Gelatti, and M.P. Vecchi introducing the Simulated Annealing algorithm [KGV83]. Building on the analogy between local algorithms and the relaxation dynamics of physical systems, the authors proposed an algorithm inspired by the physical process of annealing - the controlled cooling of a liquid to produce crystals with desired properties:
> "There is a deep and useful connection between statistical mechanics (the behavior of systems with many degrees of freedom in thermal equilibrium at a finite temperature) and multivariate or combinatorial optimization (finding the minimum of a given function depending on many parameters). A detailed analogy with annealing in solids provides a framework for optimization of the properties of very large and complex systems. This connection to statistical mechanics exposes new information and provides an unfamiliar perspective on traditional optimization problems and methods."

\footnotetext{
${ }^{4}$ In probability language, the configuration space is the sample space, and a configuration is an event.
${ }^{5}$ The number of particles in a typical physical system, such as the number of $\mathrm{H}_{2} \mathrm{O}$ molecules in a gram of water, is of the order of the Avogadro number $10^{23}$, an overwhelmingly large number.
}

Beyond the far-reaching impact of simulated annealing as a versatile algorithm for combinatorial optimisation, an equally important conceptual contribution of this work was to establish a link between computational complexity and the rugged energy landscapes characteristic of systems in which many variables must simultaneously satisfy competing constraints, known as frustration in physics [KT85].

One year earlier, John Hopfield, a physicist working in neuroscience, had drawn on a similar analogy to propose a model of associative memory in the brain [Hop82]. His central idea was to interpret stable memories as local minima of a complex energy landscape generated by the collective dynamics of neurons, which could be retrieved through a simple and biologically plausible learning rule proposed by neuroscientists, the Hebb rule [Heb49]. Hopfield's work was the first to establish a systematic connection between statistical physics and biological neural networks, a contribution later recognised by the award of the Nobel Prize in Physics in 2024. The Hopfield model, as it became known, soon attracted the attention of the statistical physics community. In 1985, Daniel Amit, Hanoch Gutfreund, and Haim Sompolinsky adapted tools developed only a few years earlier in the study of spin glasses to demonstrate the existence of a transition between a phase in which stored patterns in a Hopfield network can be successfully retrieved and a phase in which the network fails to recall them [AGS85].

The years following Hopfield's work witnessed a steady growth of interest among theoretical physicists in biological neural networks. It was soon recognised that the same set of ideas and tools could also be applied to artificial neural networks. This was pioneered by Elisabeth Gardner and Bernard Derrida, who analysed how many random points a singlelayer neural network ${ }^{6}$ could correctly classify within a given margin ${ }^{7}$, generalising an earlier result by information theorist Thomas M. Cover, obtained using random combinatorics [Cov65]. Early contributions from Gardner, Derrida, Amit, Gutfreund, and Sompolinsky, among others, demonstrated that the connection between statistical physics and neural networks was not merely conceptual: the tools developed within statistical physics could be adapted to these problems, yielding a quantitative understanding of questions relevant to learning theory.

The period following Gardner and Derrida's work was marked by intense activity in what came to be known as the statistical physics of learning community. It is interesting to note that this period of increasing interest of physicists for neural networks is coincide with what is known in the deep learning folklore as the "neural network winter", a period during which research activity on neural networks within computer science and engineering departments was at a low point [Hin19; LeC19a; Ben22]. In his memoir, Yann Le Cun - a pioneer in the development of convolutional neural networks - recalls attending a conference on

\footnotetext{
${ }^{6}$ Introduced by Frank Rosenblatt in 1958, this was known at the time as the perceptron.
${ }^{7}$ Also known the the storage capacity problem.
}
neural networks at the École de Physique des Houches in 1985 [LeC19b]:
> "Ma vie professionnelle bascule réellement en février 1985 lors d'un symposium aux Houches, dans les Alpes. Je rencontre là-bas la fine fleur de la recherche internationale qui s'intéresse aux réseaux de neurones : physiciens, ingénieurs, mathématiciens, neurobiologistes, psychologues, et notamment des membres d'un tout nouveau groupe de recherche en réseaux de neurones qui s'est formé aux Bell Labs, un lieu mythique pour la communauté scientifique. Grâce aux liens que je noue aux Houches, je finirai par être embauché dans ce groupe trois ans plus tard.".

This testimony illustrates the rich exchange of ideas between the diverse communities interested in neural networks at the time, and highlights the subject's inherently multidisciplinary history. Such exchanges bore concrete fruit on both sides, as recalled by Isabelle Guyon a pioneer in the development of the support vector machine (SVM) algorithm - who also attended the 1985 Les Houches school [Guy16]:
> "I benchmarked neural networks against kernel methods with my Ph.D advisors Gerard Dreyfus and Leon Personnaz. The same year, two physicists working close-by (Marc Mézard \& Werner Krauth) published a paper on an optimal margin algorithm called 'minover,' which attracted my attention... but it was not until I joined Bell Labs that I put things together and we created support vector machines.".

The late 1980s also saw the launch of what would become the leading venue for machine learning research: the Conference on Neural Information Processing Systems. The first proceedings, published by the American Institute of Physics [And87], provide a clear testimony to the multidisciplinary character of the field in its early days, with contributions ranging from neuroscience and statistical physics to computer science, engineering, and applied mathematics. A direct thread connects the early developments described here and the research currently carried out at the crossroads of these fields, but a comprehensive account of the statistical physics of learning from the 1990s to the present lies well beyond the scope of this manuscript.

Taken together, the ideas discussed in this section show that the dialogue between statistical physics and machine learning is neither superficial nor recent. At their core, both fields confront the challenge of understanding the statistical properties of complex, highdimensional systems - problems that naturally call for probabilistic methods. It is therefore no surprise that the ideas developed in the context of spin glasses found fertile ground in computer science, serving both as a conceptual framework for describing complexity and as a source of technical tools to analyse it. The fruits of this connection are far from abstract: they have inspired concrete algorithmic innovations such as simulated annealing and support vector machines. Historically, neural network theory itself emerged at the confluence of different communities, with physicists, computer scientists, and neuroscientists shaping a
shared body of ideas that deeply marked its early trajectory, and that continue to contribute to its development.

As the following sections will show, the work presented in this manuscript forms part of this ongoing shared endeavour.

\subsection*{1.2 The case for a typical-case analysis}

This manuscript is primarily concerned with the question of generalisation in neural networks. Generalisation refers to how such models learn patterns from data and leverage them to predict the behaviour of data they have not previously encountered. Also known as out-of-sample prediction, it is a problem fundamental not only to machine learning but to statistics more broadly. Before turning to neural networks specifically, it is worth providing a precise mathematical formulation of this question and explaining why it is inherently challenging. Since the greater part of this manuscript is devoted to supervised learning, we frame the discussion within this setting for concreteness.

Consider a supervised learning task with training data $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d} \times \mathcal{Y}: i \in[n]\right\}$, drawn i.i.d. from a joint distribution $p(x, y)$ over $\mathbb{R}^{d} \times \mathcal{Y}$. Throughout this manuscript, we will mainly focus on regression ( $\mathcal{Y}=\mathbb{R}$ ) and binary classification ( $\mathcal{Y}=\{-1,+1\}$ ) tasks. Given a loss function $\ell: \mathcal{Y} \times \mathcal{Y} \rightarrow \mathbb{R}_{+}$, we define the population risk as
$$
\begin{equation*}
R(f)=\mathbb{E}[\ell(y, f(x))], \tag{1.1}
\end{equation*}
$$

The question of generalisation consists of finding an estimator ${ }^{8} \hat{f}: \mathbb{R}^{d} \rightarrow \mathcal{Y}$ such that $R(\hat{f})$ is as small as possible. ${ }^{9}$ This can be made more precise by defining the Bayes predictor
$$
\begin{equation*}
f_{\star}(x) \in \underset{\hat{y} \in \mathcal{Y}}{\arg \min } \mathbb{E}[\ell(y, \hat{y}) \mid X=x] \tag{1.2}
\end{equation*}
$$
and the associated Bayes risk $R_{\star}=\inf _{\hat{f}} R(\hat{f})=R\left(f_{\star}\right)$, which is the minimally achievable risk. ${ }^{10}$ For instance, for the square loss $\ell(y, \hat{y})=(y-\hat{y})^{2}$ the Bayes predictor is the conditional expectation $f_{\star}(x)=\mathbb{E}[y \mid x]$. Therefore, the problem of generalisation can be reframed as achieving a risk close to the Bayes risk. If the statistician had access to the data distribution $p$, this would be a simple problem: just solve eq. (1.2). The challenge arises because $p$ is only accessible through the training data $\mathcal{D}$. Therefore, the question of generalisation is really about how large $n$ should be in order to achieve the Bayes risk.

Without further structure, this problem is ill-posed, as tasks of arbitrary complexity can

\footnotetext{
${ }^{8}$ That is, a measurable function of the training data.
${ }^{9}$ Note that $R(\hat{f})$ is itself a random variable, since it depends on the training data. This is therefore an inherently probabilistic statement, often phrased either in expectation or with high probability over $\mathcal{D}$.
${ }^{10}$ Note that even though $f_{\star}$ might not be unique, $R_{\star}$ is.
}
be constructed. To obtain a meaningful mathematical formulation, it is necessary to impose restrictions on the two underlying objects that define the problem:
(a) The data distribution $p$, or equivalently, the Bayes predictor $f_{\star}$ and the marginals $p_{x}$.
(b) The predictor $\hat{f}$, also known as the hypothesis.

It is useful to discuss in some detail the role played by these two components in learning theory.

\subsection*{1.2.1 The data distribution}

A classical first approach in learning theory is to consider regularity conditions over the Bayes predictor. For instance, under uniform bounded covariates, ${ }^{11}$ one can show the following lower-bound:

Theorem 1.2.1 ([Tsy08], informal). Assume $x_{i} \sim \operatorname{Unif}\left([0,1]^{d}\right)$ and that $y_{i}=f_{\star}\left(x_{i}\right)+\varepsilon_{i}$ with $\mathbb{E}\left[\varepsilon_{i}\right]=0, \mathbb{E}\left[\varepsilon_{i}^{2}\right]<\infty$ independently of $x_{i}$. Then:
$$
\begin{equation*}
\inf _{\hat{f} f_{\star} \in \operatorname{Lip}(1)} \mathbb{E}\left[\left(\hat{f}(x)-f_{\star}(x)\right)^{2}\right] \gtrsim n^{-\frac{2}{2+d}} \tag{1.3}
\end{equation*}
$$
where the infimum is taken over all measurable functions of the training data and the expectation is over both the training data $\mathcal{D}$ and the covariate $x \sim \operatorname{Unif}\left([0,1]^{d}\right)$.

Theorem 1.2.1 states that the best predictor requires at least $n(\epsilon) \gtrsim \epsilon^{-\frac{2+d}{2}}$ to approximate the hardest regular Bayes predictor $f_{\star}$ to precision $\delta$ in squared error. Known as the curse of dimensionality, ${ }^{12}$ this exponential dependency in the data dimension implies a computational bottleneck for moderate $d$, as even storing the data becomes prohibitive.

While fundamental, the minimax theorem 1.2.1 is at odds with the daily practice of deep learning, where massive neural networks are trained to achieve low risk on massive data sets. This discrepancy highlights two shortcomings of this result: First, regularity might not be enough, as real data often contains stronger structural and geometrical properties. Second, this is a worst-case statement about learning the hardest possible function in the class. For most standard tasks, such as image classification, real data is not adversarial. ${ }^{13}$

Taken together, these considerations suggest the need for more structured, probabilistic models of data in the study of machine learning theory.

\footnotetext{
${ }^{11}$ The same lower-bound hold for fixed bounded covariates.
${ }^{12}$ This terminology was introduced by Richard Bellman in [BCC57] to describe a pervasive difficulty underlying many optimisation problems in computer science.
${ }^{13}$ Problems where an adversarial attacker deliberately poisons the data is a subject of its own in learning theory, but is beyond the scope of this manuscript.
}

\subsection*{1.2.2 The hypothesis class}

Complementary to the discussion above is the fact that we are typically not interested in the best predictor. Not only would this require full knowledge of the data distribution $p$, but taking the infimum over all measurable functions is also computationally intractable. Instead, most learning frameworks restrict attention to a smaller class of predictors. The most common approach in machine learning practice is to consider the empirical risk minimiser (ERM):
$$
\begin{equation*}
\hat{f} \in \underset{f \in \mathcal{F}}{\arg \min }\left[\hat{R}_{n}(f):=\frac{1}{n} \sum_{i=1}^{n} \ell\left(y_{i}, f\left(x_{i}\right)\right)\right] \tag{1.4}
\end{equation*}
$$
where the optimisation is carried out over a subclass of measurable functions $\mathcal{F}$, often parametric, $\mathcal{F}=\left\{f_{\theta}: \mathbb{R}^{d} \rightarrow \mathcal{Y}: \theta \in \Theta\right\}$, referred to as the hypothesis class. This procedure introduces two further challenges. First, the choice of hypothesis class typically translates a preference for certain types of functions, known as an inductive bias. Second, even if the risk is convex in $f \in \mathcal{F}$ (for convex losses), it need not be convex in the parameters $\theta \in \Theta$. As a result, different optimisation procedures for solving the ERM problem in eq. (1.4) may converge to different solutions with potentially different risks, a phenomenon referred to as implicit (algorithmic) bias [Sou+18].

To make this more concrete, consider a parametric hypothesis class together with a learning algorithm $\hat{\theta}=\mathcal{A}(\mathcal{D}) \in \Theta$. The excess risk can then be decomposed as
$$
\begin{equation*}
R(\hat{\theta})-R_{\star}=\left[R(\hat{\theta})-\hat{R}_{n}(\hat{\theta})\right]-\left[\hat{R}_{n}\left(\theta_{\star}\right)-\hat{R}_{n}(\hat{\theta})\right]-\left[R\left(\theta_{\star}\right)-\hat{R}_{n}\left(\theta_{\star}\right)\right] \tag{1.5}
\end{equation*}
$$
where $\theta_{\star} \in \inf _{\theta \in \Theta} R(\theta)$, and we write $R(\theta)=R\left(f_{\theta}\right)$ by abuse of notation. The last term in this decomposition is simply the difference between the empirical mean and the expectation of i.i.d. random variables, which vanishes at rate $O\left(n^{-1 / 2}\right)$ by the law of large numbers. The second term is an optimisation error: it quantifies how well the algorithm $\hat{\theta}=\mathcal{A}(\mathcal{D})$ succeeds in minimising the empirical risk $\hat{R}_{n}$. The first term is the generalisation gap. While superficially similar to the last term, there is a crucial difference: both the estimator $\hat{\theta}$ and the empirical risk $\hat{R}_{n}$ depend on the same training data $\mathcal{D}$, making $\hat{R}_{n}(\hat{\theta})$ a biased estimator of $R(\hat{\theta})$. Controlling its concentration therefore requires a more refined characterisation of $\hat{\theta}$. Instead, the standard approach in learning theory is to control the generalisation gap uniformly over the hypothesis class, in terms of its complexity. A classical result is the following:

Theorem 1.2.2 ([BM02], informal). Assume $\ell(y, \cdot)$ is bounded. ${ }^{14}$ Then, with probability

\footnotetext{
${ }^{14}$ This can be relaxed under assumptions on the data distribution.
}
$1-\delta$ over the training data,
$$
\begin{equation*}
\forall f \in \mathcal{F}, \quad R(f)-\hat{R}_{n}(f) \leq 2 \hat{\Re}_{n}(\mathcal{F})+\sqrt{\frac{8 \log 2 / \delta}{n}} \tag{1.6}
\end{equation*}
$$
where $\Re(\mathcal{F})$ is the (empirical) Radamacher complexity of the hypothesis class $\mathcal{F}$ :
$$
\begin{equation*}
\hat{\Re}_{n}(\mathcal{F})=\mathbb{E}\left[\left.\sup _{f \in \mathcal{F}} \frac{2}{n} \sum_{i=1}^{n} \sigma_{i} \ell\left(y_{i}, f\left(x_{i}\right)\right) \right\rvert\, \mathcal{D}\right] \tag{1.7}
\end{equation*}
$$
where $\sigma_{i} \sim \operatorname{Unif}(\{-1,+1\})$ i.i.d.
As the name suggests, $\hat{\Re}_{n}$ measures the complexity of $\mathcal{F}$. For example, if $\mathcal{F}$ is finite then $\hat{\Re}_{n} \leq \sqrt{\log |\mathcal{F}| / n}$, while if $\mathcal{F}=\left\{f(x ; \theta)=\langle\theta, x\rangle:\|\theta\|_{2} \leq R\right\}$ with $\|x\|_{2} \leq 1$, then $\hat{\Re}_{n} \leq R / \sqrt{n}$. Although mathematically sound, this bound again falls short in answering questions arising in the deep learning practice, such as when and how overparametrised networks achieve small excess risk. For instance, in parametric classes the Rademacher complexity typically scales with the size of the parameter space, yielding vacuous bounds in the overparametrised regime [Zha+16]. As will be discussed in detail in Chapter 2, even simple linear models for which $\hat{\Re}_{n}=O(\sqrt{d / n})$ can have low excess risk in the $d<n$ regime while achieving $\hat{R}_{n}=0$, a phenomenon known as benign overfifting [Bar+20]. As with the minimax lower bound in theorem 1.2.1, this limitation stems from the broad nature of the assumptions: the result is required to hold uniformly over arbitrary function classes, independently of the data distribution. This is, once again, a worst-case guarantee.

A similar difficulty, which we mention here only en passant, arises for the optimisation term in eq. (1.5). In 1988, Avrim Blum and Ronald Rivest [BR88] showed that even for a very simple architecture - a two-layer neural network with only three linear threshold nodes - deciding whether weights exist that fit training data drawn from a carefully chosen distribution is NP-complete. In other words, exactly minimising the empirical risk is computationally intractable in the worst case. This highlights a parallel with generalisation: worst-case guarantees, while mathematically rigorous, often yield results that are either too broad to be informative (in generalisation) or too demanding to be computationally feasible (in optimisation).

\subsection*{1.2.3 A typical-case point of view}

The discussion above illustrates that broad, data-agnostic worst-case approaches to learning theory fall short of addressing the question of generalisation in the context of modern practice. Over the past decade, different mathematical approaches have emerged to tackle this challenge at a finer level. This area, loosely referred to as deep learning theory, is diverse, encompassing methods ranging from PAC-Bayes bounds to exact asymptotics. Despite this
heterogeneity, the field is unified by a shared recognition: genuine progress in understanding both the successes and the limitations of neural networks requires incorporating detailed information about the data distribution, the network architecture, and the descent-based optimisation algorithms used for training.

The results discussed in this manuscript will adopt a perspective known as typical-case analysis. Unlike worst-case analysis, which seeks guarantees valid for the most adverse instance of a problem, the typical-case approach aims to characterise the behaviour of typical instances. The notion of a typical instance is distribution specific, and therefore requires and therefore requires positing an explicit generative model for the data. Within this framework, the objective is to derive sharp predictions for quantities of interest - such as the risk or the convergence rate of a training algorithm - under the chosen distribution.

But what is a reasonable model for "typical data"? There is no consensual answer to this question. As motivated in Section 1.1, we approach it here as a complex systems problem, adopting a bottom-up perspective natural to statistical physics and to science more broadly. Our strategy is to model data from simple, mathematically tractable building blocks that encode the inductive biases we expect natural data to exhibit. Although necessarily simplistic, such models are intended to capture aspects of the phenomenology observed - at a certain level of granularity - when training neural networks on real data. Although inevitably simplified - much like thermodynamics is a coarse description of the inner workings of a refrigerator - these models provide a foundation from which progressively finer and more realistic descriptions can be developed.

\subsection*{1.3 Preliminaries}

As the title suggests, our focus in this manuscript will be in studying the class of fullyconnected two-layer neural networks of width $p$ :
$$
\begin{equation*}
\mathcal{F}_{p}=\left\{f(x ; W, a)=\sum_{j=1}^{p} a_{j} \sigma\left(\left\langle w_{j}, x\right\rangle\right): a_{j} \in \mathbb{R}, w_{j} \in \mathbb{R}^{d}\right\} \tag{1.8}
\end{equation*}
$$
where $a_{j}, w_{j}$ are the trainable parameters, known as first- and second-layer weights, respectively and $\sigma: \mathbb{R} \rightarrow \mathbb{R}$ denotes is a real-valued function, known as the activation function. Popular examples are the rectified linear unit $(\operatorname{ReLU}) \sigma(t)=\max (0, t)$ and the sigmoid $\sigma(t)=\left(1+e^{-t}\right)^{-1}$. In the context of binary classification, $f(x ; \theta)$ parametrises the scores, with a decoding function $d: \mathbb{R} \rightarrow\{-1,+1\}$ being applied for prediction (e.g. $d(t)=\operatorname{sign}(t)$ for $\mathcal{Y}=\{-1,+1\}$ ). Given training data $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d} \times \mathcal{Y}: i \in[n]\right\}$, the empirical risk minimisation in
eq. (1.4) therefore reads:
$$
\begin{equation*}
\min _{(W, a) \in \mathbb{R}^{p(d+1)}} \frac{1}{n} \sum_{i=1}^{n} \ell\left(y_{i}, f\left(x_{i} ; W, a\right)\right)+r(W, a) \tag{1.9}
\end{equation*}
$$
where $r$ is a regulariser, often added to impose a constraint on the weights. A popular example is weight decay, where one penalises the $\ell_{2}$ norm of the weights: $r(a, W)=\lambda_{a}\|a\|_{2}^{2}+\lambda_{W}\|W\|_{\mathrm{F}}$ with $\lambda_{a}, \lambda_{W} \geq 0$. The loss function is typically a convex function of the second argument, and with the most common examples being the squared loss $\ell(y, t)=(y-t)^{2}$ for regression $(\mathcal{Y}=\mathbb{R})$ and the logistic loss $\ell(y, t)=\log \left(1+e^{-y t}\right)$ for binary classification $(\mathcal{Y}=\{-1,+1\})$.

\subsection*{1.3.1 Multi-index functions}

In the spirit of the discussion in Section 1.2.3, one may ask: what constitutes a meaningful class of tasks for studying the typical properties of the learning problem in eq. (1.9)? A natural choice for typical-case analysis is a family of functions where the difficulty of learning with a given hypothesis class can be tuned. In other words, the task should be neither too simple, which would be trivially learned, nor too complex, which would bring the analysis back to a worst-case type of scenario.

A systematic way to achieve this is through the teacher-student framework, ${ }^{15}$ in which the functional relationship between covariates and labels is generated, up to noise, by a model drawn from the same hypothesis class under analysis. Formally, this corresponds to a decomposition of the joint distribution $p(x, y)=p(y \mid x) p(x),{ }^{16}$ where the likelihood takes the form $p(y \mid x)=p\left(y \mid f_{\star}(x)\right)$ for some $f_{\star} \in \mathcal{F}$, referred to as the teacher or target function. In statistical terminology, this ensures that the task is well-specified, i.e. that the hypothesis class is expressive enough to learn the target. More recently, the terminology has also been applied in broader, misspecified settings to denote any generative model of the form $p(x, y)=p\left(y \mid f_{\star}(x)\right) p(x)$ with $f_{\star} \in \mathcal{F}_{\star}$ drawn from a different class of functions $\mathcal{F}_{\star} \neq \mathcal{F}$. A popular example in the context of two-layer neural networks is to take an additive noise model $y_{i}=f_{\star}\left(x_{i}\right)+\varepsilon_{i}$ with the teacher $f_{\star}$ itself given by two-layer neural network of smaller width $r<p$ i.e., $f_{\star} \in \mathcal{F}_{r}$. This allows, for instance, to study how overparametrisation influences learning. ${ }^{17}$

As we will argue, the class of multi-index functions offers a natural and effective testbed for a typical-case analysis of two-layer neural networks.

\footnotetext{
${ }^{15}$ Although the idea is natural and long-standing in statistics, to my knowledge the "teacher-student" terminology was first introduced by Elisabeth Gardner in [GD89].
${ }^{16}$ The complementary decomposition $p(x, y)=p(x \mid y) p(y)$ is also a useful source of models, particularly in classification tasks, where it corresponds to mixture distributions.
${ }^{17}$ In this case, both teacher and student may be viewed as belonging to the broader class of two-layer networks of arbitrary width, $\mathcal{F}_{2 \operatorname{lnn}}=\cup_{p \geq 1} \mathcal{F}_{p}$.
}

Definition 1.3.1 (Multi-index function). Let $W \in \mathbb{R}^{r \times d}$ denote a matrix with rank $W= r \leq d$. A multi-index function $f: \mathbb{R}^{d} \rightarrow \mathbb{R}$ is defined as:
$$
\begin{equation*}
f(x)=g(W x) \tag{1.10}
\end{equation*}
$$
where $g: \mathbb{R}^{r} \rightarrow \mathbb{R}$ is a non-linear function known as the link function. The rows $w_{k} \in \mathbb{R}^{d}$ with $k \in[r]$ are known as the indices. In particular, when $r=1$ we say $f$ is a single-index function.

Remark 1.3.1 (Random link function). A common variation consists of allowing $g$ to be a (possibly) stochastic function. In this case, we denote $y \sim \mathrm{P}_{y}(y \mid W x)$, where $\mathrm{P}_{y}$ denote the model likelihood. Note that the case of a deterministic $g$ is a particular case given by $\mathrm{P}_{y}(y \mid W x)=\delta(y-g(W x))$.

Multi-index models are classical in statistics, tracing back to the work of George Box and David Cox on how data of data can be transformed to yield a linear dependence (corresponding to $g^{-1}$ ) [BC64; BD81]. They also encompass and extend a range of semiparametric methods, such as generalised linear models [NW72] and basis pursuit regression (corresponding to a factorised form $g(z)=\sum_{k \in[r]} g_{k}\left(z_{k}\right)$ ) [FS81].

Conceptually, the class of multi-index functions encode the inductive bias that the relevant directions for prediction depend only on a low-dimensional subspace of the covariates $x \in \mathbb{R}^{d}$. This makes it an appealing generative model for high-dimensional data. Indeed, this inductive bias is often raised as a common explanation for why models can generalise when trained with high-dimensional data despite the curse of dimensionality, also known as the manifold hypothesis [TSL00].

Note that a width $-p$ two-layer neural network implements a particular index- $p$ function with link function $g(z)=\sum_{k \in[p]} a_{k} \sigma\left(z_{k}\right)$. Therefore, it also encompasses the teacher-student setting as a particular example. On the other hand, it is a richer class, containing other popular functions studied in the literature.

Example 1.3.1. Many classical target functions studied in learning theory and signal processing can be written as multi-index functions:
- Linear functions $(r=1): g(z)=z$ [Hoe59; CRT06; CD07].
- Phase retrieval $(r=1): g(z)=|z|$ or $g(z)=z^{2}$ [Bar19; CSV13; TV23].
- Perceptron / 1-bit compressive sensing $(r=1): g(z)=\operatorname{sign}(z)$ [GD88; BB08].
- Polynomials $(r>1): g(z)=z_{1} \ldots z_{r}$ [CM20].
- Intersection of half-spaces $(r>1): g(z)=\prod_{k \in[r]} \mathbb{I}\left(z_{k}-a_{k}>0\right)$ [KOS04; Vem10].
- $r$-sparse parities $(r>1): g(z)=\operatorname{sign}\left(z_{1} \ldots z_{r}\right)$ [Kea98; BKW03; KRT17].
where we denoted $z_{k}=\left\langle w_{k}, x\right\rangle, k \in[r]$.
We are now ready to define the class of supervised learning tasks that will be studied in the following.

Definition 1.3.2 (Gaussian multi-index model (GMIM)). We say the training data $\mathcal{D}= \left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d} \times \mathcal{Y}: i \in[n]\right\}$ has been drawn from a Gaussian r-index model if:
$$
\begin{equation*}
y_{i}=g\left(W_{\star} x_{i}\right), \quad x_{i} \sim \mathcal{N}\left(0,1 / d I_{d}\right), \quad \text { i.i.d. } \tag{1.11}
\end{equation*}
$$
for $g \in L^{2}\left(\gamma_{r}\right)$ and the columns of $W_{\star} \in \mathbb{R}^{r \times d}$ form an orthonormal family $W_{\star} W_{\star}^{\top}=d I_{r}$.
Remark 1.3.2. A few important remarks about Definition 1.3.2.
- Orthogonality: The orthogonality assumption on the columns of $W_{\star}$ is without loss of generality, as we can always go to a basis in which $W_{\star}$ has orthogonal rows by redefining $g$.
- Scaling: The choice of scaling $\left\|w_{k}\right\|_{2}^{2}=d$ is merely conventional at this stage. However, it becomes meaningful in the high-dimensional limit $d \rightarrow \infty$ with fixed $r=\Theta_{d}(1)$ which will be of interest in the following. Indeed, together with the choice of scaling for $\|x\|_{2}^{2}=\Theta_{d}(1)$ and $g \in L^{2}\left(\gamma_{r}\right)$, this ensures that the labels have $\Theta_{d}(1)$ variance, and hence a finite signal-to-noise ratio in the limit.
- Gaussian weights: A variation of definition 1.3.2 consists of taking $W_{\star}$ to be a matrix with i.i.d. Gaussian entries $\mathcal{N}(0,1)$. Although this is not generally equivalent, almost orthonormality in the high-dimensional limit also suffice for asymptotic results stated in this manuscript to hold.

As previously motivated, definition 1.3.2 is intended to model low-dimensional structure in the data distribution. Under the isotropic Gaussian assumption on the covariates, however, this structure is encoded entirely in the functional dependence of the labels on the covariates. This is clearly a simplification of real data, where the covariates themselves typically carry meaningful information about the task. Extending the present results to such settings is an interesting research direction. Nevertheless, the isotropic case may be viewed as providing an upper bound, since additional structure in the covariates is expected to facilitate learning.

Finally, it will be useful to distinguish two notions of learnability for the Gaussian multi-index model.

Definition 1.3.3 (Learnability). Let $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ denote $n$ samples from a GMIM. Denote by $\hat{W}(\mathcal{D})$ an estimator of $W_{\star},{ }^{18}$ which we assume has norm $\|\hat{W}\|_{\mathrm{F}}=\Theta(d)$.

\footnotetext{
${ }^{18}$ In other words, any measurable function of the training data.
}
- We say that $\hat{W}$ has weakly learned or weakly recovered a subspace $V_{\star} \subset \operatorname{span}\left(W_{\star}\right)$ if:
$$
\begin{equation*}
\inf _{\substack{v \in V_{\star} \\\|v\|_{2}=1}}\left\|\frac{\hat{W} W_{\star}^{\top} v}{d}\right\|_{2}=\Theta_{d}(1), \quad \text { w.h.p. as } d \rightarrow \infty \tag{1.12}
\end{equation*}
$$
- Similarly, we say that $\hat{W}$ has fully learned or fully recovered a subspace $V_{\star} \subset \operatorname{span}\left(W_{\star}\right)$ if:
$$
\begin{equation*}
\inf _{\substack{v \in V_{\star} \\\|v\|_{2}=1}}\left\|\frac{\hat{W} W_{\star}^{\top} v}{d}\right\|_{2}=1, \quad \text { w.h.p. as } d \rightarrow \infty \tag{1.13}
\end{equation*}
$$

Note that full-recovery is equivalent to $\hat{W}=W_{\star}$ up to rotational symmetry. ${ }^{19}$

\subsection*{1.3.2 The questions}

We can now revisit the question of generalisation motivated in section 1.2, now in the context of two-layer neural networks. A widely held view in the folklore about their "unreasonable effectiveness" is that neural networks succeed because they can adapt to the data by learning the relevant features during training. Making this connection between adaptativity and generalisation precise will be the main thread connecting the works in this manuscript.

More concretely, consider the empirical risk minimisation problem in eq. (1.9), where a statistician seeks to learn a two-layer neural network from a batch of training data $\mathcal{D}= \left(x_{i}, y_{i}\right) \in \mathbb{R}^{d} \times \mathcal{Y}: i \in[n]$ drawn from a Gaussian multi-index model (Definition 1.3.2). They key questions we would like to understand are:
(a) Feature learning: How does the network adapt to the low-dimensional structure in the data, and how is this related to its performance?
(b) Approximation: How many neurons are required to approximate the target function?
(c) Estimation: How much data is required to achieve low risk, and how does this compare with the optimal method for this problem?
(d) Optimisation: How efficient are popular training algorithms, such as SGD?

The results discussed in this manuscript will touch on each of these questions. Before turning to them, however, it is useful to discuss some expectations.

A classical approximation result is that the class of unbounded width two-layer networks $\mathcal{F}_{2 \operatorname{lnn}}=\cup_{p \geq 1} \mathcal{F}_{p}$ with non-polynomial activation $\sigma$ are universal approximators, [Cyb89; HSW89; Les+93]. In other words, for any smooth function $f_{\star}: \mathbb{R}^{d} \rightarrow \mathbb{R}$ and desired

\footnotetext{
${ }^{19}$ The identifiability question of exactly recovering $W_{\star}$ depends on the link function $g$. For instance, if $g(z)=\sum_{k \in[r]} g_{k}\left(z_{k}\right)$ is separable, $W_{\star}$ can be identified up to permutations [Yua11].
}
precision $\varepsilon>0$, there exists a neural network with non-polynomial activation $\sigma$ and width $p \geq 0$ such that $\sup _{x \in K}\left|f_{\star}(x)-f(x ; W, a)\right|<\varepsilon$ on any compact subset $K \subset \mathbb{R}^{d}$. Those who read section 1.2 attentively will not be surprised that such a general result does not teach much about how large $p$ needs to be. In particular, one can construct smooth targets for which $p=O\left(e^{d}\right)$ [ES16]. Quantitative results of the type $\left\|f-f_{\star}\right\|_{L^{2}\left(\gamma_{d}\right)} \leq O\left(d \gamma(g)^{2} / p\right)$ can be derived for the GMIM (definition 1.3.2), where $\gamma(g)=\Theta_{d}(1)$ is a complexity measure depending on the non-linearity $\sigma$ - for instance the Barron norm for sigmoids [Bar93] or the TV norm for the ReLU [Bac17a]. ${ }^{20}$

Regarding estimation, learning a multi-index target $f_{\star}(x)=g(W x)$ can be seen as the composition of two problems: (i) learning a non-parametric function $g: x \in \mathbb{R}^{r} \mapsto g(z) \in \mathbb{R}$; (ii) inverting a linear problem $z=W x$. As we have discussed in theorem 1.2.1, the sample complexity of (i) is $n(\epsilon) \sim \epsilon^{-\frac{2+r}{2}}=\Theta_{d}(1)$ in the worst-case, while inverting a linear system in (ii) has complexity $n=\Theta_{d}(d)$ for $d \rightarrow \infty$ at $r=\Theta_{d}(1)$. Therefore, we expect the bottlenack to be dominated by the latter.

\section*{Overview}

This manuscript is organised as follows. Chapter 2 examines the asymptotic generalisation properties of two-layer neural networks with fixed first-layer weights, also known as the random features approximation to kernel methods. Although considerably simpler than the full learning problem in eq. (1.9), this setting already presents significant technical challenges due to the non-linearity of the features. A central tool in the analysis is the notion of Gaussian equivalence, introduced in section 2.5.1, which makes it possible to derive sharp asymptotic formulas for network performance in the high-dimensional limit. Several consequences of these formulas are then explored. Section 2.3 derives rates for the excess error under source and capacity conditions, also known as scaling laws. Section 2.4 highlights the limitations imposed by the lack of adaptivity in this regime, showing that the high-dimensional predictor effectively behaves as a linear function, thereby restricting expressivity. Finally, Section 2.7 extends the analysis to the multi-layer setting.

Chapter 3 turns to the impact of training the first-layer weights. It shows that even a few large updates enable the features to adapt to the low-dimensional structure in the data, thereby enhancing both expressivity and performance at fixed sample complexity. In particular, Section 3.2 characterises how the network weights correlate with the low-dimensional structure, while section 3.3 provides upper and lower bounds on the generalisation error after training. Section 3.4.2 establishes a conditional form of Gaussian equivalence for the feature matrix in the proportional asymptotics, enabling sharp asymptotic characterisations presented in section 3.4.3.

\footnotetext{
${ }^{20}$ See [Bac17a] for results on $L^{\infty}$.
}

Chapter 4 investigates the fundamental computational limits of learning multi-index functions with first-order methods in the high-dimensional regime, thereby providing a benchmark for the results of the preceding sections. Section 4.2 introduces a classification of index subspaces as trivial, easy, or hard to learn. Section 4.3 explores a hierarchical learning phenomenon, showing that hard subspaces can be learned efficiently when coupled to easier ones. Section 4.4 examines spectral methods that achieve optimal sample complexity.

\section*{2 | Network at initialisation}

In this chapter, we consider the empirical risk minimisation problem introduced in eq. (1.9) in the case where the first-layer weights are fixed at some $W_{0} \in \mathbb{R}^{p \times d}$ :
$$
\begin{equation*}
\min _{a \in \mathbb{R}^{p}} \sum_{i=1}^{n} \ell\left(y_{i}, f\left(x_{i} ; W_{0}, a\right)\right)+\lambda r(a) . \tag{2.1}
\end{equation*}
$$
where for convenience we rescaled the risk by a factor $n .{ }^{21}$ The results discussed in section 2.1 are based on [Cui+21; Def+25; Sch+23; Sch+24a], while the results discussed in section 2.5 are based on [Ger+20; Gol+22; Lou+21a].

Remark 2.0.1 (Motivation). For several reasons, this problem has been widely studied in the machine learning literature.
- Convexity: Since $f\left(x ; W_{0}, a\right)=\left\langle a, \sigma\left(W_{0} x\right)\right.$ is linear in the second-layer weights, this yields a considerably simpler optimisation problem. In particular, if both the loss and regulariser are convex functions, eq. (2.1) is a convex problem in $a \in \mathbb{R}^{p}$. Despite this simplification, it still retains some of the features of the generalisation curves of neural networks, as we will discuss next.
- Random Features: When $r(a)=\lambda\|a\|_{2}^{2}$ and the rows of $W_{0}$ are sampled i.i.d. as $w_{0, k} \sim \mu_{w}$, Equation (2.1) corresponds to a well-known problem in the learning literature: the random features approximation to kernel methods [BBV06; RR07]. Indeed, the representer theorem implies that in this case the predictor corresponding to the (unique) solution of eq. (2.1) can be written as:
$$
\begin{equation*}
f\left(x ; W_{0}, \hat{a}_{\lambda}\right)=\sum_{i=1}^{n} \alpha_{i} \hat{K}_{p}\left(x_{i}, x\right) \tag{2.2}
\end{equation*}
$$
for some data-dependent coefficients $\alpha \in \mathbb{R}^{n}$, where $\hat{K}_{p}$ is the empirical random features

\footnotetext{
${ }^{21}$ This amounts to a redefinition of the regularisation term.
}
kernel, an approximation of a limiting kernel $K$ :
$$
\hat{K}_{p}\left(x, x^{\prime}\right)=\frac{1}{p} \sum_{k=1}^{p} \sigma\left(\left\langle w_{0, k}, x\right\rangle\right) \sigma\left(\left\langle w_{0, k}, x^{\prime}\right\rangle\right) \underset{p \rightarrow \infty}{\longrightarrow} \mathbb{E}\left[\sigma\left(\left\langle w_{0}, x\right\rangle\right) \sigma\left(\left\langle w_{0}, x^{\prime}\right\rangle\right)\right]=K\left(x, x^{\prime}\right)
$$

By carefully choosing the activation function $\sigma$, one can approximate a wide class of kernels [RR07]. Importantly, this reduces the cost of implementing kernel methods from $O\left(n^{2}\right)$ to $O(n p)$, which can be computationally advantageous when $n \gg p$.
- Lazy regime: More recently, it has been shown that in the infinite-width limit $p \rightarrow \infty$, under "standard" initialisation $a_{0, j}=O(1 / \sqrt{p})$, ${ }^{22}$ the (S)GD dynamics for the second-layer weights evolve much faster than those of the first layer [COB19; Lee+19]. As a consequence, the problem in eq. (1.9) becomes equivalent to kernel regression with
$$
\begin{equation*}
\hat{K}\left(x, x^{\prime}\right)=\frac{1}{p} \sum_{k=1}^{p} \sigma\left(\left\langle w_{0, k}, x\right\rangle\right) \sigma\left(\left\langle w_{0, k}, x^{\prime}\right\rangle\right)+\frac{\left\langle x, x^{\prime}\right\rangle}{p} \sum_{k=1}^{p} \sigma^{\prime}\left(\left\langle w_{0, k}, x\right\rangle\right) \sigma^{\prime}\left(\left\langle w_{0, k}, x^{\prime}\right\rangle\right) \tag{2.3}
\end{equation*}
$$
where the first term is the random features kernel introduced above, and the second term is known as the neural tangent kernel [JGH18]. Therefore, the simpler problem in eq. (2.1) has recently gained in popularity as a proxy for studying lazy two-layer neural networks.

\subsection*{2.1 Random features ridge regression}

As a starting point, we consider the random features ridge regression case, where $\ell(y, f(x))= (y-f(x))^{2}, r(a)=\|a\|_{2}^{2}$ and $w_{0, k} \sim_{i . i . d} \mu_{w}$. In this case, the problem in eq. (2.1) admits a closed form solution:
$$
\begin{align*}
\hat{a}_{\lambda}(X, y) & =\underset{a \in \mathbb{R}^{p}}{\arg \min } \sum_{i=1}^{n}\left(y_{i}-\left\langle a, \sigma\left(W_{0} x_{i}\right)\right\rangle\right)^{2}+\lambda\|a\|_{2}^{2} \\
& =\left(\Phi^{\top} \Phi+\lambda I_{p}\right)^{-1} \Phi^{\top} y \tag{2.4}
\end{align*}
$$
where we define the feature matrix $\Phi_{i k}=\sigma\left(\left\langle w_{0, k}, x_{i}\right)\right.$. Characterising the risk thus becomes a problem in random matrix theory, depending on both the feature matrix $\Phi$ and the labels $y$. We will work under the following assumptions:

Assumption 2.1.1 (Data). Assume the training data $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ is sampled as:
$$
\begin{equation*}
y_{i}=f_{\star}\left(x_{i}\right)+\varepsilon_{i}, \quad x_{i} \sim \mu_{x} \quad \text { i.i.d. } \tag{2.5}
\end{equation*}
$$

\footnotetext{
${ }^{22}$ This is known as the standard normalisation since it is the default normalisation on popular machine learning frameworks such as PyTorch and TensorFlow.
}
where $\mu_{x}$ is a distribution over $\mathbb{R}^{d}, f_{\star} \in L^{2}\left(\mu_{x}\right)$ and the noise $\varepsilon=y_{i}-f_{\star}(x)$ has zero mean $\mathbb{E}[\epsilon \mid x]=0$ and finite variance $\mathbb{E}\left[\epsilon^{2} \mid x\right]=\sigma^{2}<\infty$.

Remark 2.1.1. Assumption 2.1.1 are much more broader than the GMIM introduced in definition 1.3.2. Indeed, since the network features are random and independent from the low-dimensional structure of the multi-index model $\left(\left\langle w_{0, k}, w_{\star, l}=O\left(d^{-1 / 2}\right)\right.\right.$ for all $k \in[p], l \in[r])$, features $\varphi(x ; w)=\sigma(\langle w, x)$ are uncorrelated to $y$. Since the predictor in assumption 2.1.1 belongs to the column space of the features, it makes no difference to assume a particular structure on $f_{\star}$.

\subsection*{2.1.1 Deterministic equivalent}

The key technical idea in the analysis is to regard the feature matrix $\Phi$ as an empirical approximation of an operator on the Hilbert space $L^{2}\left(\mu_{x} \otimes \mu_{w}\right)$, where all relevant quantities in the problem can be diagonalised. This perspective allows us to draw on results from random operator theory to characterise the risk [KG00]. More precisely, we can associate to the features a Fredholm integral operator $\mathbb{T}: L^{2}\left(\mu_{w}\right) \rightarrow L^{2}\left(\mu_{x}\right)$ :
$$
\begin{equation*}
(\mathbb{T} h)(x)=\int \varphi(x ; w) h(w) \mu_{x}(\mathrm{~d} w) \tag{2.6}
\end{equation*}
$$

This is a compact operator, and therefore can be diagonalized:
$$
\begin{equation*}
\mathbb{T}=\sum_{m=1}^{\infty} \xi_{m} \phi_{m} \psi_{m}^{\star} \tag{2.7}
\end{equation*}
$$
where $\left(\xi_{m}\right)_{m \geq 1} \subseteq \mathbb{R}$ are the eigenvalues and $\left(\psi_{m}\right)_{k \geq 1}$ and $\left(\phi_{m}\right)_{k \geq 1}$ are orthonormal bases of $L^{2}\left(\mu_{x}\right)$ and $L^{2}\left(\mu_{w}\right)$, respectively:
$$
\begin{equation*}
\left\langle\psi_{m}, \psi_{m^{\prime}}\right\rangle_{L^{2}\left(\mu_{x}\right)}=\delta_{m m^{\prime}}, \quad\left\langle\phi_{m}, \phi_{m^{\prime}}\right\rangle_{L^{2}\left(\mu_{w}\right)}=\delta_{m m^{\prime}} \tag{2.8}
\end{equation*}
$$

Without loss of generality, we assume the eigenvalues are ordered in non-increasing absolute values $\left|\xi_{1}\right| \geq\left|\xi_{2}\right| \geq \ldots$, and for simplicity of presentation we assume that all eigenvalues are non-zero, i.e., $\operatorname{Ker}(\mathbb{T})=\{0\}$. Denote $\Sigma=\operatorname{diag}\left(\xi_{1}^{2}, \xi_{2}^{2}, \ldots\right) \in \mathbb{R}^{\infty \times \infty}$ the diagonal matrix of the squared eigenvalues. Similarly, since $f_{\star} \in L^{2}\left(\mu_{x}\right)$, it admits the following decomposition in $\left(\psi_{m}\right)_{k \geq 1}$ :
$$
\begin{equation*}
f_{\star}=\sum_{k \geq 1} \theta_{\star, m} \psi_{m} \tag{2.9}
\end{equation*}
$$

This decomposition effectively maps the non-linear problem in eq. (2.4) to a linear problem in an infinite dimensional Hilbert space. The question is then under which conditions on
$\psi_{m}, \phi_{m}$ and the eigenvalues $\xi_{m}$ we can carry a random matrix theory analysis. A set of sufficient conditions are the following.

Assumption 2.1.2 (Tail spread). There exists $\ell \in \mathbb{N}$ such that
$$
\begin{equation*}
p \xi_{\ell+1}^{2} \leq \frac{\lambda}{n} \sum_{m=\ell+1}^{\infty} \xi_{m}^{2} \tag{2.10}
\end{equation*}
$$

Assumption 2.1.3 (Concentration of the eigenfunctions). Denote the (infinite-dimensional) random vectors ${ }^{23} \psi:=\left(\xi_{m} \psi_{m}\right)_{m \geq 1}$ and $\phi:=\left(\xi_{m} \phi_{m}\right)_{m \geq 1}$. There exists a constant $\mathrm{C}_{x}>0$ such that for any deterministic p.s.d. matrix $A \in \mathbb{R}^{\infty \times \infty},{ }^{24}$ with $\operatorname{Tr}(\Sigma A)<\infty$, we have
$$
\begin{align*}
\mathbb{P}(|\langle\psi, A \psi\rangle-\operatorname{Tr}(\Sigma A)| & \left.\geq t \cdot\left\|\Sigma^{1 / 2} A \Sigma^{1 / 2}\right\|_{F}\right)  \tag{2.11}\\
\mathbb{P}(|\langle\phi, A \phi\rangle-\operatorname{Tr}(\Sigma A)| & \leq t \cdot \| \mathrm{C}_{x} \exp \left\{-t / \mathrm{C}_{x}\right\}  \tag{2.12}\\
1 / 2 & \left.A \Sigma^{1 / 2} \|_{F}\right) \\
& \leq \mathrm{C}_{x} \exp \left\{-t / \mathrm{C}_{x}\right\}
\end{align*}
$$

Assumption 2.1.2 is an assumption on the spread of the spectral tail. It essentially states that, relative to the scale $n p \lambda^{-1}$, the tail of the spectrum must not be dominated by single eigenvalues. It holds, for instance, in the power law case $\xi_{m}^{2} \propto m^{-\alpha}$ when $\alpha>1$ as soon as $\ell \gtrsim(\alpha-1) n p \lambda^{-1}$. Instead, Assumption 2.1.3 is a Hanson-Wright type inequality on the concentration of the eigenfunctions [Ver18]. It essentially states that the eigenfunctions behave as sub-Gaussian vectors.

Under these assumptions, it can be shown that the risk can be approximated by a deterministic equivalent.

Definition 2.1.1 (Risk deterministic equivalent). Given $\lambda>0$, a positive-definite operator $\Sigma \in \mathbb{R}^{\infty} \times \infty$ and $\theta_{\star} \in \mathbb{R}^{\infty}$, let $\nu_{2} \geq 0$ denote the unique solution of the following self-consistent equation:
$$
\begin{equation*}
1+\frac{n}{p}-\sqrt{\left(1-\frac{n}{p}\right)^{2}+4 \frac{\lambda}{p \nu_{2}}}=\frac{2}{p} \operatorname{Tr}\left(\Sigma\left(\Sigma+\nu_{2}\right)^{-1}\right), \tag{2.13}
\end{equation*}
$$

\footnotetext{
${ }^{23}$ Note that we can consider both $\psi$ and $\phi$ random elements of the Hilbert space $\ell_{2}$ with distribution induced by $x \sim \mu_{x}$ and $w \sim \mu_{w}$, where $\mathbb{E}\left[\psi \psi^{\top}\right]=\mathbb{E}\left[\phi \phi^{\top}\right]=\Sigma$ and $\operatorname{Tr}(\Sigma)<\infty$.
${ }^{24}$ In other words, a linear operator acting on an infinite-dimensional Hilbert space
}
and define the following short-hand:
$$
\begin{align*}
\nu_{1} & =\frac{\nu_{2}}{2}\left[1-\frac{n}{p}+\sqrt{\left(1-\frac{n}{p}\right)^{2}+4 \frac{\lambda}{p \nu_{2}}}\right] .  \tag{2.14}\\
\Upsilon\left(\nu_{1}, \nu_{2}\right) & =\frac{p}{n}\left[\left(1-\frac{\nu_{1}}{\nu_{2}}\right)^{2}+\left(\frac{\nu_{1}}{\nu_{2}}\right)^{2} \frac{\operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{2}\right)^{-2}\right)}{p-\operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{2}\right)^{-2}\right)}\right],  \tag{2.15}\\
\chi\left(\nu_{2}\right) & =\frac{\operatorname{Tr}\left(\Sigma\left(\Sigma+\nu_{2}\right)^{-2}\right)}{p-\operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{2}\right)^{-2}\right)} . \tag{2.16}
\end{align*}
$$

Then, the deterministic equivalent for the excess risk is given by:
$$
\begin{align*}
\mathrm{R}_{n, p}\left(\lambda, \theta_{\star}, \Sigma\right) & =\mathrm{B}_{n, p}\left(\lambda, \theta_{\star}, \Sigma\right)+\mathrm{V}_{n, p}(\lambda, \Sigma)  \tag{2.17}\\
\mathrm{B}_{n, p}\left(\lambda, \theta_{\star}, \Sigma\right) & =\frac{\nu_{2}^{2}}{1-\Upsilon\left(\nu_{1}, \nu_{2}\right)}\left[\left\langle\theta_{*},\left(\Sigma+\nu_{2}\right)^{-2} \theta_{*}\right\rangle+\chi\left(\nu_{2}\right)\left\langle\theta_{*}, \Sigma\left(\Sigma+\nu_{2}\right)^{-2} \theta_{*}\right\rangle\right]  \tag{2.18}\\
\mathrm{V}_{n, p}(\lambda, \Sigma) & =\sigma^{2} \frac{\Upsilon\left(\nu_{1}, \nu_{2}\right)}{1-\Upsilon\left(\nu_{1}, \nu_{2}\right)} \tag{2.19}
\end{align*}
$$

Note $\mathrm{R}_{n, p}\left(\lambda, \theta_{\star}, \Sigma\right)$ is a deterministic function depending only on the constants $n, p, \lambda$ and on $\Sigma$ and $\theta_{\star}$.

Theorem 2.1.1 ([DLM24], informal). Let $\mathcal{R}$ denote the excess risk associated with the minimiser $\hat{a}_{\lambda}$ of eq. (2.4):
$$
\begin{equation*}
\mathcal{R}\left(f_{\star}, X, W_{0}, \lambda, \sigma^{2}\right)=\mathbb{E}_{\varepsilon, x \sim \mu_{x}}\left[\left(f\left(x ; \hat{a}_{\lambda}, W_{0}\right)-f_{\star}(x)\right)^{2}\right] \tag{2.20}
\end{equation*}
$$

Then, for any $D>0$, under assumption 2.1.2 and 2.1.3, with probability $1-n^{-D}-p^{-D}, \mathcal{R}$ admits a deterministic equivalent $\mathrm{R}_{n, p} \in \mathbb{R}_{+}$:
$$
\begin{equation*}
\left|\mathcal{R}-\mathrm{R}_{n, p}\right|=\tilde{O}\left(n^{-1 / 2}+p^{-1 / 2}\right) \cdot \mathrm{R}_{n, p} \tag{2.21}
\end{equation*}
$$
where $\mathrm{R}_{n, p}\left(\lambda, \sigma^{2}, \theta_{\star}, \Sigma\right)$ is given by definition 2.1.1.
This theorem tell us that, as soon as $n, p$ are large, the risk, which is a function of the random quantities $W_{0}, X, y$ can be well approximated by a function of the deterministic quantities $\theta_{\star}, \Sigma$. For conciseness, we omit some technical formal details in the statement of the theorem, and refer the interested reader to [DLM24].

Theorem 2.1.1 is considerably more general than previous results in the literature. First, it extends the dimension-free results of [CM24] for well-specified ridge regression and [MS24] for kernel ridge regression (see $p \rightarrow \infty$ discussion below). Moreover, the deterministic equivalent recovers as particular cases the asymptotic results derived under proportional $n, p=\Theta(d)$ [MM22; Lou+21a; Sch+23] and polynomial $n, p=\Theta\left(d^{\kappa}\right)$ [Xia+22; HLM24;

AFP25] scaling.
Remark 2.1.2. We draw the attention of the reader to the following important features of theorem 2.1.1.
- It provides non-asymptotic approximation bounds that hold pointwise. In particular, it does not require probabilistic assumptions over the target function coefficients $\theta_{\star}$.
- It does not explicitly dependent on the feature map dimension $d$. However, it enters implicitly through $\theta_{\star}, \Sigma$.
- The approximation is multiplicative, and therefore relative to the scale of the risk. In particular, they hold even if $\mathrm{R}_{n, p} \asymp n^{-\gamma}$, allowing the study of scaling laws, which will be discussed in section 2.3.
- The bound depends on $\lambda^{-1}$ and $\lambda_{>\ell}^{-1}$. Following similar arguments as in [CM24; CM24], this assumption could be removed at the cost of worse rates $n^{-C}+p^{-C}$ with $C<1 / 2$.

Corollary 2.1.1 (Kernel limit). In the $p \rightarrow \infty$ limit both $\nu_{1}$ and $\nu_{2}$ converge to a single $\nu_{\mathrm{K}}$ which is the unique positive solution to the following self-consistent equation
$$
\begin{equation*}
n-\frac{\lambda}{\nu_{\mathrm{K}}}=\operatorname{Tr}\left(\Sigma\left(\Sigma+\nu_{\mathrm{K}}\right)^{-1}\right) \tag{2.22}
\end{equation*}
$$

Moreover, the bias eq. (2.18) and variance eq. (2.19) terms simplify to:
$$
\begin{equation*}
\mathrm{B}_{\mathrm{K}, n}\left(\theta_{*}, \lambda\right)=\frac{\nu_{\mathrm{K}}^{2}\left\langle\theta_{*},\left(\Sigma+\nu_{\mathrm{K}}\right)^{-2} \theta_{*}\right\rangle}{1-\frac{1}{n} \operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{\mathrm{K}}\right)^{-2}\right)}, \quad \mathrm{V}_{\mathrm{K}, n}(\lambda)=\sigma^{2} \frac{\operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{\mathrm{K}}\right)^{-2}\right)}{n-\operatorname{Tr}\left(\Sigma^{2}\left(\Sigma+\nu_{\mathrm{K}}\right)^{-2}\right)} \tag{2.23}
\end{equation*}
$$

We denote the corresponding test error $\mathrm{R}_{\mathrm{K}, n}\left(\theta_{*}, \lambda\right)=\mathrm{B}_{\mathrm{K}, n}\left(\theta_{*}, \lambda\right)+\mathrm{V}_{\mathrm{K}, n}(\lambda)$.
Note that eq. (2.19) exactly agrees with the dimension-free deterministic equivalents for kernel methods from [CM24; MS24].

Remark 2.1.3 (Degrees-of-freedom). The quantities appearing the the expressions of eq. (2.25) are known as degrees-of-freedom [CD07]:
$$
\begin{equation*}
\mathrm{df}_{1}(\nu)=\operatorname{Tr}\left\{\Sigma(\Sigma+\nu)^{-1}\right\}, \quad \mathrm{df}_{2}(\nu)=\operatorname{Tr}\left\{\Sigma^{2}(\Sigma+\nu)^{-2}\right\} \tag{2.24}
\end{equation*}
$$

The degrees-of-freedom can be seen as a "soft count" of how many eigenvalues are larger than the parameter $\nu$, since eigenvalues $\xi_{m}^{2} \ll \nu$ contribute to the trace, while eigenvalues $\xi_{m}^{2} \gg \nu$ are shrank. With this notation, we can rewrite:
$$
\begin{equation*}
\mathrm{B}_{\mathrm{K}, n}\left(\theta_{*}, \lambda\right)=\frac{\nu_{\mathrm{K}}^{2}\left\langle\theta_{*}, \Sigma\left(\Sigma+\nu_{\mathrm{K}}\right)^{-2} \theta_{*}\right\rangle}{1-\frac{1}{n} \mathrm{df}_{2}\left(\nu_{\mathrm{K}}\right)}, \quad \mathrm{V}_{\mathrm{K}, n}(\lambda)=\sigma^{2} \frac{\mathrm{df}_{2}\left(\nu_{\mathrm{K}}\right)}{n-\mathrm{df}_{2}\left(\nu_{\mathrm{K}}\right)} \tag{2.25}
\end{equation*}
$$
where $\nu_{\mathrm{K}}$ is the unique solution of $n-\lambda / \nu=\mathrm{df}_{1}(\nu)$. Comparing these expressions to eqs. (2.18) and (2.19) give an interesting interpretation of quantities appearing in the RF deterministic equivalent. Indeed, the variance in the RF case is controlled by $\Upsilon$, which contains not only $\mathrm{df}_{2}$ (as in the kernel case) but an additional term due to the additional randomness of $W_{0}$. Similarly, the bias term also contains an additional term due to the variance of $W_{0}$, given by $\chi\left(\nu_{2}\right)$. We refer the reader to [Lou+22] for a detailed discussion how to decompose the variance contribution of $W_{0}$ with respect to the other sources of randomness in the problem.

Finally, the second limit of interest is the $n \rightarrow \infty$ where data is abundant. In this case, the empirical risk eq. (1.4) converge to the population risk, and therefore the bottleneck in the risk is given by the capacity of the random feature class to approximate the target $f_{\star}$.

Corollary 2.1.2 (Approximation limit). In the $n \rightarrow \infty$ limit, we have $\nu_{1} \rightarrow 0$ and $\nu_{2} \rightarrow \nu_{\mathrm{A}}$ satisfying the following simplified self-consistent equation:
$$
\begin{equation*}
p=\operatorname{Tr}\left(\Sigma\left(\Sigma+\nu_{\mathrm{A}}\right)^{-1}\right) . \tag{2.26}
\end{equation*}
$$

Moreover, the bias eq. (2.18) and variance eq. (2.19) terms simplify to:
$$
\begin{equation*}
\mathrm{B}_{\mathrm{A}, p}\left(\theta_{*}\right)=\nu_{\mathrm{A}}\left\langle\theta_{*},\left(\Sigma+\nu_{\mathrm{A}}\right)^{-1} \theta_{*}\right\rangle, \quad \mathrm{V}_{\mathrm{A}, n}=0 \tag{2.27}
\end{equation*}
$$

We denote the risk in this case $\mathrm{R}_{\mathrm{A}, p}\left(\theta_{*}\right)=\mathrm{B}_{\mathrm{A}, p}\left(\theta_{*}\right)$, which as expected does not depend on $\lambda$.

\subsection*{2.1.2 Intuition}

As previously hinted, the key intuition behind theorem 2.1.1 is to regard the feature matrix as the empirical version of an infinite dimensional Fredholm operator. To see this more precisely, consider again the diagonalisation of the feature map in a basis of $L^{2}\left(\mu_{x} \otimes \mu_{w}\right)$ :
$$
\begin{equation*}
\varphi(x ; w)=\sum_{m=1}^{\infty} \xi_{m} \phi_{m}(w) \psi_{m}(x)^{*} \tag{2.28}
\end{equation*}
$$

Defining the "matrices" $U \in \mathbb{R}^{n \times \infty}$ and $V \in \mathbb{R}^{p \times \infty}$ with components:
$$
\begin{equation*}
U_{i m}=\psi_{m}\left(x_{i}\right), \quad V_{k m}=\phi_{m}\left(w_{k}\right) \tag{2.29}
\end{equation*}
$$

The feature matrix $\Phi \in \mathbb{R}^{n \times p}$ can be re-written as $\Phi=U \Lambda V^{\top}$, where $\Lambda=\operatorname{diag}\left(\xi_{m}\right)$. Under the assumptions in the problem, the matrices $U, V$ behave similar to a Gaussian matrices with rank $n$ and $p$, respectively. For instance, since $x_{i} \sim \mu_{x}$ are independently sampled, $U$ is close
to left-orthogonal due to the law of large numbers:
$$
\begin{equation*}
\left(U^{\top} U\right)_{m m^{\prime}}=\sum_{i=1}^{n} \psi_{m}\left(x_{i}\right) \psi_{m^{\prime}}\left(x_{i}\right) \sim n\left(\delta_{m m^{\prime}}+O\left(n^{-1 / 2}\right)\right) \tag{2.30}
\end{equation*}
$$

On the other hand, assumption 2.1.3 on concentration of quadratic forms implies it behaves similarly to a Gaussian matrix on the right-side. Although heuristic, this intuition is exact: the expression in theorem 2.1.1 can be derived by pretending $U, V$ are Gaussian matrices and following standard random matrix theory arguments for Wishart matrices.

This is an instance of Gaussian universality, which will be discussed in more detail in section 2.5.1.

\subsection*{2.1.3 Comparison with high-dimensional ridge regression}

The formulas in definition 2.1.1 bear close resemblance with a the formulas for the classical random design analysis of ridge regression in the proportional regime. Indeed, this connection can provide an useful intuition for this result.

Consider the standard well-specified ridge regression problem, where we are interested in studying the performance of the linear predictor $f(x ; \beta)=\left\langle\hat{\beta}_{\lambda}, x\right\rangle$ with $\hat{\beta}_{\lambda} \in \mathbb{R}^{d}$ :
$$
\begin{equation*}
\hat{\beta}_{\lambda}(X, y)=\left(X^{\top} X+\lambda I_{d}\right)^{-1} X^{\top} y \tag{2.31}
\end{equation*}
$$
for data $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ drawn according to:
$$
\begin{equation*}
y_{i}=\left\langle\beta_{\star}, x_{i}\right\rangle+\varepsilon_{i}, \quad x_{i} \sim \mu_{x} \tag{2.32}
\end{equation*}
$$
where $\mathbb{E}\left[\varepsilon_{i} \mid x\right]=0$ and $\mathbb{E}\left[\varepsilon_{i}^{2}\right]=\sigma^{2}<\infty$. Opening up the expressions, it is easy to show that the excess risk admits the following bias-variance decomposition:
$$
\begin{equation*}
\mathcal{R}\left(\beta_{\star}, X, \lambda, \sigma^{2}\right)=\mathbb{E}_{\varepsilon, x \sim \mu_{x}}\left[\left(\left\langle\hat{\beta}_{\lambda}, x\right\rangle-\left\langle\beta_{\star}, x\right\rangle\right)^{2}\right]=\mathcal{B}\left(\beta_{\star}, X, \lambda\right)+\mathcal{V}\left(X, \lambda, \sigma^{2}\right) \tag{2.33}
\end{equation*}
$$
where:
$$
\begin{align*}
& \mathcal{B}\left(\beta_{\star}, X, \lambda\right)=\lambda^{2}\left\langle\beta_{\star},\left(X^{\top} X+\lambda I_{d}\right)^{-1} \Sigma\left(X^{\top} X+\lambda I_{d}\right)^{-1} \beta_{\star}\right\rangle  \tag{2.34}\\
& \mathcal{V}\left(X, \lambda, \sigma^{2}\right)=\sigma^{2} \operatorname{Tr}\left\{X^{\top} X\left(X^{\top} X+\lambda I_{d}\right)^{-2} \Sigma\right\} \tag{2.35}
\end{align*}
$$
where $\Sigma=\mathbb{E}\left[x x^{\top}\right]$. The high-dimensional asymptotics of eq. (2.34) has been studied by several works in the literature, under various assumptions on the covariate distribution $\mu_{x}$, target weights $\beta_{\star} \in \mathbb{R}^{d}$ and covariance $\Sigma \in \mathbb{R}^{d \times d}$, see for example [DW18; WX20; Lou+21a; Has+22; Bac24]. For concreteness, consider Proposition 4.1 from [Bac24].

Proposition 2.1.1 ([Bac24]). Assume the following assumptions hold in the high-dimensional limit $d \rightarrow \infty$ :
- $x_{i}=\Sigma^{1 / 2} z_{i}$ with $z_{i}$ i.i.d., zero mean, unit variance sub-Gaussian random variables and $\Sigma=\sum_{j=1}^{d} \tau_{j} v_{j} v_{j}^{\top}$ with non-increasing $\tau_{j}>0$ and $\sigma_{1}=\|\Sigma\|_{\text {op }}<\infty$
- The empirical spectral measure $1 / d \sum_{j=1}^{d} \delta_{\tau_{j}}$ converge to a compactly supported probability density $\rho$ on $\mathbb{R}_{+}$.
- $\left\|\beta_{\star}\right\|_{2}<\infty$ and $\sum_{j=1}^{d}\left\langle v_{j}, \beta_{\star}\right\rangle \delta_{\tau_{j}}$ converge to a measure with bounded mass.

Then, in the proportional limit where $n, d \rightarrow \infty$ with $n=\Theta(d)$ :
$$
\begin{equation*}
\mathcal{R}\left(\beta_{\star}, X, \lambda, \sigma^{2}\right) \xrightarrow{\text { a.s. }} \mathrm{R}_{\mathrm{prop}}=\mathrm{B}_{\mathrm{prop}}+\mathrm{V}_{\mathrm{prop}} \tag{2.36}
\end{equation*}
$$
where:
$$
\begin{align*}
& \mathrm{B}_{\mathrm{prop}}\left(\beta_{\star}, \Sigma, \lambda, \gamma\right)=\frac{\nu(\lambda)^{2}\left\langle\beta_{\star}, \Sigma\left(\Sigma+\nu(\lambda) I_{d}\right)^{-2} \beta_{\star}\right\rangle}{1-\frac{1}{n} \operatorname{Tr}\left\{\Sigma^{2}\left(\Sigma+\nu(\lambda) I_{d}\right)^{-2}\right\}}  \tag{2.37}\\
& \mathrm{V}_{\mathrm{prop}}\left(\Sigma, \lambda, \sigma^{2}, \gamma\right)=\sigma^{2} \frac{\operatorname{Tr}\left\{\Sigma^{2}\left(\Sigma+\nu(\lambda) I_{d}\right)^{-2}\right\}}{n-\operatorname{Tr}\left\{\Sigma^{2}\left(\Sigma+\nu(\lambda) I_{d}\right)^{-2}\right\}} \tag{2.38}
\end{align*}
$$
with $\nu(\lambda) \in \mathbb{R}_{+}$the unique solution of the following self-consistent equation:
$$
\begin{equation*}
n-\frac{\lambda}{\nu}=\operatorname{Tr}\left\{\Sigma\left(\Sigma+\nu I_{d}\right)^{-1}\right\} \tag{2.39}
\end{equation*}
$$

Note that even though we write the bias and variance terms as a function of the diverging dimensions $n, d$ and the high-dimensional objects $\beta_{\star}$ and $\Sigma$, all the quantities involved in the above expression are finite. For example,
$$
\begin{equation*}
\frac{1}{n} \operatorname{Tr}\left\{\Sigma^{2}\left(\Sigma+\nu I_{d}\right)^{-2}\right\} \rightarrow \gamma \int \rho(\mathrm{d} \tau) \frac{\tau^{2}}{(\tau+\nu)^{2}} \tag{2.40}
\end{equation*}
$$

Therefore, the expressions in eqs. (2.37) and (2.38) could be written only as a function of scalar quantities. However, for the sake of comparison, it is useful to write them in this way.

Remark 2.1.4 (Comparison with KRR). Note that the equations are almost identical to the kernel ridge regression deterministic equivalent from corollary 2.1.1. The only difference is the presence of an additional $\Sigma$ in enumerator of the bias:
$$
\begin{equation*}
\left\langle\beta_{\star}, \Sigma(\Sigma+\nu)^{-2} \beta_{\star}\right\rangle \quad \text { vs. } \quad\left\langle\theta_{\star},(\Sigma+\nu)^{-2} \theta_{\star}\right\rangle \tag{2.41}
\end{equation*}
$$

This can be understood from the fact that the covariate $x_{i}$ plays the role of the kernel features in KRR. Indeed, in KRR we decomposed the target function as a linear combination in the
basis $\left(\psi_{m}\right)_{m \geq 0}$ of $L^{2}\left(\mu_{x}\right)$, and not in the feature basis $f_{\star}(x)=\left\langle\theta_{\star}, x_{i}\right\rangle$ as we did in the ridge regression case. Therefore, a one-to-one identification is given by $\theta_{\star}=\Sigma^{1 / 2} \beta_{\star}$.

The fact that the high-dimensional deterministic equivalents agree exactly with the non-asymptotic is remarkable but intuitive. Indeed, ridge regression is equivalent to a linear kernel, and the sub-Gaussian assumption on the covariates implies assumption 2.1.3.

\subsection*{2.2 The double descent phenomenon}

As motivated in Section 1.2, an important observation in modern deep learning practice is that overparametrised neural networks can achieve small excess risk even while interpolating the training data.

This behaviour contrasts with the traditional view in statistics, according to which increasing the number of parameters beyond a certain point leads to overfitting and consequently a degradation of risk. This intuition is formalised in the bias-variance trade-off, commonly taught in introductory statistics: a model should be expressive enough to capture the underlying signal, but not so flexible that it fits the noise [Jam+13]. The empirical observation that neural networks can generalise while overfitting the training data defies this picture, while also challenging complexity based statistical learning bounds such as theorem 1.2.2 [GBD92; Zha+16].

Instead, the deterministic equivalent from theorem 2.1.1 give us access to an exact characterisation of the excess risk for the two-layer neural network at initialisation. As a first application of this result, we can study the exact dependence of the bias and variance terms on the network width $p$, as well as how it depends on the geometry of the data distribution.

To study the empirical risk interpolator, consider the ridgeless limit where $\lambda \rightarrow 0^{+}$. In this limit, the ridge estimator reduces to the ordinary least squares estimator:
$$
\begin{equation*}
\hat{a}_{\mathrm{ols}}(X, y)=\Phi^{\dagger} y \tag{2.42}
\end{equation*}
$$
where $\Phi^{\dagger} \in \mathbb{R}^{p \times n}$ denotes the Moore-Penrose inverse of $\Phi \in \mathbb{R}^{n \times p}$.
There are two regimes of interest:
- Underparametrised regime $(n>p)$ : In this case, $\nu_{1}=0$ and $\nu_{2}$ satisfies $\operatorname{Tr}\{\Sigma(\Sigma+ \left.\left.\nu_{2}\right)^{-1}\right\}=p$. It follows that $\Upsilon=n / p$, and we can simplify the deterministic equivalent for the bias and variance:
$$
\begin{equation*}
\mathrm{B}_{n>p}=\frac{n}{n-p} \nu_{2}\left\langle\theta_{\star},\left(\Sigma+\nu_{2}\right)^{-1} \theta_{\star}\right\rangle, \quad \mathrm{V}_{n>p}=\sigma^{2} \frac{p}{n-p} \tag{2.43}
\end{equation*}
$$

Interestingly, the variance coincides exactly with that of well-specified ordinary least squares in the classical regime $n>p$. It is a monotonically increasing function of $p$
for $p<n$, diverging precisely at $p=n$. By contrast, the bias is not monotonic in $p$ : while the factor $\frac{n}{n-p}$ increases with $p$, the term $\nu_{2}\left\langle\theta_{\star},\left(\Sigma+\nu_{2}\right)^{-1} \theta_{\star}\right\rangle$ decreases, with the rate of decay governed by $\theta_{\star, m}$ and $\xi_{m}^{2}$ (the faster these decay, the faster this term decreases).
- Overparametrised regime ( $n<p$ ): In this regime, we have $\nu_{1} / \nu_{2}=1-n / p>0$, with $\nu_{2}$ determined by the condition $\operatorname{Tr}\left\{\Sigma\left(\Sigma+\nu_{2}\right)^{-1}\right\}=n$. Notably, $\nu_{2}$ does not depend on the width $p$. The expressions for the bias and variance do not simplify further, but one can show that the risk starts from the peak $\mathrm{R}_{n, p} \sim(p-n)^{-1}$ as $p \rightarrow n^{-}$and then decreases monotonically with $p$, eventually reaching the plateau value given by the kernel limit described in corollary 2.1.1.

The increasing behaviour of the variance and the decreasing behaviour of the bias as the width $p$ grows are consistent with the classical bias-variance trade-off. What is more unusual, however, is that the bias itself begins to increase through the variance-like factor $\frac{n}{n-p}$ once $p$ approaches $n$. This unexpected behaviour of the bias can be traced back to an additional source of variance induced by the randomness of the weights $W_{0}$. A finer bias-variance decomposition, which separates these contributions, makes this point explicit; see $[\mathrm{dAs}+20$; AP20; LD21; Lou+22] for detailed discussions.

The divergence of the excess risk at $n=p$ is referred to as the interpolation peak. It occurs exactly at the transition where the linear system $y=\Phi a$ changes from being overdetermined (no exact solution) to underdetermined (infinitely many solutions), with a unique solution $\hat{a}_{\text {ols }}=\Phi^{-1} y$ at the critical point $n=p$. This is the point with largest variance, and indeed can be mitigated by properly regularising the problem [KH91; Nak+21b].

Finally, the second descent in the overparametrised region ( $p>d$ ) is known as the double descent phenomenon [Bel+19]. Early works on exact asymptotics for linear regression already observed a second descent [ $\mathrm{Opp}+90 ; \mathrm{KH} 91$ ], but in that setting the minimum error occurs before interpolation ( $p<n$ ), consistent with the classical bias-variance trade-off. By contrast, empirical studies have shown that neural networks can continue to improve their performance even beyond the interpolation peak [GBD92; Spi+19; Nak+21a], a behaviour referred to as benign overfitting.

Interestingly, both behaviours are captured by the two-layer network with fixed first layer weights, and depend on the interaction between the data distribution and the network architecture, here parametrised by $\theta_{\star}, \sigma^{2}$, and $\Sigma$. In particular, the location of the first minimum is controlled by the rate of decay of $\Sigma$ and $\theta_{\star}$, which control how easy is the task. Figure 2.1 illustrates these two scenarios for a task with $\theta_{\star}=e_{1}$ and $\sigma^{2}=0.01$. With a fast-decaying spectrum $\xi_{m}^{2}=2^{-m}$, the risk is minimised before interpolation ( $p<n$ ), and performance deteriorates afterwards, corresponding to malign overfitting. By contrast, with a slowly decaying spectrum $\xi_{m}^{2}=m^{-1.2}$, we observe benign overfitting, where the best risk

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-044.jpg?height=714&width=864&top_left_y=212&top_left_x=555}
\captionsetup{labelformat=empty}
\caption{Figure 2.1: Excess risk $\mathrm{R}_{n, p}$ as a function of the network width $p$ for $n=100, \sigma^{2}=0.01$ and $\theta_{\star}=e_{1}$. The orange curve shows a malign overfitting case with fast decaying spectrum $\xi_{m}^{2}=2^{-m}$, while the blue curve shows a benign overfitting case with slow decaying spectrum $\xi_{m}^{2}=m^{-1.2}$.}
\end{figure}
is achieved in the kernel regime $p \rightarrow \infty$. For a detailed discussion on the criteria for benign overfitting in linear models, see [Bar+20; CM24].

\subsection*{2.3 Scaling laws}

A classical question in learning theory is to determine how quickly the excess risk converges to its asymptotic value as $n \rightarrow \infty$. The convergence rate depends critically on both the hypothesis class and the structure of the data. In the setting of random features regression, this rate is governed by a trade-off between the regularity of the target function $f_{\star}$ and the expressivity of the random features kernel. Concretely, it is determined by the relative decay of the spectrum of the operator in eq. (2.7) and of the target coefficients $\theta_{\star}$ when expanded in its eigenfunction basis, eq. (2.9).

Recall that as long as the Fredholm operator $\mathbb{T}$ is full rank ( $\xi_{m}^{2}>0$ for all $m \geq 0$ ), the RKHS $\mathcal{H}=\operatorname{Im}(\mathbb{T})$ spanned by the $p \rightarrow \infty \mathrm{RF}$ kernel is dense in $L^{2}\left(\mu_{x}\right)$ (i.e. it is a universal approximator). From a functional-analytic perspective, the relative decay therefore quantifies the "size" of $\mathcal{H}$ within $L^{2}\left(\mu_{x}\right)$. See [Bac17b] for further discussion of this viewpoint.

Instead of studying specific target functions and kernel, it is common to study a family of problems parametrised by a given relative decay of these quantities. A classical setup in

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-045.jpg?height=664&width=652&top_left_y=191&top_left_x=751}
\captionsetup{labelformat=empty}
\caption{Figure 2.2: (Left) Illustration of the source condition, where the spaces $\mathcal{H}^{2 r}$ corresponding to functions with finite $\left\|\Sigma^{r} \theta_{\star}\right\|<\infty$ are nested in an increasing order $\mathcal{H}^{3} \subset \mathcal{H}^{2} \subset \mathcal{H} \subset L^{2}\left(\mu_{x}\right)$.}
\end{figure}
this direction are the source and capacity conditions [CD07]:
$$
\begin{align*}
\operatorname{Tr} \Sigma^{1 / \alpha} & <\infty  \tag{Capacity}\\
\left\|\Sigma^{r} \theta_{\star}\right\|_{L^{2}\left(\mu_{x}\right)} & <\infty \tag{Source}
\end{align*}
$$
where $\alpha>1$ and $r \geq 0$. Note these conditions are equivalent to a power-law assumption on the decay of the eigenvalues and target coefficients, i.e. there exists constants $C_{1}, C_{2}$ such that:
$$
\begin{equation*}
\xi_{m}^{2}=C_{1} m^{-\alpha}, \quad \theta_{*, m}=C_{2} m^{-\frac{1+2 \alpha r}{2}} \tag{2.44}
\end{equation*}
$$

Note that the larger $r$, the faster de target coefficients decay, meaning that the easier it is to express it with the kernel. In particular, for $r<\frac{1}{2}$ we have $f_{\star} \notin \mathcal{H}$ while for $r \geq \frac{1}{2}$ we have $f_{\star} \in \mathcal{H}$, see fig. 2.2 for an illustration. A similar role is played by the capacity exponent $\alpha>1$ : the faster is the decay of the kernel eigenvalues, the larger is the kernel capacity. An alternative and useful picture is to think of $\alpha$ as controlling the effective dimension of the kernel feature space [Zha05]. This can be made quantitative through the lens of the degree-of-freedom $\mathrm{df}_{1}(\nu)$ introduced in eq. (2.24), which can be seen as a measure of the effective dimension of the feature space. Then, the source condition is equivalent to $\mathrm{df}_{1}(\nu) \leq C \nu^{-1 / \alpha}$, i.e. the larger $\alpha>0$, the smaller the effective dimension of the RKHS.

Recent empirical studies in deep learning have shown that the large-scale performance of neural networks often follows a scaling-law relationship with the number of samples, model size, and computational budget [Kap+20; Hes+17]. These neural scaling laws have had a major impact on practice, as they provide a principled way to scale up small models (for instance, those used in fine-tuning) while avoiding performance bottlenecks - such as oversizing a

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-046.jpg?height=650&width=936&top_left_y=212&top_left_x=513}
\captionsetup{labelformat=empty}
\caption{Figure 2.3: Different decays for the excess risk for different values of $n$ and different regularization $\lambda=\Theta\left(n^{-\ell-1}\right)$ decays, at given noise variance $\sigma \geq 0$. The red solid line represents the noise-induced crossover line, separating the effectively noiseless regime (green and blue) on its left from the effectively noisy regime (red and orange) on its right. Any KRR experiment at fixed regularization decay $\ell$ (corresponding to drawing a horizontal line at ordinate $\ell$ ) crosses the crossover line if $\ell>\alpha /(1+2 \alpha(r \wedge 1))$. The corresponding learning curve will accordingly exhibit a crossover from a fast decay (noiseless regime) to a slow decay (noisy regime). Plot from [Cui+21].}
\end{figure}
model when limitations actually stem from data or compute.
Neural scaling laws have sparked renewed interest in the deep learning theory community in the classical literature on kernel source and capacity conditions. Building on the connection between kernels and neural networks discussed in chapter 2, several recent works have examined these laws through a kernel lens [MRS22; Bah+24; AZP24; BAP24; Paq+24; Lin+24]. As we will see, key features of the observed neural scaling laws - such as the tradeoffs between model and sample complexity - are captured by random features regression.

\subsection*{2.3.1 Kernel ridge regression rates}

As a starting point, consider the kernel limit where $p \rightarrow \infty$. The excess risk rates under the source and capacity conditions in eq. (2.44) can be obtained from corollary 2.1.1.

Theorem 2.3.1 (KRR excess risk rates, [Cui+21]). Under source and capacity conditions eq. (2.44) and regularisation scaling $\lambda=\Theta\left(n^{-\ell-1}\right)$, the deterministic equivalent eq. (2.17) rate is given by:
$$
\begin{equation*}
\mathrm{R}_{\mathrm{K}, n}\left(\sigma^{2}, \alpha, r, \ell\right)=\Theta\left(n^{-2 \alpha\left(\frac{\ell}{\alpha} \wedge 1\right)(r \wedge 1)}+\sigma^{2} n^{-1+\left(\frac{\ell}{\alpha} \wedge 1\right)}\right) \tag{2.45}
\end{equation*}
$$

We refer the interested reader to [Cui+21] for a derivation of these rates from corollary 2.1.1. Theorem 2.3.1 is best summarised in a diagram, see fig. 2.3. We can distinguish

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-047.jpg?height=488&width=1428&top_left_y=191&top_left_x=370}
\captionsetup{labelformat=empty}
\caption{Figure 2.4: Excess risk for KRR under source and capacity conditions as a function of the number of samples. (Left) Cross-over between the green and red (plateau) regions in the weakly regularisation regime $\ell>\alpha$. (Right) Cross-over between the blue and orange (plateau) regions in the strongly regularisation regime $\ell<\alpha$. Solid lines correspond to the theoretical prediction of theorem 2.3.1 and points are simulations conducted using the python scikit-learn KernelRidge package [Ped+11]. Dashed lines represent the slopes predicted by eq. (2.46), with the colours in correspondence to the regime from fig. 2.3. Plot from [Cui+21]}
\end{figure}
four different regimes, with cross-overs between bias-dominated and variance-dominated rates.
- Weak regularisation $\ell \geq \alpha$ (green and red regions),
$$
\begin{equation*}
\mathrm{R}_{\mathrm{K}, n}=\Theta\left(\max \left(\sigma^{2}, n^{-2 \alpha(r \wedge 1)}\right)\right) . \tag{2.46}
\end{equation*}
$$

The excess error transitions from a fast decay $2 \alpha(r \wedge 1)$ (green region in fig. 2.3 and green dashed line in fig. 2.4 (left) to a plateau (red region in fig. 2.3 and red dashed line in fig. 2.4 (left) with no decay as $n$ increases. This corresponds to a crossover from the green region to the red region in the phase diagram fig. 2.3.
- Strong regularisation $\ell \leq \alpha$ (blue and orange regions),
$$
\begin{equation*}
\mathrm{R}_{\mathrm{K}, n}=\Theta\left(\max \left(\sigma^{2}, n^{1-2 \ell \min (\mathrm{r}, 1)-\frac{\ell}{\alpha}}\right) n^{\frac{\ell-\alpha}{\alpha}}\right) . \tag{2.47}
\end{equation*}
$$

The excess error transitions from a fast decay $2 \ell(r \wedge 1)$ (blue region in fig. 2.3) to a slower decay $(\alpha-\ell) / \alpha$ (orange region in fig. 2.3) as $n$ is increased and the effect of the additive noise kicks in, see fig. 2.4 (right). The crossover disappears for too slow decays $\ell \leq \alpha /(1+2 \alpha(r \wedge 1))$, as the regularization $\lambda$ is always sufficiently large to completely mitigate the variance. This corresponds to the max in (2.47) being realized by its second argument for all $n$.

An important curve in the diagram of fig. 2.3 is given by the optimal choice of regularisation, i.e. the value $\ell_{\star}$ leading to fastest decreasing of the excess risk.

Corollary 2.3.1 (Optimal KRR rates). The optimal excess risk rates achieved by the KRR under source and capacity conditions eq. (2.44) and regularisation $\lambda=\Theta\left(n^{-\ell-1}\right)$ are given by:
- Noiseless rate: If $n \ll \sigma^{-\frac{1}{\alpha(r \wedge 1)}}$, any $\ell_{\star} \in(\alpha, \infty)$ yields excess error decay
$$
\begin{equation*}
\mathrm{R}_{\mathrm{K}, n}=\Theta\left(n^{-2 \alpha(r \wedge 1)}\right) \tag{2.48}
\end{equation*}
$$

This corresponds to the vertical red line (—) in fig. 2.3.
- Noisy rate: If $n \gg \sigma^{-\max \left(2, \frac{1}{\alpha(r \wedge 1)}\right)}$, then there exists an unique optimal regularisation scale $\ell^{\star}=\frac{\alpha}{1+2 \alpha(r \wedge 1)}$ yielding the minimax excess risk rates:
$$
\begin{equation*}
\mathrm{R}_{\mathrm{K}, n}=\Theta\left(n^{-\frac{2 \alpha(r \wedge 1)}{1+2 \alpha(r \wedge 1)}}\right) . \tag{2.49}
\end{equation*}
$$

This corresponds to the red curve in fig. 2.3.
Remark 2.3.1 (Relationship with literature). Theorem 2.3.1 and corollary 2.3.1 encompasses some known rates in the kernel ridge regression literature.
- The optimally regularised noisy rate in eq. (2.49) corresponding to the $n \rightarrow \infty$ asymptotic (purple dot in fig. 2.4) is the well-known rate from Caponnetto and De Vito [CD07]. This is also the minimax rate under linear hypothesis and source condition $r>1 / 2$. Curiously, corollary 2.3.1 shows the existence of a faster, noiseless rate at low sample complexity. Therefore, the optimal decay for the excess risk exhibits a crossover from a fast decay $2 \alpha(r \wedge 1)$ — corresponding to, effectively, the optimal rates expected in a "noiseless" situation - to a slower decay $2 \alpha(r \wedge 1) /(1+2 \alpha(r \wedge 1))$ corresponding to the classical "noisy" optimal rate. This is illustrated in fig. 2.5 where the two rates are observed in succession for the same data as the number of points is increased.
- The nomenclature "noiseless" is motivated by [SGW20b; BCP20b], who obtained these rates in a noiseless data setting.

Note that in all scenarios (whether with fixed or optimal regularisation) one observes a cross-over from an effectively noiseless regime (green or blue in fig. 2.4) to an effectively noisy regime (red or orange in fig. 2.4), depending on the amount of data available. Importantly, although noise is present in the green and blue "noiseless" regimes, its effect is not felt, and the learning curves follow noiseless rates. In fact, if the noise level is small, the classical noisy rates may only appear once an astronomical amount of data is available. Intuitively, for small sample sizes $n$ low-variance directions of the feature space are used to overfit the noise, while the high-variance directions are accurately captured. In these noiseless regions, the excess

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-049.jpg?height=862&width=1218&top_left_y=717&top_left_x=475}
\captionsetup{labelformat=empty}
\caption{Figure 2.5: Excess risk as a function of the number of samples, under optimal regularisation $\lambda_{\star}=\Theta\left(n^{-\ell_{\star}}\right)$. Solid lines correspond to the predictions from corollary 2.1.1. Points are simulations conducted with the python scikit-learn KernelRidge package [Ped+11]. In simulations, the best $\lambda^{\star}$ was determined using python scikit-learn GridSearchCV cross validation package [Ped+11]. Note that because cross validation is not adapted to small training sets, a few discrepancies are observed for smaller $n$. Dashed lines represent the slopes predicted by corollary 2.3.1, with the colours in correspondence to the regimes in fig. 2.4. (Top) excess error. (Bottom) Optimal $\lambda_{\star}$. Note the noiseless case has $\lambda_{\star}=0$. Plot from [Cui+21]}
\end{figure}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-050.jpg?height=716&width=1435&top_left_y=191&top_left_x=267}
\captionsetup{labelformat=empty}
\caption{Figure 2.6: Excess error rate $\gamma$ in the noisy regime $n \gg \sigma^{-1 /\left(\gamma_{\mathrm{B}}(\ell, q)-\gamma_{\mathrm{v}}(\ell, q)\right)}$ as a function of ( $\ell, q$ ) given by theorem 2.3.2. for $r \geq 1 / 2$ (Left) and $r \in[0,1 / 2)$ (Right). The explicit crossover points $\ell_{\star}, q_{\star}, \hat{q}$ are defined in eq. (2.53) as a function of the source $r$ and capacity $\alpha$ exponents. Plot from [DLM24].}
\end{figure}
error is therefore dominated by a fast decay. This phenomenon, where the noise variance is diluted over the dimensions of lesser importance, is connected to benign overfitting [Bar+20; TB23].

\subsection*{2.3.2 Random features ridge regression rates}

Although more involved, a similar analysis can be carried over on the deterministic equivalent of the random features excess risk from theorem 2.1.1.

Theorem 2.3.2 (RFRR excess risk rates). Under source and capacity conditions eq. (2.44), regularisation $\lambda=\Theta\left(n^{-\ell-1}\right)$ and width $p=\Theta\left(n^{q}\right)$ scaling, the deterministic equivalent rate from eq. (2.17) is given by:
$$
\begin{equation*}
\mathrm{R}_{n, p}\left(\sigma^{2}, \alpha, r, \ell\right)=\Theta\left(n^{-\gamma_{\mathrm{B}}(\ell, q)}+\sigma^{2} n^{-\gamma \mathrm{v}(\ell, q)}\right)=\Theta\left(n^{-\gamma(\ell, q)}\right), \tag{2.50}
\end{equation*}
$$
where $\gamma(\ell, q)=\gamma_{\mathrm{B}}(\ell, q) \wedge \gamma_{\mathrm{V}}(\ell, q)$ for non-zero noise variance $\sigma^{2} \neq 0$, otherwise $\gamma(\ell, q)= \gamma_{\mathrm{B}}(\ell, q)$. The exponents $\gamma_{\mathrm{B}}$ and $\gamma_{\mathrm{V}}$ are respectively the decay rates of the bias and variance terms eqs. (2.18) and (2.19), and are explicitly given by
$$
\begin{align*}
\gamma_{\mathrm{B}} & =\left[2 \alpha\left(\frac{\ell}{\alpha} \wedge q \wedge 1\right)(r \wedge 1)\right] \wedge\left[\left(2 \alpha\left(r \wedge \frac{1}{2}\right)-1\right)\left(\frac{\ell}{\alpha} \wedge q \wedge 1\right)+q\right]  \tag{2.51}\\
\gamma_{\mathrm{V}} & =1-\left(\frac{\ell}{\alpha} \wedge q \wedge 1\right) \tag{2.52}
\end{align*}
$$

In particular, note these reduce to the kernel rates from theorem 2.3.1 when $q \rightarrow \infty$.

We refer the interested reader to [DLM24] for a derivation of these rates from theorem 2.1.1. Again, the expressions in eq. (2.51) are easier to visualise in a diagram. Figure 2.6 shows the excess risk exponent $\gamma(\ell, q)$ as a function of the parameters $\ell$ and $q$, in the case where $\sigma^{2} \neq 0$ for $r \geq 1 / 2$ (left) and $r<1 / 2$ (right). Note that the key difference between the diagrams is the presence of an additional region for $r \geq 1 / 2 .{ }^{25}$ Defining the following shorthand:
$$
\begin{equation*}
\ell_{\star}=\frac{\alpha}{2 \alpha(r \wedge 1)+1}, \quad q_{\star}=1-\ell_{\star}(2 r \wedge 1), \quad \hat{q}=\frac{1}{\alpha(2 r \wedge 1)+1}=q_{\star} \vee \frac{1}{\alpha+1} \tag{2.53}
\end{equation*}
$$
we can identify two main regions in the $(\ell, q)$ plane, corresponding to a trade-off between the bias $\gamma_{\mathrm{B}}$ and variance $\gamma_{\mathrm{V}}$ terms:
(a) Variance dominated region ( $\gamma_{\mathrm{V}}<\gamma_{\mathrm{B}}$ ): if $\ell>\ell_{\star}, q>\hat{q}$ and $p>\lambda$, the excess risk is dominated by the variance term, provided the number of samples is large enough $n \gg \sigma^{-1 /\left(\gamma_{\mathrm{B}}(\ell, q)-\gamma_{\mathrm{V}}(\ell, q)\right)}$. Inside this region it is possible to further distinguish between two regimes:
- Slow decay regime (orange and brown): for $\ell<\alpha$ and $q<1(p \ll n)$, $\gamma_{\mathrm{V}}= 1-(\ell / \alpha \wedge q)$, hence the decay depends on the interplay between regularization strength and number of random features and it is slower as ( $\ell / \alpha \wedge q$ ) increases;
- Plateau regime (red): for $\ell \geq \alpha$ and $q \geq 1(p \geq n)$ the excess risk converges to a constant value and does not decay as $n$ increases.
(b) Bias dominated region ( $\gamma_{\mathrm{V}}>\gamma_{\mathrm{B}}$ ): if $\ell<\ell_{\star}, q<\hat{q}$ and $p<\lambda$, the excess risk is dominated by the bias term, whose decay is faster as $(\ell / \alpha \wedge q)$ increases (cyan, emerald and teal).

Analogously to the discussion in section 2.3.1 for the KRR case, one can also identify a noiseless regime, valid when $n<\sigma^{\left.-1 / \gamma_{\mathrm{B}}(\ell, q)-\gamma_{\mathrm{v}}(\ell, q)\right)}$, with the corresponding cross-overs to the noisy regime as $n$ increases. For conciseness, we omit the details here and refer the interested reader to [DLM24] for a complete account.

As in the KRR setting, one may further ask how to optimally tune the regularisation and width scales in order to achieve the fastest decay of the excess risk. This is obtained by optimising over $\ell$ and $q$ in the formula above.

Corollary 2.3.2 (Optimal rates). The optimal excess risk rate achieved by RFRR under source and capacity conditions eq. (2.44), regularisation $\lambda=\Theta\left(n^{-\ell-1}\right)$ and width $p=\Theta\left(n^{q}\right)$

\footnotetext{
${ }^{25}$ Recall that these two cases correspond to the target function $f_{\star}$ belonging ( $r \geq 1 / 2$ ) or not ( $r<1 / 2$ ) to the RKHS spanned by the asymptotic kernel
}
is given by:
$$
\begin{equation*}
\gamma_{\star}=\max _{\ell, q} \gamma(\ell, q)=\frac{2 \alpha(r \wedge 1)}{2 \alpha(r \wedge 1)+1} \tag{2.54}
\end{equation*}
$$
and it is attained for:
$$
\begin{align*}
& \left\{\begin{array}{l}
\lambda=\lambda_{\star}=n^{-\left(\ell_{\star}-1\right)} \\
p \geq p_{\star}=n^{q_{*}}=\lambda_{\star}
\end{array} \quad \text { for } r \geq 1 / 2,\right.  \tag{2.55}\\
& \left\{\begin{array} { l }
{ \lambda = \lambda _ { \star } } \\
{ p \geq p _ { \star } = ( \lambda _ { \star } ^ { - 1 } n ) ^ { 1 / \alpha } }
\end{array} \quad \text { or } \left\{\begin{array}{l}
\lambda \leq \lambda_{\star} \\
p=p_{\star}=\left(\lambda_{\star}^{-1} n\right)^{1 / \alpha}
\end{array} \quad \text { for } r<1 / 2\right.\right. \tag{2.56}
\end{align*}
$$
corresponding to the bold red line (—) in fig. 2.6. In particular, the minimal number of random features $p_{\star}=n^{q_{\star}}$ required to achieve the optimal rate $\gamma_{\star}$ is given by:
$$
\begin{equation*}
q_{\star}=1-\frac{\alpha(2 r \wedge 1)}{2 \alpha(r \wedge 1)+1} \tag{2.57}
\end{equation*}
$$
and corresponds to the bold red dot (•) in fig. 2.6.
Remark 2.3.2 (Relationship with the literature). Theorem 2.3.2 and corollary 2.3.2 relate to different results in the source \& capacity and neural scaling law literature.
- Minimal width: As expected, the optimal excess risk for RFRR in the noisy regime are consistent with corollary 2.3.1 and the minimax optimal rates from [CD07]. An important question in the context of the random features approximation of kernels is: what is the minimal number of random features $p_{\star}=n^{q_{\star}}$ in order to achieve the minimax optimal rate in eq. (2.54)? This question has been studied in several works in the literature [CMT10; Yan+12; RR08; Bac17b; RR17]. In particular, the most refined results showed that for a target in the RKHS $r \geq \frac{1}{2}$, it suffices to take $p \geq p_{0}=O\left(n^{q_{0}}\right)$ with:
$$
\begin{equation*}
q_{0}=\frac{\alpha+2 r-1}{2 \alpha r+1} \tag{2.58}
\end{equation*}
$$
to achieve the minimax rate $\mathrm{R}_{n, p}=\Theta\left(n^{-\frac{2 \alpha r}{2 \alpha r+1}}\right)$. The result in corollary 2.3.2 shows that this rate can indeed be achieved with a smaller number of features when $r>1 / 2$, since
$$
\begin{equation*}
q_{0}-q_{\star}=\frac{2(1-r)(\alpha-1)}{2 \alpha r+1}>0, \quad \text { for all } \alpha>1 \tag{2.59}
\end{equation*}
$$
- Neural scaling laws: Motivated by the neural scaling laws literature, different recent works have turned to the study of linear models under source and capacity conditions
as a playground to understand the emergence of different bottlenecks in the excess error rates [Bah+24; MRS22].

The model studied in these works is given by ridge regression on data $y_{i}=\left\langle\theta_{\star}, x_{i}\right\rangle$ with $x \sim \mathcal{N}\left(0, \operatorname{diag}\left((d / k)^{\alpha}\right)\right)$ and $\theta_{\star} \sim \mathcal{N}\left(0,1 / d I_{d}\right)$ with a linear projection model $f\left(x ; a, W_{0}\right)=\left\langle a, W_{0} x\right\rangle$, where $W_{0}$ is an i.i.d. Gaussian matrix. Note this model is a particular case of the model discussed here, corresponding to a linear feature map and random target function. Moreover, since the variance of the target is constant, the source is entirely determined by the capacity $\alpha$ of the asymptotic kernel, here controlled by the decay of the covariance of the input data.

The approximation limit from Corollary 2.1.2 and the kernel limit from Corollary 2.1.1 are known in this literature as Variance and Resolution limited regimes, respectively [Bah+24]. They correspond precisely to the bottlenecks in the excess risk arising from the limited approximation capacity of the random feature model or the limited availability of training data. The rates in the variance limited regime can also be obtained from Theorem 2.3.2, and correspond to particular cases in fig. 2.6. We refer the reader to the Appendix E of [DLM24] for a detailed discussion of the relationship between these two literatures.

\subsection*{2.4 High-dimensional bottlenecks}

So far, our results were agnostic to the covariate distribution $\mu_{x}$, as they only appear indirectly in the definition of the Friedholm operator $\mathbb{T}$ in eq. (2.6). For instance, the covariate dimension $d$ does not appear in the deterministic equivalents of theorem 2.1.1. To under better the limitations of learning with high-dimensional random features, we need to explicitly connect $\Sigma$ to $\mu_{x}$.

Consider the Gaussian i.i.d. case $\mu_{x}=\gamma_{d}$. The space $L^{2}\left(\gamma_{d}\right)$ admits the following orthogonal decompositions:
$$
\begin{equation*}
L^{2}\left(\gamma_{d}\right)=\bigoplus_{m \geq 0} V_{m} \tag{2.60}
\end{equation*}
$$
where $V_{m}$ are the linear subspaces spanned by the Hermite tensors $H_{\alpha}(x)=\prod_{j=1}^{d} h_{\alpha_{j}}\left(x_{j}\right)$ of degree $m=|\alpha|=\sum_{j=1}^{d} \alpha_{j}$, where $\left(h_{m}\right)_{m \geq 0}$ are the normalised probabilist Hermite polynomials. The dimension of these linear subspaces are given by:
$$
\begin{equation*}
\operatorname{dim}\left(V_{m}\right)=\binom{d+m-1}{m} . \tag{2.61}
\end{equation*}
$$

Therefore, in this basis the decomposition of the target function in eq. (2.9) can be equiva-
lently written in this basis as:
$$
\begin{equation*}
f_{\star}(x)=\sum_{m=0}^{\infty} \sum_{\substack{\alpha \in \mathbb{Z}_{+}^{d} \\|\alpha|=m}} c_{\alpha}\left(f_{\star}\right) H_{\alpha}(x) \tag{2.62}
\end{equation*}
$$
with the coefficients $c_{\alpha}$ quantifying how much of the total energy of the target $\left\|f_{\star}\right\|_{\gamma_{d}}^{2}= \sum_{\alpha} c_{\alpha}^{2}$ lies in each subspace $V_{m}$. The random features ridge predictor in eq. (2.4) is a linear operator $y \in \mathbb{R}^{n} \mapsto \hat{a} \lambda(X, y) \in \mathbb{R}^{p}$ mapping the training data into the column space of $\Phi$, which-assuming $\Phi$ is full $\operatorname{rank}^{26}$-is a linear subspace of $\operatorname{dimension} \operatorname{rank}(\Phi)=\min (n, p)$. A simple power-counting argument then suggests that learning the component of the target in subspace $V_{m}$ requires $\min (n, p)=O(m)$, with the smaller of $n$ and $p$ acting as the bottleneck for approximating $V_{m}$. Consequently, fitting all components up to $m \leq \kappa$ requires:
$$
\begin{equation*}
\min (n, p) \simeq \sum_{m=0}^{\kappa}\binom{d+m-1}{m}=O\left(d^{\kappa}\right) \tag{2.63}
\end{equation*}
$$

This intuition was made precise in the following result in [MMM22].
Theorem 2.4.1 ([MMM22], informal). Let $\delta>0$. With $\min (n, p)=O\left(d^{\kappa+\delta}\right)$, the random features predictor in eq. (2.4) can learn at best a degree $\kappa$ approximation of the target function $f_{\star}$. In other words:
$$
\begin{equation*}
\mathbb{E}\left[\left\|f\left(x ; \hat{a}_{\lambda}, W_{0}\right)-f_{\star}(x)\right\|_{2}^{2}\right]=\left\|P_{>\kappa} f_{\star}\right\|_{L^{2}\left(\gamma_{d}\right)}+o_{d}(1) \tag{2.64}
\end{equation*}
$$
where $P_{>\kappa}$ is the orthogonal projector into the space $\bigoplus_{m>\kappa} V_{m}$ of polynomials of degree larger than $\kappa$, i.e. $\left\|P_{>\kappa} f_{\star}\right\|_{L^{2}\left(\gamma_{d}\right)}=\sum_{|\alpha|>\kappa} c_{\alpha}^{2}$.

In other words: for high-dimensional isotropic data, RFRR is simply performing a polynomial regression of the target function.

Remark 2.4.1. The key ingredient in the argument above is that the data distribution is isotropic. This implies that the target will have energy uniformly spread over the different frequencies in the orthogonal decomposition. Similarly, since the features are not adapted to the structure of the data, to fit a given frequency it requires spanning the full space to be fitted.

\subsection*{2.4.1 Gaussian equivalence for RFRR}

The $\min (n, p)=O\left(d^{\kappa+\delta}\right)$ in theorem 2.4.1 ensures that the number of samples and parameters are large enough such that the full subspace $V_{\kappa}$ is learned. A more quantitative descriptions of

\footnotetext{
${ }^{26}$ This holds almost surely for Gaussian covariates and full-rank $W_{0}$.
}
the transition can be obtained with a finer characterisation of the feature covariance matrix at the scale $n, d=\Theta\left(d^{\kappa}\right)$. For simplicity of exposition, consider the case $\kappa=1$, known as the proportional regime.

Conditionally on $W_{0}$, the pre-activations $z_{k}=\left\langle w_{0, k}, x_{i}\right\rangle$ are Gaussian random variables with zero mean and covariance $1 / d\left\langle w_{k, 0}, w_{k^{\prime}, 0}\right\rangle$. Therefore, it is also natural to expand the feature matrix $\Phi_{i k}=\sigma\left(\left\langle w_{0, k}, x_{i}\right\rangle\right)$ in the basis of Hermite polynomials:
$$
\begin{equation*}
\Phi_{i k}=\sum_{m=0}^{\infty} \mu_{m} h_{m}\left(\left\langle w_{0, k}, x_{i}\right\rangle\right) \tag{2.65}
\end{equation*}
$$

Therefore, the (finite $p$ ) feature covariance matrix $\hat{\Sigma} \in \mathbb{R}^{p \times p}$ is given by:
$$
\begin{equation*}
\hat{\Sigma}_{k k^{\prime}}=\mathbb{E}_{x \sim}\left[\sigma\left(\left\langle w_{0, k}, x\right\rangle\right) \sigma\left(\left\langle w_{0, k^{\prime}}, x\right\rangle\right)\right]=\sum_{m=0}^{\infty} \mu_{m}^{2}\left(\frac{\left\langle w_{0, k}, w_{0, k^{\prime}}\right\rangle}{d}\right)^{m} \tag{2.66}
\end{equation*}
$$

Note that since the neurons are independent, the scalar product above is $\Theta_{d}(1)$ for $j=k$ and $O\left(d^{-1 / 2}\right)$ for $j \neq k$, meaning that the frequency $m$ has weight $\Theta\left(d^{-m / 2}\right)$ in the decomposition of the off-diagonal components. In other words, the high-frequency components of the population covariance decay faster as $d \rightarrow \infty$. This implies that in order to compute the excess risk from theorem 2.1.1 in the proportional high-dimensional limit it suffices to keep the leading order terms in this expansion:
$$
\begin{equation*}
\hat{\Sigma} \simeq \mu_{0}^{2} 1_{p} 1_{p}^{\top}+\mu_{1}^{2} W_{0} W_{0}^{\top}+\mu_{\star}^{2} I_{p} \tag{2.67}
\end{equation*}
$$
where $\mu_{\star}^{2}=\sum_{m \geq 2} \mu_{m}^{2}$. Higher-order terms, as well as corrections to the diagonal term, are negligible in the limit. ${ }^{27}$

Note that the features covariance in eq. (2.67) is equivalent to the one of a model with Gaussian features:
$$
\begin{equation*}
G=\mu_{0} 1_{p}+\mu_{1} X W_{0}^{\top}+\mu_{\star} Z \in \mathbb{R}^{n \times p} \tag{2.68}
\end{equation*}
$$
where $Z$ is a Gaussian matrix with i.i.d. Gaussian entries $\mathcal{N}(0,1)$. This linearisation of the features covariance is known as Gaussian equivalence [Gol+22].

\subsection*{2.5 Beyond ridge: convex ERM}

The discussion thus far has focused on the square loss and quadratic penalty. This choice considerably simplifies the analysis, since the empirical risk minimisation problem in eq. (2.1)

\footnotetext{
${ }^{27}$ This approximation should be understood in operator norm, since what matters for the risk in theorem 2.1.1 is the spectrum.
}
admits a closed-form solution, effectively reducing it to the study of random matrices.
In this section, we extend these ideas to the setting of convex ERM, i.e. eq. (2.1) with convex loss $\ell$ and regulariser $r$. This includes several important cases, such as the logistic / cross-entropy loss $\ell(y, z)=\log \left(1+e^{-y z}\right)$, the hinge loss $\ell(y, z)=\max (0,1-y z)$, and $\ell_{q}$ penalties $r(a)=\|a\|_{q}$ for $q \geq 1$.

As discussed in section 2.1.2, the central technical tool in the ridge analysis was the Gaussian universality of the features - the idea that, for the purpose of analysing excess risk, the non-linear features can be asymptotically replaced by correlated Gaussian variables. In the case of RFRR, this can be viewed as an instance of universality in random matrix theory [TV11]. The starting point for extending the analysis to the non-quadratic case is to adapt the idea of Gaussian equivalence.

From now on, we restrict the discussion to the proportional high-dimensional regime, where $d \rightarrow \infty$ with $n, p=\Theta(d) .{ }^{28}$

\subsection*{2.5.1 Gaussian equivalence}

As a starting point, let's formalise what we mean by Gaussian equivalence in the context of more general empirical risk minimisation problems. Consider the empirical risk minimiser
$$
\begin{equation*}
\hat{a}_{\lambda}(\Phi, y)=\min _{a \in \mathbb{R}^{p}} \sum_{i=1}^{n} \ell\left(y_{i},\left\langle a, \varphi\left(x_{i}\right)\right\rangle\right)+\lambda r(a) . \tag{2.69}
\end{equation*}
$$
under a general convex loss function $\ell$ and penalty $r$, where $\varphi(x)=\sigma\left(W_{0} x_{i}\right)$. For simplicity, assume that the labels were drawn from a Gaussian single-index model (definition 1.3.2):
$$
\begin{equation*}
y_{i}=g\left(\left\langle\theta_{\star}, x_{i}\right\rangle\right), \quad x_{i} \sim \mathcal{N}\left(0,1 / d I_{d}\right), \quad \text { i.i.d. } \tag{2.70}
\end{equation*}
$$

Our goal is to compute the population risk
$$
\begin{equation*}
R\left(\hat{a}_{\lambda}\right)=\mathbb{E}_{x \sim \gamma_{d}}\left[\ell\left(g\left(\left\langle\theta_{\star}, x\right\rangle\right),\left\langle\hat{a}_{\lambda}, \varphi(x)\right\rangle\right)\right] \tag{2.71}
\end{equation*}
$$
for the minimiser $\hat{a}_{\lambda}$ in the high-dimensional asymptotic limit. The challenge, as before, is that the features $\varphi(x)=\sigma\left(W_{0} x\right)$ are a non-linear functions of the covariates. Inspired by our discussion from section 2.4.1, consider the Gaussian equivalent model with linearised features:
$$
\begin{equation*}
g_{i}=\mu_{0} 1_{p}+\mu_{1} W_{0} x_{i}+\mu_{\star} z_{i} \tag{2.72}
\end{equation*}
$$

\footnotetext{
${ }^{28}$ Extending the ideas that follow to polynomial regimes is an open research question.
}
where $z_{i} \sim \mathcal{N}\left(0, I_{p}\right)$ independently from $x_{i}$ and $\mu_{0}, \mu_{1}, \mu_{\star}$ are related to the Hermite decomposition of the non-linearity $\sigma(t)$ :
$$
\begin{equation*}
\mu_{0}=\mathbb{E}[\sigma(\xi)], \quad \mu_{1}=\mathbb{E}[\sigma(\xi) \xi], \quad \mu_{\star}=\sqrt{\mathbb{E}\left[\sigma(\xi)^{2}\right]-\mu_{0}^{2}-\mu_{1}^{2}} \tag{2.73}
\end{equation*}
$$
for $\xi \sim \mathcal{N}(0,1)$. In other words, we have that, to leading order the equivalent Gaussian model has the same second-order statistics than the full non-linear model: $g_{i} \sim \mathcal{N}(0, \hat{\Sigma})$ with $\hat{\Sigma}=\mathbb{E}\left[\varphi(x) \varphi(x)^{\top}\right]$. Then, Gaussian equivalence states that in the high-dimensional limit, the risks of these two models are exactly the same.

Theorem 2.5.1 (Gaussian equivalence for RFRR, informal). In the proportional highdimensional limit $d \rightarrow \infty$ with $n, p=\Theta(d)$, the asymptotic population and empirical risks of these two problems coincide:
$$
\begin{gather*}
\left|R\left(\hat{a}_{\lambda}(\Phi, y)\right)-R\left(\hat{a}_{\lambda}(G, y)\right)\right| \xrightarrow{\mathbb{P}} 0 \\
\left|\hat{R}_{n}\left(\hat{a}_{\lambda}(\Phi, y)\right)-\hat{R}_{n}\left(\hat{a}_{\lambda}(G, y)\right)\right| \xrightarrow{\mathbb{P}} 0 \tag{2.74}
\end{gather*}
$$

This result was first conjectured in [Ger+20], where the equivalent model was analysed using the replica method from statistical physics to characterise the limiting risk, and later proved in [HL22; MS22].

The idea behind the proof of theorem 2.5.1 is that the risk in eq. (2.71) depends on the covariates only through the joint distribution of the pre-activations $z=\left\langle\theta_{\star}, x\right\rangle$ and $s=\left\langle\hat{a}_{\lambda}, \varphi(x)\right\rangle$. It therefore suffices to establish their asymptotic joint Gaussianity. A naive approach would be to invoke the central limit theorem for $s$, since it is expressed as a sum of random variables. The difficulty, however, is that $s$ involves not an arbitrary $a \in \mathbb{R}^{p}$ but the optimiser $\hat{a}_{\lambda}(X, y)$ of the empirical risk, making it a correlated rather than independent sum. Handling this correlation is the main challenging in the proof.

The proof in [HL22; MS22] follows this scheme, breaking the argument in two steps. First, one argues that for a fixed predictor $a \in \mathcal{S}_{p}$ in some constraint set $\mathcal{S}_{p} \subset \mathbb{R}^{p}$ (e.g. the set of $\|a\|_{\infty}<\infty$ ), the pre-activation $s=\langle a, \varphi(x)\rangle$ satisfies a central limit theorem type of result:
$$
\begin{equation*}
\lim _{d \rightarrow \infty} \sup _{a \in \mathbb{R}^{p}}|\mathbb{E}[h(\langle a, \varphi(x)\rangle)]-\mathbb{E}[h(\langle a, g\rangle)]|=0 \tag{2.75}
\end{equation*}
$$
for any bounded Lipshchitz function $h: \mathbb{R} \rightarrow \mathbb{R}$, where $g$ is the Gaussian equivalent. This type of pointwise CLT was first established for random features in [Gol+22; HL22].

The second step is to show that the CLT implies the universality of the risk in eq. (2.74). In [HL22], this was achieved using a Lindeberg interpolation argument, in which each feature vector $\varphi\left(x_{i}\right)$ in the training set is progressively replaced by a Gaussian vector $g_{i}$. This
substitution allows the CLT to be applied to the modified predictor. The cumulative error introduced in both the predictor and the loss can then be controlled, and shown to remain negligible asymptotically, even after all features in the training set have been swapped.

The strength of this two-step proof scheme is that it allows to establish universality of the risk independently of the particular feature map, as proposed in [MS22]. In other words, to prove the universality of the risk under the general assumption that the features satisfy a point-wise CLT. This allows to reduce the proof of universality of the empirical risk minimiser to proving the point-wise CLT for the features of interest, independently of the optimisation problem.

\subsection*{2.5.2 Gaussian covariate model}

Under Gaussian equivalence, investigating the risk of the ERM problem in eq. (2.1) is equivalent to studying a model with correlated Gaussian features. This motivate us to introduce the following Gaussian covariate model [Lou+21a]:
$$
\begin{equation*}
\hat{a}_{\lambda}=\underset{a \in \mathbb{R}^{p}}{\arg \min } \sum_{i=1}^{n} \ell\left(g\left(\left\langle\theta_{\star}, u_{i}\right\rangle\right),\left\langle a, v_{i}\right\rangle\right)+\lambda r(a) \tag{2.76}
\end{equation*}
$$
where the pairs $u_{i} \in \mathbb{R}^{d}$ and $v \in \mathbb{R}^{p}$ are jointly Gaussian vectors:
$$
\left(u_{i}, v_{i}\right) \sim \mathcal{N}\left(\left[\begin{array}{l}
0_{d}  \tag{2.77}\\
0_{p}
\end{array}\right],\left[\begin{array}{cc}
\Psi & \Phi \\
\Phi^{\top} & \Omega
\end{array}\right]\right), \quad \text { i.i.d. }
$$
with $\Psi \in \mathbb{R}^{d \times d}$ and $\Omega \in \mathbb{R}^{p \times p}$ positive-definite symmetric matrices and $\Phi \in \mathbb{R}^{p \times d}$. The general covariance structure is motivated by the fact that both the data and model features could be drawn from different feature maps $u=\varphi_{\star}(x)$ and $v=\varphi(x)$, e.g. two random feature maps with different widths.

Remark 2.5.1 (Equivalent model). By Gaussian conditioning, we can always rewrite ( $u, v$ ) in terms of independent Gaussian vectors $z \sim \mathcal{N}\left(0, I_{d}\right)$ and $x \sim \mathcal{N}\left(0, I_{p}\right)$ :
$$
\begin{align*}
& u=\Phi^{\top} \Omega^{-1 / 2} x+\left(\Psi-\Phi^{\top} \Omega^{-1} \Phi\right)^{1 / 2} z  \tag{2.78}\\
& v=\Omega^{1 / 2} x \tag{2.79}
\end{align*}
$$

This give us a decomposition of the data features $u$ in terms of a piece which is observed by the statistician (proportional to $x$ ) and a part which is unobserved (proportional to $z$ ), playing the role of an effective structured noise. Since the label distribution only depends on the pre-activation, we can rewrite: $\left\langle\theta_{\star}, u\right\rangle=\left\langle\beta_{\star}, v\right\rangle+\xi$ where $\beta_{\star}=\Omega^{-1} \Phi \theta_{\star}$ is the signal component and $\xi=\left\langle\theta_{\star},\left(\Psi-\Phi^{\top} \Omega^{-1} \Phi\right)^{1 / 2} z\right\rangle$ is the effective noise induced by model
mispecification. This decomposition can be useful in some contexts, e.g. in the study of the best achievable (Bayes-optimal) error in this model [Cla+23b].

Since the features are Gaussian, one can leverage techniques from high-dimensional probability to derive a sharp characterisation of the risk in the high-dimensional limit.

Theorem 2.5.2 ([Lou+21a], informal). In the proportional high-dimensional limit where $d \rightarrow \infty$ with $n / p \rightarrow \alpha>0$ and $p / d \rightarrow \gamma>0$,
$$
\begin{equation*}
R\left(\hat{a}_{\lambda}\right) \xrightarrow{\mathbb{P}} \mathrm{R}(\alpha, \gamma, \lambda)=\mathbb{E}[\ell(g(z), s)] \tag{2.80}
\end{equation*}
$$
where $(z, s) \in \mathbb{R}^{2}$ are jointly Gaussian variables:
$$
(z, s) \sim \mathcal{N}\left(\left[\begin{array}{l}
0  \tag{2.81}\\
0
\end{array}\right],\left[\begin{array}{cc}
\rho & m_{\star} \\
m_{\star} & q_{\star}
\end{array}\right]\right)
$$
with $\rho=\lim _{d \rightarrow \infty}\left\langle\theta_{\star}, \Psi \theta_{\star}\right\rangle \in \mathbb{R}_{+}$and $\left(m_{\star}, q_{\star}\right) \in \mathbb{R}_{+}^{2}$ the unique solutions of the following system of self-consistent equations:
$$
\begin{align*}
& \begin{cases}\hat{v} & =-\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) \partial_{\omega} f_{y}(y, \sqrt{q} \eta, v) \\
\hat{q} & =\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v)^{2} \\
\hat{m} & =\alpha \mathbb{E}_{\eta} \int \mathrm{d} y Z_{\star}\left(y, \frac{m}{\sqrt{q}} \eta, \rho-\frac{m^{2}}{q}\right) f_{y}(y, \sqrt{q} \eta, v)\end{cases}  \tag{2.82}\\
& \begin{cases}v & =\mathbb{E}_{\xi, \theta_{\star}}\left[\nabla_{b} \cdot f_{a}\left(\hat{m} \Omega^{-1 / 2} \Phi \theta_{\star}+(\hat{q} \Omega)^{1 / 2} \xi, \hat{v} \Omega\right)\right] \\
q & =\mathbb{E}_{\xi, \theta_{\star}}\left[\left\|f_{a}\left(\hat{m} \Omega^{-1 / 2} \Phi \theta_{\star}+(\hat{q} \Omega)^{1 / 2} \xi, \hat{v} \Omega\right)\right\|_{2}^{2}\right] \\
m & =\mathbb{E}_{\xi, \theta_{\star}}\left[\left\langle f_{a}\left(\hat{m} \Omega^{-1 / 2} \Phi \theta_{\star}+(\hat{q} \Omega)^{1 / 2} \xi, \hat{v} \Omega\right), \theta_{\star}\right\rangle\right]\end{cases} \tag{2.83}
\end{align*}
$$

In these equations, $\eta \sim \mathcal{N}(0,1), \xi \sim \mathcal{N}\left(0, I_{p}\right)$ independently, and we have defined the short-hand:
$$
\begin{align*}
f_{y}(y, \omega, v) & =\frac{1}{v}\left(\omega-\operatorname{prox}_{v \ell(y, \cdot)}(\omega)\right)  \tag{2.84}\\
f_{a}(b, A) & =\operatorname{prox}_{r\left(A^{-1 / 2} \cdot\right)}\left(A^{-1 / 2} b\right)  \tag{2.85}\\
Z_{\star}(y, \omega, v) & =\mathbb{E}_{z \sim \mathcal{N}(\omega, V)}\left[\mathrm{P}_{y}(y \mid z)\right] \tag{2.86}
\end{align*}
$$
where $\operatorname{prox}_{\tau f}(x)=\arg \min _{z \in \mathbb{R}^{p}}\left\{\frac{1}{2 \tau}\|z-x\|_{2}^{2}+f(z)\right\}$ is the proximal operator.
Remark 2.5.2 (Intuition). Despite cumbersome, this result simply states that in the highdimensional limit the joint statistics of the pre-activations $z=\left\langle\theta_{\star}, u\right\rangle$ and $s=\left\langle\hat{a}_{\lambda}, v\right\rangle$ can be fully characterised by a set of scalar equations. Given a specific choice of $\ell, r, \theta_{\star}, \mathrm{P}_{y}$ (or $g$ ) and $\Psi, \Omega, \Phi$, these can be efficiently integrated numerically. Since the ERM problem for the

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-060.jpg?height=576&width=1481&top_left_y=203&top_left_x=226}
\captionsetup{labelformat=empty}
\caption{Figure 2.7: (Left) Population (blue) and empirical (green) misclassification risk for logistic regression as a function of the normalised width $p / n$ for logistic regression $\ell(y, z)= \log \left(1+e^{-y z}\right)$ with random features with $\sigma=\operatorname{sign}$ activation at fixed sample complexity $n / d=3$ and vanishing ridge penalty $\lambda \rightarrow 0^{+}$. Solid lines denote theoretical results, as derived from theorem 2.5.2, dots denote simulations of the full problem, while crosses denote simulations of the Gaussian equivalent model, with $d=200$. (Right) Interpolation threshold in the sample complexity $\frac{\mathrm{n}}{\mathrm{d}}$ vs. normalised width $p / n$ plane, for two choices of random features weight ensembles, Gaussian (red line) and orthogonal (blue line). Figures from [Ger+20]}
\end{figure}

Gaussian covariate model only depends on the high-dimensional covariates ( $u, v$ ) through the pre-activations $(z, s)$, this suffices to characterise the asymptotic risk.

Corollary 2.5.1 ( $\ell_{2}$ penalty). Consider the $\ell_{2}$ penalty $r(a)=\|a\|_{2}^{2}$. Then, the last three equations of theorem 2.5.2 considerably simplify:
$$
\begin{cases}v & =\operatorname{Tr}\left\{\Omega\left(\lambda I_{p}+\hat{v} \Omega\right)^{2}\right\}  \tag{2.87}\\ q & =\operatorname{Tr}\left\{\left[\hat{q} \Omega+\hat{m}^{2} \Phi \theta_{\star} \theta_{\star}^{\top} \Phi^{\top}\right] \Omega\left(\lambda I_{p}+\hat{v} \Omega\right)^{-2}\right\} \\ m & =\hat{m}\left\langle\Phi \theta_{\star},\left(\lambda I_{p}+\hat{v} \Omega\right)^{-1} \Phi \theta_{\star}\right\rangle\end{cases}
$$

In particular, letting $\Omega=\sum_{j=1}^{p} \xi_{j}^{2} v_{j} v_{j}^{\top}$, this depends only on the asymptotic joint statistics of $\xi_{j}^{2}$ and $\left\langle v_{j}, \Phi \theta_{\star}\right\rangle$.

A similar statement to theorem 2.5.2 holds for the asymptotic empirical risk, but we refer the interested reader to [Lou+21a] for the details.

The asymptotic characterisation in theorem 2.5.2 was proven in [Lou+21a] using Gordon's Gaussian min-max inequalities (CGMT) [Gor85; Sto13; OTH13], and can alternatively be derived using the replica method from statistical physics. It encompasses several settings of interest in the literature, such as logistic regression, M-estimators and the LASSO.

As an illustration of how theorem 2.5.2 can be combined with Gaussian equivalence, fig. 2.7 (left) displays the empirical and population misclassification error of logistic regression $\ell(y, z)=\log \left(1+e^{-z y}\right)$ with a vanishing ridge penalty $\lambda \rightarrow 0^{+}, r(a)=\|a\|_{2}^{2}$. The curves are

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-061.jpg?height=643&width=1166&top_left_y=196&top_left_x=509}
\captionsetup{labelformat=empty}
\caption{Figure 2.8: Sketch of a possible pipeline to generate realistic synthetic data. Here, a generative model is trained on a real data set, which can be used to generate realistic images from Gaussian data (upper part of the diagram). To generate labels, a second network (lower-part) is trained on the same data set to discriminate different classes. This defines a map from the images to the label, which can be used to generate fake labels for the GAN generated synthetic images. Figure from [Lou+21a].}
\end{figure}
obtained by solving the self-consistent equations of theorem 2.5.2 for the Gaussian equivalent model with $\Psi=1 / d I_{d}, \Phi=\mu_{1} W_{0}$, and $\Omega=\mu_{1}^{2} W_{0} W_{0}^{\top}+\mu_{\star}^{2} I_{p}$, where $W_{0}$ is a Gaussian i.i.d. matrix. The results show excellent agreement between theoretical predictions and numerical simulations, both for the full non-linear model (•) and for its Gaussian equivalent ( × ). In this setting, the interpolator corresponds to the maximum-margin solution [RZHO3], which is also the limit reached by gradient descent on the unregularised problem [Sou+18]. The interpolation peak thus does not occur at $p=n$, but instead at the width where the network becomes able to linearly separate the data. This separability threshold can be computed from the theory and is shown in fig. 2.7 (right) for two choices of $W_{0}$ ensemble: Gaussian and orthogonal. Interestingly, although both ensembles yield the same asymptotic kernel, at finite width and sample size orthogonal random features consistently outperform Gaussian ones - a fact well documented in practice [CRW17].

\subsection*{2.6 Towards realistic data}

Motivated by the discussion in section 2.5.1, one can ask to what extent Gaussian universality holds beyond random feature maps on Gaussian data. Theorem 2.5.2 allow us to numerically investigate this question in two scenarios.

Realistic synthetic data - The first scenario is the one of realistic feature maps on synthetic data. In this case, we assume that the labels are drawn from a generative model on

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-062.jpg?height=622&width=776&top_left_y=203&top_left_x=593}
\captionsetup{labelformat=empty}
\caption{Figure 2.9: Misclassification population risk (top) and empirical training loss (bottom) as a function of the sample complexity $\alpha=n / p$ for logistic regression on a learned feature map trained on dcGAN-generated CIFAR10-like images labelled by a trained fully-connected neural network (see Appendix in [Lou+21a] for the details on the architecture), with vanishing $\ell_{2}$ regularisation. The different curves compare featured maps at different epochs of training. The theoretical predictions based on the Gaussian covariate model (full lines) are in very good agreement with the actual performance (points). Figure from [Lou+21a].}
\end{figure}
random Gaussian data:
$$
\begin{equation*}
y_{i}=f_{\star}\left(z_{i} ; \Theta_{\star}\right)=g\left(\left\langle a_{\star}, \varphi_{\star}\left(x_{i} ; W_{\star}\right\rangle\right), \quad x_{i} \sim \mathcal{N}\left(0,1 / d I_{d}\right)\right. \tag{2.88}
\end{equation*}
$$

Here, $f_{\star}\left(x_{i} ; \Theta_{\star}\right)$ may denote any parametric generative model, but for concreteness one can think of a deep neural network generative model, such as a Generative Adversarial Network (GAN) [Goo+14]. In the second equality, the model is further decomposed into the last-layer weights $a_{\star}$, the network features $\varphi_{\star}$ with trained weights $W_{\star}$, and a decoding $\operatorname{map} g: \mathbb{R} \rightarrow \mathcal{Y}$. Therefore, the map $\varphi_{\star}: \mathbb{R}^{D} \rightarrow \mathbb{R}^{d}$ can be thought as mapping a Gaussian latent variable to a realistic image, see fig. 2.8 for a possible pipeline for this process.

This process can be used to generate a realistic dataset $\mathcal{D}=\left(u_{i}, y_{i}\right) \in \mathbb{R}^{d} \times \mathcal{Y}: i \in[n]$ with $u_{i}=\varphi_{\star}\left(x_{i}\right)$, which in turn serves as input for an ERM problem of interest. Since arbitrarily large datasets can be generated, the population covariances $\Psi, \Omega, \Phi$ appearing in theorem 2.5.2 can be estimated to any desired precision, making it possible to directly compare the theoretical predictions with finite-size numerical experiments based on this pipeline. Note that there is no reason for Gaussian universality to hold in this setting. Nevertheless, this pipeline was extensively studied in [Gol+22; Lou+21a], showing that theorem 2.5.2 can surprisingly capture the behaviour of the learning curves produced by this procedure.

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-063.jpg?height=540&width=778&top_left_y=203&top_left_x=696}
\captionsetup{labelformat=empty}
\caption{Figure 2.10: Population (top) and empirical (bottom) risks as a function of the number of samples $n$ for ridge regression on the Fashion-MNIST data set, with vanishing regularisation $\lambda \rightarrow 0^{+}$. In this plot, the model feature map $\varphi$ is a 3-layer fully-connected neural network with $p=2352$ hidden neurons trained on the full data set with the square loss. Different curves correspond to the feature map obtained at different stages of training. Simulations are averaged over 10 independent runs. Figure from $[\mathrm{Lou}+21 \mathrm{a}]$.}
\end{figure}

Real data - The challenge of applying theorem 2.5.2 to real data is that the equations depend on both the target weights $\theta_{\star}$ and the target-model feature covariance $\Phi$ - which are not accessible for a real data set. However, in the particular case of ridge regression, these quantities only appear in the equations of theorem 2.5.2 in the particular combination $\Phi \theta_{\star}$, see corollary 2.5.1. This implies the following corollary.

Corollary 2.6.1 (Universality of linear target). Consider ridge regression on the the Gaussian covariate model $\ell(y, z)=(y-z)^{2}$ and $r(a)=\|a\|_{2}^{2}$ with linear target function $g(z)=z$. Then, the asymptotic performance given by theorem 2.5.2 is the same for any target feature $u_{i}$ and target weights $\theta_{\star}$ that exactly interpolates the data $y_{i}=\left\langle\theta_{\star}, u_{i}\right\rangle, \forall i \in[n]$.

Although this result might seen surprising at first sight, it is quite intuitive. Indeed, the information about the target model only enters the Gaussian covariate model eq. (2.76) through the statistics of $\left\langle\theta_{\star}, u\right\rangle$. For a linear target $g(z)=z$, this is precisely given by the labels. Under this assumption, this result allow us to estimate empirically the relevant quantities from the data. For that, let $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in\left[n_{\text {tot }}\right]\right\}$ denote some real data, e.g. MNIST or CIFAR10, which we assume has been centred. Then, given a feature map of interest $\varphi: \mathbb{R}^{d} \rightarrow \mathbb{R}^{p}$ and denoting $v_{i}=\varphi\left(x_{i}\right)$, we can empirically estimate
$$
\begin{equation*}
\Omega=\sum_{i=1}^{n_{\text {tot }}} \frac{v_{i} v_{i}^{\top}}{n_{\text {tot }}}, \quad \rho=\frac{1}{n_{\text {tot }}} \sum_{i=1}^{n_{\text {tot }}}\left(y_{i}\right)^{2}, \quad \quad \Phi \theta_{\star}=\frac{1}{n_{\text {tot }}} \sum_{i=1}^{n_{\text {tot }}} y_{i} v_{i} . \tag{2.89}
\end{equation*}
$$
which allow us to evaluate the equations in theorem 2.5.2. This was extensively studied in [Lou+21a] for different data sets. As an illustration of these results, consider a trained a 3-layer fully connected neural network with ReLU activations on the full Fashion-MNIST
dataset to distinguish clothing worn above vs. below the waist [XRV17]. The model feature $\operatorname{map} \varphi: \mathbb{R}^{784} \rightarrow \mathbb{R}^{p}$ is obtained by removing the last layer. Figure 2.10 reports the test and training errors of the ridge estimator on a subsampled batch $n<n_{\text {tot }}$ of Fashion-MNIST images. The learning curve obtained from simulations shows remarkable agreement with the theoretical prediction given by the corresponding Gaussian covariate model.

Recall from section 2.2 that for the square loss and $\lambda \rightarrow 0^{+}$, the interpolation peak is located at the point where the linear system becomes invertible. Interestingly, fig. 2.10 shows that the fully connected network progressively learns a low-rank representation of the data during training. This can be directly verified by examining the spectrum of $\Omega$, whose number of zero eigenvalues increases over time: from a full-rank matrix at initialization to rank 380 after 200 training epochs.

\subsection*{2.6.1 Limitations of Gaussian equivalence}

The empirical results discussed in section 2.6 naturally raise the question of how far Gaussian universality extends in high-dimensional asymptotics. A difficulty in investigating this is that there are relatively few settings where exact high-dimensional limits for the risk can be computed outside the Gaussian case. An exception is provided by Gaussian mixture models (GMM):
$$
\begin{equation*}
\mu_{x}=\sum_{c \in \mathcal{C}} p_{c} \mathcal{N}\left(\mu_{c}, \Sigma_{c}\right) \tag{2.90}
\end{equation*}
$$
with mixture weights $p_{c} \in[0,1]$ satisfying $\sum_{c \in \mathcal{C}} p_{c}=1$. The proportional asymptotic limit of the risk for linear classifiers trained on GMM data was established in [Lou+21b], in a result analogous to theorem 2.5.2 for GMM covariates. This provides a useful testbed for universality, as it permits a direct comparison of the two asymptotic formulas under the same loss and regularisation. This yields a well-defined mathematical question: under what conditions do the asymptotic risks predicted by these two formulas agree?

This question was investigated in [Ger+24; Pes+23]. The first work considered the case of random labels, where the problem depends only on the geometry of the covariates. In this setting, the asymptotic training loss of linear classifiers admits a closed-form characterisation that coincides exactly with the Gaussian covariate model for a broad class of input distributions, including arbitrary mixtures of Gaussian components. In the interpolation limit $\lambda \rightarrow 0^{+}$, universality becomes even stronger: the asymptotic loss is independent of the data covariance and reduces to the prediction of the isotropic Gaussian model.

When the task is structured and the labels are correlated with the inputs, universality is more fragile. This case was studied in [Pes+23] in a model where labels are generated by a single-index function of the covariates, $y=g\left(\left\langle\theta_{\star}, x\right\rangle\right)$. Here, the conditions under which Gaussian universality holds are restrictive: in particular, if the mixture is homoscedastic and
the target weights $\theta_{\star}$ are uncorrelated with the cluster means $\mu_{c}$ and covariances $\Sigma_{c}$, the asymptotic training and generalisation errors coincide with those of the Gaussian covariate model with matching second order statistics. Conversely, universality breaks down when the task correlates with the mixture structure or under strong heteroscedasticity, in which case the limiting risk departs systematically from the Gaussian prediction. We refer the reader interested in the details to [Ger+24; Pes+23].

\subsection*{2.7 Going deeper}

In Section 2.6 we have discussed empirical evidence showing that Gaussian universality holds beyond random features maps. In these cases, the features statistics were computed numerically. In this section, we discuss another example where we can exactly characterise the Gaussian equivalent model, which is the extension of the random features model to the multi-layer case:
$$
\begin{equation*}
\varphi\left(x ;\left\{W_{\ell}\right\}_{\ell \in[L]}\right)=\sigma_{L}\left(W_{L} \sigma_{L-1}\left(\cdots W_{2} \sigma_{1}\left(W_{1} x\right)\right)\right) . \tag{2.91}
\end{equation*}
$$
where $\sigma_{1}, \cdots, \sigma_{L}$ are non-linear scalar activation functions acting entry-wise and $W_{1} \in \mathbb{R}^{p_{1} \times d}$ and $W_{\ell} \in \mathbb{R}^{p_{\ell} \times p_{\ell-1}}$ for $\ell \in[L]$ are deterministic weight matrices.

Consider two such deep feature maps $\varphi\left(x ;\left\{W_{\ell}\right\}_{\ell \in[L]}\right)$ and $\varphi_{\star}\left(x ;\left\{V_{\ell}\right\}_{\ell \in\left[L_{\star}\right]}\right)$, with potentially different weights and activation functions $\sigma_{\ell}, \sigma_{\ell}^{\star}$, and without loss of generality $L \leq L_{\star}$. Then, one can derive a similar linearisation the one discussed in section 2.4.1 layer-wise, under the following simplifying assumptions.

Assumption 2.7.1. Consider the following simplifying assumptions.
- Gaussian covariates: $x \sim \mathcal{N}\left(0, \Omega_{0}\right)$ with $\left\|\Omega_{0}\right\|_{\text {op }}<\infty$.
- The activation functions $\sigma_{\ell}, \sigma_{\ell}^{\star}$ are Lipschitz functions and such that the feature map is centred $\mathbb{E}[\varphi(x)]=0$ and $\mathbb{E}\left[\varphi_{\star}(x)\right]=0$.
- All the internal widths $p_{\ell}$ of $W_{\ell}, V_{\ell}$ are equal.
- The rows $w_{\ell}, v_{\ell}$ of $W_{\ell}, V_{\ell}$ are i.i.d. sub-Gaussian random vectors with mean zero and covariances
$$
C_{\ell}:=p_{\ell} \mathbb{E}\left[w_{\ell} w_{\ell}^{\top}\right], \tilde{C}_{\ell}=p_{\ell} \mathbb{E}\left[v_{\ell} v_{\ell}^{\top}\right], \breve{C}_{\ell}:=p_{\ell} \mathbb{E}\left[w_{\ell} v_{\ell}^{\top}\right]
$$
with $\left\|C_{\ell}\right\|_{\text {op }}+\left\|\tilde{C}_{\ell}\right\|_{\text {op }}+\left\|\breve{C}_{\ell}\right\|_{\text {op }} \lesssim 1$. Moreover, they are asymptotically orthogonal: let $w, w^{\prime} \in \mathbb{R}^{\ell-1}$ be two independent copies of a row of $W_{\ell}$. Then, $\left\langle w, w^{\prime}\right\rangle=O\left(d^{-1 / 2}\right)$ (similarly for $V_{\ell}$ ).

Conjecture 2.7.1 ([Sch+23; Sch+24b], Gaussian equivalence for deep RFs). In the proportional high-dimensional limit where $p \rightarrow \infty$ at fixed $p_{\ell}=\Theta_{d}(d)$ for all $\ell \in[L]$, the features populations covariances $\Omega, \Phi, \Psi$ :
$$
\begin{equation*}
\Psi=\mathbb{E}\left[\varphi_{\star}(x) \varphi_{\star}(x)^{\top}\right], \quad \Phi=\mathbb{E}\left[\varphi(x) \varphi_{\star}(x)^{\top}\right], \quad \Omega=\mathbb{E}\left[\varphi(x) \varphi(x)^{\top}\right] \tag{2.92}
\end{equation*}
$$
can be asymptotically approximated by the linearised covariances:
$$
\begin{equation*}
\left\|\Omega-\Omega_{\operatorname{lin}}\right\|_{\mathrm{F}}+\left\|\Psi-\Psi_{\operatorname{lin}}\right\|_{\mathrm{F}}+\left\|\Phi-\Phi_{\operatorname{lin}}\right\|_{\mathrm{F}} \lesssim 1 \tag{2.93}
\end{equation*}
$$
where $\Psi_{\operatorname{lin}}, \Phi_{\operatorname{lin}}, \Omega_{\operatorname{lin}}$ are defined as the last iterate $\ell=L$ of the following recursion:
$$
\begin{align*}
\Omega_{\ell}^{\text {lin }} & =\left(\kappa_{\ell}^{1}\right)^{2} W_{\ell} \Omega_{\ell-1}^{\text {lin }} W_{\ell}^{\top}+\left(\kappa_{\ell}^{*}\right)^{2} I_{p_{\ell}} \\
\Psi_{\ell}^{\text {lin }} & =\left(\tilde{\kappa}_{\ell}^{1}\right)^{2} V_{\ell} \Psi_{\ell-1}^{\text {lin }} V_{\ell}^{\top}+\left(\tilde{\kappa}_{\ell}^{*}\right)^{2} I_{p_{\ell}}  \tag{2.94}\\
\Phi_{\ell}^{\text {lin }} & =\kappa_{\ell}^{1} \tilde{\kappa}_{\ell}^{1} W_{\ell} \Phi_{\ell-1}^{\text {lin }} V_{\ell}^{\top}+\left(\tilde{\kappa}_{\ell}^{*}\right)^{2} I_{p_{\ell}},
\end{align*}
$$
with $\Omega_{0}^{\text {lin }}=\Psi_{0}^{\text {lin }}=\Phi_{0}^{\text {lin }}=\Omega_{0}$ the input covariance. The coefficients $\left\{\kappa_{\ell}^{1}, \tilde{\kappa}_{\ell}^{1}, \kappa_{\ell}^{*}, \tilde{\kappa}_{\ell}^{*}, \breve{\kappa}_{\ell}^{*}\right\}$ are defined by the recursion
$$
\begin{equation*}
\kappa_{\ell}^{1}:=\mathbb{E}\left[\sigma_{\ell}^{\prime}\left(N_{\ell}\right)\right], \quad \tilde{\kappa}_{\ell}^{1}:=\mathbb{E}\left[\tilde{\sigma}_{\ell}^{\prime}\left(\tilde{N}_{\ell}\right)\right] \tag{2.95}
\end{equation*}
$$
and
$$
\begin{align*}
\kappa_{\ell}^{*} & =\sqrt{\mathbb{E}\left[\sigma_{\ell}\left(N_{\ell}\right)^{2}\right]-r_{\ell}\left(\kappa_{\ell}^{1}\right)^{2}} \\
\tilde{\kappa}_{\ell}^{*} & =\sqrt{\mathbb{E}\left[\sigma_{\ell}^{\star}\left(\tilde{N}_{\ell}\right)^{2}\right]-\tilde{r}_{\ell}\left(\tilde{\kappa}_{\ell}^{1}\right)^{2}}  \tag{2.96}\\
\breve{\kappa}_{\ell}^{*} & =\sqrt{\mathbb{E}\left[\sigma_{\ell}\left(N_{\ell}\right) \sigma_{\ell}^{\star}\left(\tilde{N}_{\ell}\right)\right]-\tilde{r}_{\ell} \kappa_{\ell}^{1} \tilde{\kappa}_{\ell}^{1}},
\end{align*}
$$
where $N_{\ell}, \tilde{N}_{\ell}$ are jointly mean-zero Gaussian with $\mathbb{E}\left[N_{\ell}^{2}\right]=r_{\ell}, \mathbb{E}\left[\tilde{N}_{\ell}^{2}\right]=\tilde{r}_{\ell}, \mathbb{E}\left[N_{\ell} \tilde{N}_{\ell}\right]=\breve{r}_{\ell}$, with
$$
r_{\ell}=\operatorname{Tr}\left[C_{\ell} \Omega_{\ell-1}^{\operatorname{lin}}\right], \tilde{r}_{\ell}=\operatorname{Tr}\left[\tilde{C}_{\ell} \Psi_{\ell-1}^{\operatorname{lin}}\right], \breve{r}_{\ell}=\operatorname{Tr}\left[\breve{C}_{\ell}^{\top} \Phi_{\ell-1}^{\operatorname{lin}}\right] .
$$

Finally, for $\tilde{L} \geq \ell \geq L+1$, define
$$
\begin{equation*}
\Phi_{\ell}^{\operatorname{lin}}=\tilde{\kappa}_{\ell}^{1} \Phi_{\ell-1}^{\operatorname{lin}} V_{\ell}^{\top}, \tag{2.97}
\end{equation*}
$$
with still $\tilde{\kappa}_{\ell}^{1}, \tilde{\kappa}_{\ell}^{*}$ just as before, and $\Psi_{\ell}^{\text {lin }}$ with the same recursion (2.94).
This conjecture generalises the prior results on Gaussian universality for ridge regression discussed in Section 2.4.1. Although it is challenging to prove it in full generality, it can be shown in the particular case of three-layer random features.

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-067.jpg?height=431&width=1369&top_left_y=239&top_left_x=372}
\captionsetup{labelformat=empty}
\caption{Figure 2.11: Risk for ridge regression on a 1 -hidden layer target function $\left(p_{\star} / d=2, \sigma_{1}^{\star}=\operatorname{sign}\right)$ using a $L$-hidden layers model with widths $p_{\ell}=4 d$ and $\sigma_{\ell}=\tanh$ activation (left) or $\sigma_{\ell}(x)=1.1 \times \operatorname{sign}(x) \times \min (2,|x|)$ clipped linear activation (right), for depths $1 \leq L \leq 6$. The regularization is $\lambda=0.001$. Solid lines represent theoretical curves evaluated from theorem 2.5.2 and conjecture 2.7.1, while numerical simulations, averaged over 50 runs, are indicated by dots. Despite sharing the same architecture, the use of different activations induces different implicit regularizations. Figure from [Sch+23].}
\end{figure}

Theorem 2.7.1 ([Sch+24b]). Conjecture 2.7.1 holds under Assumption 2.7.1 for $L=L_{\star}=2$.

Combined with theorem 2.5.2, the linearisation in 2.7.1 can be used to study the asymptotic performance of models where both the target and hypothesis were drawn from a deep random features model with structured weights. Recently, it has been empirically observed that resampling the weights of trained neural networks from an ensemble that partially preserves their statistics can retain the generalisation performance [Gut+24]. Conjecture 2.7.1 allows to study these rainbow networks, as they are known, in the case where only second order statistics on the trained weights are retained. We refer the interested reader to [Sch+24b], where the inductive bias of the Gaussian rainbow network ensemble, as well as the high-dimensional bottlenecks implied by the linearisation of the features were studied. In Figure 2.11, we illustrate the performance of deep random features in the case of i.i.d. Gaussian weights.

\section*{3 Networks away from initialisation}

In Chapter 2, we analysed in detail the generalisation properties of two-layer neural networks with fixed features. A key outcome of that discussion was that, due to the lack of adaptivity, the network's performance is insensitive to any structure present in the training data. For instance, in Section 2.4 we showed that, for isotropic random data, random features ridge regression is asymptotically equivalent to polynomial regression when both the width and the sample size are fixed.

Improving on this requires the network to learn features, i.e. to adapt its basis to the target task. Understanding this process at the same level of generality as for fixed-feature networks remains challenging. Unlike the second-layer optimisation, the optimisation over the first-layer weights in eq. (1.9) is non-convex. In practice, training is often carried out using gradient-based methods with early stopping, which introduces implicit, algorithmdependent regularisation.

In this chapter, we discuss this problem in a simplified setting where the first-layer weights are trained only for a few but large steps of gradient descent. Despite its simplicity, this setting captures several key aspects of adaptivity and allows us to make precise the connection between feature learning and the generalisation capacity of the model.

The results discussed in sections 3.2, 3.3 and 3.4.2 are based on [Dan+24a], while the results discussed in section 3.4.3 are based on [Cui+24; Dan+25].

\subsection*{3.1 Learning features, one step at a time}

Throughout this chapter, we focus on a regression problem with square loss and $\ell_{2}$ penalty, for which eq. (1.9) reads:
$$
\begin{equation*}
\min _{(W, a) \in \mathbb{R}^{p(d+1)}} \frac{1}{n} \sum_{i=1}^{n}\left(y_{i}-f\left(x_{i} ; W, a\right)\right)^{2}+\lambda\|a\|_{2}^{2} \tag{3.1}
\end{equation*}
$$
where we recall the reader we are interested in the class of width- $p$ two-layer neural networks:
$$
\begin{equation*}
f(x ; W, a)=\frac{1}{\sqrt{p}} \sum_{k=1}^{p} a_{k} \sigma\left(\left\langle w_{k}, x\right\rangle\right) \tag{3.2}
\end{equation*}
$$

Note that we adopt a different normalisation from eq. (1.8), which, without loss of generality, amounts to a redefinition of the readout weights. We also include weight decay on the second-layer weights, but not on the first-layer.

In what follows, we assume that the data are sampled from a Gaussian multi-index model as defined in definition 1.3.2. As discussed in section 1.3.1, multi-index functions are a rich hypothesis class that captures the inductive bias that high-dimensional tasks often possess an underlying low-dimensional structure. The isotropic Gaussian assumption on the covariates further enables us to quantify precisely the benefits of feature learning, in comparison with the untrained network whose bottlenecks were discussed in section 2.4.

Finally, consider the following step-wise training procedure for the ERM problem in eq. (3.1).
Definition 3.1.1 (Step-wise training). Let $\eta \in \mathbb{R}_{+}, T \in \mathbb{Z}_{+},\left(W_{0}, a_{0}\right) \in \mathbb{R}^{p(d+1)}, \mathcal{D}= \left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[N]\right\}$ denote the learning rate, training horizon, initial weights and training data, respectively. Let $N=\sum_{t=0}^{T} n_{t}$ denote a partition of the training samples into $T+1$ batches of $n_{t}$ samples. Define $\mathcal{A}_{\eta, T, \lambda}: \mathcal{D} \mapsto\left(\hat{W}, \hat{a}_{\lambda}\right) \in \mathbb{R}^{p(d+1)}$ to be the following step-wise training algorithm:
1. Train the first-layer weights for $T$ steps with (one-pass) stochastic gradient descent on the first $T$ batches:
$$
\begin{equation*}
w_{t+1, k}=w_{t}-\eta \nabla_{w} \frac{1}{n_{t}} \sum_{i=1}^{n_{t}}\left(y_{i}-f\left(x_{i} ; W_{t}, a_{0}\right)\right)^{2}, \quad 0 \leq t \leq T-1 \tag{3.3}
\end{equation*}
$$
2. Train the second-layer weights on the last batch $n:=n_{T}$ by ridge regression:
$$
\begin{equation*}
\hat{a}_{\lambda}=\underset{a \in \mathbb{R}^{p}}{\arg \min } \frac{1}{n} \sum_{i=1}^{n}\left(y_{i}-f\left(x_{i} ; W_{T}, a\right)\right)^{2}+\lambda\|a\|_{2}^{2} \tag{3.4}
\end{equation*}
$$
3. Return $\hat{W}=W_{T}$ and $\hat{a}_{\lambda}$.

In particular, our analysis will assume the following balanced initialisation for the network weights.

Assumption 3.1.1 (Balanced initialisation). We assume that the initial weights ( $W_{0}, a_{0}$ ) are drawn i.i.d. as $a_{0, k} \sim \operatorname{Unif}([-1 / \sqrt{p}, 1 / \sqrt{p}])$ and $w_{0, k} \sim \operatorname{Unif}\left(\mathbb{S}^{d-1}(\sqrt{d})\right)$ with
$$
\begin{equation*}
a_{0, k}=a_{0, p-k-1}, \quad w_{0, k}=w_{0, p-k-1}, \quad k \in[p / 2] \tag{3.5}
\end{equation*}
$$

Note this enforces that the initialisation is balanced $f\left(x ; W_{0}, a_{0}\right)=0$ and that for large width $p$ the initial SGD steps eq. (3.3) are in the mean-field regime [COB19].

Remark 3.1.1. A few comments on the setting and assumptions are in place.
- The step-wise training procedure in eq. (3.1) is a common simplification in the theoretical literature, e.g. [DLS22; Ba+22; Bie+22].
- The partition assumption $\mathcal{D}=\bigcup_{t \in[T+1]} \mathcal{D}_{t}$ in the training data means that each batch of data is only seen by the gradient once. In this algorithm, known as one-pass SGD, the stochastic gradients are unbiased estimates of the population $\left(n_{t} \rightarrow \infty\right)$ gradient.
- Although the exact balanced assumption is useful, it can be generalised to an approximate balanced conditions in the limits we will consider in the following, i.e. $f\left(x ; W_{0}, a_{0}\right)=o_{d}(1)$ with $a_{0, k}=O(1 / \sqrt{p})$ and $\left\|w_{k}\right\|_{2}^{2}=O(d),\left\langle w_{0, k}, w_{0, k^{\prime}}\right\rangle=\delta_{k k^{\prime}}$.

\subsection*{3.2 Weak learnability}

As discussed in remark 2.1.1, a sign of the lack of adaptivity of the network at initialisation is that the (random) weights of the network are uncorrelated with the underlying structure of the data. Therefore, a crucial question is whether this changes after training, i.e. does $\hat{W} \in \mathbb{R}^{p \times d}$ meaningfully correlate with the indices $W_{\star} \in \mathbb{R}^{r \times d}$ ? This notion was precisely defined in definition 1.3.3, and is known as weak learnability.

\subsection*{3.2.1 One gradient step}

In order to build intuition, we start our discussion of what can be (weakly) learned in a single step $T=1$. The first step update in eq. (3.3) can be writen as $w_{1, k}=w_{0, k}+\eta g_{k}$, where $g_{k} \in \mathbb{R}^{d}$ is the gradient at initialisation:
$$
\begin{equation*}
g_{k}=-\frac{2 a_{0, k}}{\sqrt{p} n_{0}} \sum_{i=1}^{n_{0}} y_{i} \sigma^{\prime}\left(\left\langle w_{0, k}, x_{i}\right\rangle\right) x_{i} \tag{3.6}
\end{equation*}
$$
where we used that $f\left(x_{i} ; W_{0}, a_{0}\right)=0$. For simplicity, consider the case where $y_{i}=g\left(\left\langle w_{\star}, x_{i}\right\rangle\right)$ is a single-index function. The expected correlation between the gradient and the index can be obtained with an argument almost identical to the one discussed in section 2.4.1:
$$
\begin{equation*}
\mathbb{E}\left[\left\langle g, w_{\star}\right\rangle\right]=-\frac{a_{0, k}}{\sqrt{p}} \sum_{m=0}^{\infty} c_{m+1} \mu_{m+1}\left(\frac{\left\langle w_{0, k}, w_{\star}\right\rangle}{d}\right)^{m} \tag{3.7}
\end{equation*}
$$
where, as before $\mu_{m}=\mathbb{E}\left[\sigma(z) h_{m}(z)\right]$ and $c_{m}=\mathbb{E}\left[g(z) h_{m}(z)\right]$ are the coefficients of the decomposition of $\sigma, g$ in the basis of Hermite polynomials, respectively. Since $1 / \sqrt{d}\left\langle w_{0, k}, w_{\star}\right\rangle=$
$O\left(d^{-1 / 2}\right)$, each term in this sum is of order $O_{d}\left(d^{-m / 2}\right)$, meaning that for large $d \rightarrow \infty$ the sum is dominated by the lowest order term in the sum. Assuming that $\mu_{m} \neq 0$ for all $m \in \mathbb{Z}_{+}$, this is given by $\ell_{\star}=\min \left\{m \in \mathbb{Z}_{+}: \mathbb{E}\left[g(z) h_{m}(z) \neq 0\right]\right\}$. This quantity, known as the information exponent, was first introduced in the study of SGD on single-index models in [AGJ21]. Finally, in order to ensure weak recovery according to definition 1.3.3, we must ensure (a) the gradient term in $w_{1, k}=w_{0, k}-\eta g_{k}$ is strong enough; (b) concentration of $\left\langle g_{k}, w_{\star}\right\rangle$. The former is obtained by taking a large learning rate $\eta=\Theta_{d}\left(p d^{\frac{\ell_{\star}-1}{2}}\right)$ and the latter a batch size $n=\Omega\left(d^{\ell_{\star}}\right)$, such that the variance is vanishing in the limit.

This argument can be generalised to a general target function $f_{\star}$. As in Section 2.4, consider the decomposition of the target in the orthonormal basis of Hermite tensors:
$$
\begin{equation*}
f_{\star}(x)=\sum_{m=0}^{\infty}\left\langle c_{m}\left(f_{\star}\right), H_{m}(x)\right\rangle \tag{3.8}
\end{equation*}
$$
where $c_{m}\left(f_{\star}\right) \in \operatorname{Sym}^{m}\left(\mathbb{R}^{d}\right)$ is a symmetric rank- $m$ tensor in $\mathbb{R}^{d}$. ${ }^{29}$ For the multi-index target $f_{\star}(x)=g\left(W_{\star} x\right)$, it can be shown that $c_{m}\left(f_{\star}\right)=d^{-m / 2} c_{m}(f) \cdot\left(W_{\star}, \cdots, W_{\star}\right)$, where ⋅ denote the multilinear multiplication operator - we refer the unfamiliar reader to [Gre12]. This implies that, $c_{m}\left(f_{\star}\right)$ is at most a rank- $r$ tensor, i.e. its singular vectors (in the sense of (in the sense of [DDV00]) span a subspace of $\operatorname{span}\left(W_{\star}\right)$. Since $c_{m}\left(f_{\star}\right)=O\left(d^{-m / 2}\right)$, as in the rank-one case the gradient at initialisation is dominated by the lowest order frequency the the Hermite tensor basis.

Theorem 3.2.1 ([Dan+24a], informal). Let $\ell_{\star}=\min \left\{m \in \mathbb{Z}_{+}: \mathbb{E}\left[g(z) H_{m}(z)\right] \neq 0\right\}$ denote the leap exponent of the target link function, where $H_{m}$ are the Hermite tensors and $z \sim \mathcal{N}\left(0, I_{r}\right)$, and define $V_{\ell_{\star}} \subset \operatorname{span}\left(W_{\star}\right)$ to be the space spanned by the singular vectors of $c_{\ell_{\star}}\left(f_{\star}\right)$. Then, after a single step of gradient descent:
- If $n_{0}=\Theta\left(d^{\ell_{\star}-\delta}\right)$ for $\delta>0$, only a vanishing fraction of weights $W_{1}$ correlated with the target indices $W_{\star}$. In other words: if the batch size is not large enough, no subspace is weakly recovered after the gradient step.
- Otherwise, if $n_{0}=\Omega\left(d^{\ell_{\star}}\right)$ and $\eta=O\left(p d^{\frac{\ell_{\star}-1}{2}}\right)$, with high probability as $d \rightarrow \infty$ the weights $W_{1}$ weakly learns the subspace $V_{\ell_{\star}}$.

We refer the reader to [Dan+24a] for a formal statement.
Remark 3.2.1 (Relation with literature). Theorem 3.2.1 extends two previous results in the literature. The rank-one property of the gradient for $n=\Theta(d)$ proven in [Ba+22] implies weak recovery in this regime, while [DLS22] showed the positive part the theorem for $n=\Theta\left(d^{2}\right)$, under the assumption that $V_{2}=\operatorname{span}\left(W_{\star}\right)$ (their Assumption 2). Theorem 3.2.1

\footnotetext{
${ }^{29}$ Note the equivalence with the decomposition in eq. (2.62) is given by grouping $c_{m}=\left\{c_{\alpha}\right\}_{\alpha \in \mathcal{Z}_{+}^{d}:|\alpha|=m}$.
}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-073.jpg?height=634&width=775&top_left_y=196&top_left_x=699}
\captionsetup{labelformat=empty}
\caption{Figure 3.1: Illustration of theorem 3.2.1 of the weak recovery after a single gradient step. The y -axis shows the leap exponent of the target function and the x -axis the batch size $n_{0}$. In this figure, we assume the learning rate is chosen at the critical scaling $\eta=O\left(p d^{\frac{\ell_{\star}-1}{2}}\right)$. Figure from [Dan+24a].}
\end{figure}
complements these works by providing the matching lower bounds, demonstrating their tightness and establishing a general picture for all higher powers of $d$. In particular, it proves a clear separation between the class of functions that can be learned in the $\Theta(d)$ batch-size regime of [Ba+22] and those accessible in the $\Theta\left(d^{2}\right)$ regime of [DLS22], and it further establishes a hierarchy of functions requiring progressively larger batch sizes to be learned with a single gradient step.

Although cumbersome to state due to the technicalities of the tensor notation, Theorem 3.2.1 is quite intuitive: it provides a tight characterisation of the batch and learning rate sizes required to weakly recover the "easiest" (lowest frequency) directions of the target, as weighted by the link function. A visual summary of this result is given in fig. 3.1. An immediate corollary for the discussion that will follow in section 3.4.3 is the following:

Corollary 3.2.1 (Proportional regime). In the proportional high-dimensional regime where $d \rightarrow \infty$ with $n, p=\Theta(d), W_{1}$ correlates with at most a one-dimensional subspace of $\operatorname{span}\left(W_{\star}\right)$. More precisely, if $\ell_{\star}>1$ or $n_{0}=o_{d}(d)$, no subspace is (weakly) learned. Otherwise, if $\ell_{\star} \in\{0,1\}, n_{0}, \eta=\Omega(d)$, a one dimensional subspace is (weakly) learned.

\subsection*{3.2.2 Few gradient steps}

Consider now taking a few steps of stochastic gradient descent, $T=\Theta_{d}(1)$, according to eq. (3.3). From a technical perspective, this amounts to determining which subspaces become accessible given what has already been learned, thereby establishing a hierarchy of index subspaces of increasing difficulty.

On a high-level, this can be done by iteratively applying theorem 3.2.1 conditionally on the subspace which has been learned in the previous steps. However, this is technically intricate for two reasons. First, if $\ell_{\star} \in\{0,1\}$, then after a single step we have $f\left(x ; W_{1}, a_{0}\right) \neq 0$, which breaks the balancedness condition in assumption 3.1.1 and complicates the analysis. Second, the hierarchy must be defined in a basis-independent manner. To illustrate this point, consider the polynomial two-index function $g(z)=z_{1}+z_{2}+z_{1}^{2}-z_{2}^{2}$ with $z_{k}=\left\langle w_{\star, k}, x\right\rangle$. This is a function with $\ell_{\star}=1$, and according to theorem 3.2.1, with $n_{0}=O(d)$ one can learn the one-dimensional subspace spanned by $w_{\star, 1}+w_{\star, 2}$.

Suppose we follow this intuition, and in a second step we condition on the directions already learned and apply theorem 3.2.1 again. The remaining part, $z_{1}^{2}-z_{2}^{2}$, is a quadratic polynomial, and a naive application of theorem 3.2.1 would suggest that it cannot be learned at linear sample complexity $n=\Theta(d)$. However, this reasoning is misleading: note that $z_{1}^{2}-z_{2}^{2}=\left(z_{1}+z_{2}\right)\left(z_{1}-z_{2}\right)$, and hence, conditionally on $\left(z_{1}+z_{2}\right)=a \in \mathbb{R}$, the expression reduces to $a\left(z_{1}-z_{2}\right)$, which is simply a linear function in disguise and can indeed be learned with $n_{0}=\Theta(d)$.

In summary, the quadratic polynomial $g(z)=z_{1}+z_{2}+z_{1}^{2}-z_{2}^{2}$ can be learned with $n_{0}= \Theta(d)$ in two steps: the first step identifies the one-dimensional subspace $V_{1}=\operatorname{span}\left(w_{\star, 1}+w_{\star, 2}\right)$, and the second step identifies $V_{2}=\operatorname{span}\left(w_{\star, 1}-w_{\star, 2}\right)$.

This example belongs to a broader class of non-linear functions known as staircase functions, introduced in [Abb+21; AAM22]. Staircase functions admit a decomposition into a sequence of subspaces of increasing complexity, with the key property that, conditional on the first $T$ subspaces, the $T+1$ subspace is linearly coupled to them.

To formalise this idea, we first need to make precise what we mean by conditioning a functions on a subspace.

Definition 3.2.1 (Subspace conditioning). Let $V$ be a vector space, and $U \subseteq V$ a subspace. For any function $f: V \rightarrow \mathbb{R}$, and $x \in U$, we define the conditional function $f_{U, \mathbf{x}}: U^{\perp} \rightarrow \mathbb{R}$ as
$$
\begin{equation*}
f_{U, x}\left(x^{\perp}\right)=f\left(x+x^{\perp}\right) \tag{3.9}
\end{equation*}
$$

To get some intuition for this definition in our context of the GMIM where $g \in L^{2}\left(\gamma_{r}\right)$, consider the case in which $U=\operatorname{span}(v) \subset \mathbb{R}^{p}$ is a one-dimensional subspace. Then, any $z \sim \mathcal{N}\left(0, I_{r}\right)$ can be decomposed as $z=z^{\perp}+v$ with $\left\langle z^{\perp}, v\right\rangle=0$. Thanks to Gaussian conditioning, $z^{\perp}$ is itself Gaussian, and therefore:
$$
\begin{equation*}
g(z)=g\left(z^{\perp}+v\right)=\sum_{m=0}^{\infty} \sum_{\alpha \in \mathbb{Z}_{+}^{d}} C_{\alpha}(v) H_{\alpha}\left(z^{\perp}\right) \tag{3.10}
\end{equation*}
$$
with $C_{\alpha}(v)=\mathbb{E}\left[g\left(z^{\perp}+v\right) H_{\alpha}\left(z^{\perp}\right)\right]$. In other words, $H_{\alpha}\left(z^{\perp}\right)$ has no components along $v$. A

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-075.jpg?height=504&width=1520&top_left_y=205&top_left_x=322}
\captionsetup{labelformat=empty}
\caption{Figure 3.2: Illustration of theorem 3.2.2, showing the index space $\operatorname{span}\left(W_{\star}\right)$ for different multi-index targets $g(z)$ and the directions $W_{t}$ learned after $t$ one-pass SGD steps. In the early stages of training, the network first identifies a single direction associated with the linear component of the target, and subsequently uncovers additional directions that become linear once conditioned on those already discovered. Let $e_{k k \in[r]}$ denote the standard basis of $\mathbb{R}^{r}$. The four panels illustrate distinct scenarios: (Top left) no direction is learned; (Top right) only a single direction $e_{1}$ is recovered (single-index regime); (Bottom left) directions are learned sequentially, with $e_{1}$ followed by $e_{2}$ and then $e_{3}$; (Bottom right) $e_{1}$ is learned in the first step, and both $e_{2}$ and $e_{3}$ are learned in the second step. Figure from [Dan+24a].}
\end{figure}
very explicit example is $v=e_{1}$ where we can explicit write:
$$
\begin{equation*}
H_{\alpha}\left(z^{\perp}\right)=\prod_{j=2}^{d} h_{\alpha_{j}}\left(z_{j}\right) \tag{3.11}
\end{equation*}
$$

This allow us to show the following result.
Theorem 3.2.2 ([Dan+24a], informal). Consider a $r$-index GMIM target $f_{\star}(x)=g\left(W_{\star} x\right)$. Let $T \in \mathbb{Z}_{+}$and assume that $n_{0}, \cdots, n_{T-1}=\Theta(d)$, and $\eta>0, p \in \mathbb{Z}_{+}$are fixed. Define a sequence of nested subspaces $U_{0}^{\star} \subseteq U_{1}^{\star} \subseteq U_{T-1}^{\star} \subseteq \operatorname{span}\left(W_{\star}\right)$ as
- $U_{0}^{\star}=\{0\}$,
- for any $t \in[T], U_{t+1}^{\star}=U_{t}^{\star} \oplus\left(\left\{c_{U_{t}^{\star}, z}(g): z \in U_{t}^{\star}\right\}\right)$, where $c_{U, z}(g)=\mathbb{E}_{z^{\perp} \sim \mathcal{N}\left(0, I_{r}\right)}\left[\nabla_{z^{\perp}} g_{U, z}\right]$ is the first Hermite tensor coefficient of $g_{U, z}$.

Then, after $t \in[T]$ gradient steps of one-pass SGD in eq. (3.3) with a balanced initialisation assumption 3.1.1, $W_{t}$ weakly recover the index subspace $U_{t}^{\star}$ almost surely over $a_{0}$.

Informally, theorem 3.2.2 states that with linear sample complexity one-pass SGD weakly learns staircase components of $f_{\star}$. In particular, if the link function is a staircase function, it weakly recovers the full $\operatorname{span}\left(W_{\star}\right)$ in $T \in[r]$ steps with linear sample complexity. A few examples are discussed in fig. 3.2.

\subsection*{3.2.3 Batch reusing and CSQ vs. SQ classes}

As discussed in section 1.3.1, many efficient algorithms for learning multi-index functions exist in the literature. In particular, as we will see in chapter 4, weak recovery can be achieved computationally with $n=\Theta(d)$ samples for most multi-index functions, including monomials of the form $g(z)=z_{1} \cdots z_{r}$, which have leap exponent $\ell_{\star}=r$ [CM20]. It follows that the one-pass SGD sample complexities derived in theorems 3.2.1 and 3.2.2 are suboptimal.

This limitation is closely tied to the fact that in one-pass SGD the gradient updates in eq. (3.3) are independent. Each step has the form $\mathbb{E}\left[y \sigma^{\prime}\left(\left\langle w_{t, k}, x\right\rangle\right) x\right]$, where $w_{t, k}$ is independent of $(x, y)$ (c.f. eq. (3.6)), and hence carries vanishing information about the indices as $d \rightarrow \infty$ when $\ell_{\star} \geq 1$. This corresponds to a particular instance of the so-called correlational statistical query (CSQ) model, where the signal is accessed only through expectations of the form $\mathbb{E}[y \phi(x)]$ for some transformation $\phi: \mathbb{R}^{d} \rightarrow \mathbb{R}$. In [Dam+23], it was shown that CSQ algorithms require at least $n=\Omega\left(d^{\ell_{\star} / 2}\right)$ samples to weakly learn a single-index model ( $r=1$ ). Moreover, they demonstrated that this lower bound can be attained by one-pass SGD if the loss function is modified via a smoothing procedure inspired by statistical physics landscape analysis [BCR20]. In any case, since the training procedure in definition 3.1.1 effectively implements a CSQ algorithm, it follows that one-pass SGD is fundamentally constrained in this setting.

The situation changes when the batches of data are reused across the iterations. As shown in [Dan+24c], full-batch gradient descent can weakly recover high-frequency subspaces, such as $g(z)=h_{3}(z)$, with the information-theoretic sample complexity $n=\Theta(d)$ in only two steps. This improvement arises from the memory effect induced by data reuse, which introduces bias into the gradients. Importantly, this effect is not unique to full-batch gradient descent. As demonstrated in [Arn+24b; Lee+24], it already appears in the simplest setting of reusing a single data pair ( $x, y$ ) twice. To see this, consider the single-index target $y=h_{\ell_{\star}}\left(\left\langle w_{\star}, x\right\rangle\right)$ with leap $\ell_{\star}>1$. As shown in eq. (3.7), for one-pass SGD the correlation $\mathbb{E}\left[\left\langle w_{\star}, g_{k}\right\rangle\right]=\Theta\left(d^{-\left(\ell_{\star}-1\right) / 2}\right)$, and thanks to the independence of batches this remains true at every step. By contrast, when two steps of SGD are performed on the same data point, the first step yields the same correlation as in one-pass SGD, but the second step leads to
$$
\begin{align*}
\mathbb{E}\left[\left\langle g_{2, k}, w_{\star}\right\rangle\right] & \propto-\mathbb{E}\left[g\left(\left\langle w_{\star}, x\right\rangle\right) \sigma^{\prime}\left(\left\langle w_{0, k}-\eta g_{0, k}, x\right\rangle\right)\left\langle w_{\star}, x\right\rangle\right] \\
& \propto-\mathbb{E}\left[g\left(z_{\star}\right) \sigma^{\prime}\left(z_{k}-\eta g\left(z_{\star}\right) \sigma^{\prime}\left(z_{k}\right) z_{\star}\right]\right. \tag{3.12}
\end{align*}
$$
for $\left(z_{\star}, z_{k}\right)$ jointly Gaussian variables with unit variance and correlation $1 / d\left\langle w_{\star}, w_{0, k}\right\rangle= O\left(d^{-1 / 2}\right)$. Expanding in the limit $d \rightarrow \infty$, one finds that the resulting expectation is of order $\Theta_{d}(1)$ - see [Arn+24b] for the derivation.

The key difference between eq. (3.12) and eq. (3.7) is that the former takes the form
$\mathbb{E}[\psi(x, y)]$, where $\psi: \mathbb{R}^{d+1} \rightarrow \mathbb{R}$ is a joint transformation of both covariates and labels. This corresponds to a statistical query (SQ) in the sense of [Kea98], and defines a richer class of algorithms than correlational statistical queries (CSQ). For Gaussian single-index models, a SQ lower bound of $n=\Omega\left(d^{k_{\star} / 2}\right)$ was established in [Dam+24], where the sample complexity is governed by the so-called generative exponent $k_{\star} \in \mathbb{Z}_{+}$, which is strictly smaller than the information-theoretic exponent. We will return to this point in chapter 4, where it will be discussed in the context of optimal algorithms for the GMIM.

\subsection*{3.3 From weak recovery to generalisation}

So far, our discussion has focused only on weak recovery, i.e. the first step in the step-wise training in definition 3.1.1. In this section, we discuss the implications to generalisation once the second layer is trained.

Intuitively, once a subspace $U \subset \operatorname{span}\left(W_{\star}\right)$ of the indices has been weakly learned during training, the contribution of the target lying in this subspace should no longer contribute to the risk. In the most favourable case, all the energy of the target function supported on $U$ is effectively removed from the error, leaving only the orthogonal component to be fitted. This intuition can be formalised in the following conjecture, which provides a lower bound on the risk.

Conjecture 3.3.1 ([Dan+24a], informal). Assume that $\min (n, p)=\Theta\left(d^{\kappa}\right)$ and that the learned first layer weights $\hat{W}$ span a subspace $U \subseteq \operatorname{span}\left(W_{\star}\right)$. Then, the risk of ridge regression on the second-layer weights is lower-bounded as
$$
\begin{equation*}
\mathbb{E}\left[\left(f_{\star}(x)-f\left(x ; \hat{a}_{\lambda}, \hat{W}\right)\right)^{2}\right] \geq\left\|P_{U,>\kappa} f_{\star}\right\|_{L^{2}\left(\gamma_{d}\right)}^{2}-o(1) \tag{3.13}
\end{equation*}
$$
where $P_{U,>\kappa}$ is the projector of the target $f_{\star}$ into the polynomials of degree $>\kappa$ which are orthogonal to the learned subspace
$$
\begin{equation*}
P_{U,>\kappa} f_{\star}(x)=\sum_{m>\kappa} \sum_{\substack{\alpha \in \mathbb{Z}_{+}^{d} \\|\alpha|=m}} C_{\alpha}\left(P_{U} x\right) H_{\alpha}\left(x^{\perp}\right) \tag{3.14}
\end{equation*}
$$

Proving conjecture 3.3.1 in full generality is a challenging open problem, and numerical evidence can be found in [Dan+24a]. Nevertheless, we can show it holds in the particular case of the proportional asymptotics.

Theorem 3.3.1 ([Dan+24a]). Conjecture 3.3.1 holds in the proportional regime $d \rightarrow \infty$ with $n, p=\Theta(d)$.

Together with theorem 3.2.1, this results show that if $f_{\star}$ has leap $\ell_{\star} \in\{0,1\}$, in the
proportional regime the network can learn at least a single-index approximation of the target function $f_{\star}(x) \approx g\left(\left\langle\theta_{\star}, x\right\rangle\right)+$ noise .

\subsection*{3.4 Sharp asymptotics}

Theorem 3.3.1 establishes a lower bound on what can be learned in the proportional regime. We now examine this result more closely, aiming at an exact characterisation of feature learning after a single gradient step.

For the sake of clarity, let's repeat the setting we will be focusing in this section. Let $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[N]\right\}$ denote the training data, which we assume has been drawn from a Gaussian single-index model:
$$
\begin{equation*}
y_{i}=g\left(\left\langle w_{\star}, x_{i}\right\rangle\right), \quad w_{\star} \in \mathbb{S}^{d-1}(\sqrt{d}), \quad x_{i} \sim \mathcal{N}\left(0,1 / d I_{d}\right) \tag{3.15}
\end{equation*}
$$

Since we will be interested in the proportional regime, thanks to theorem 3.3.1 this is without loss of generality. Let $N=n_{0}+n$ denote a split of the data in two disjoin batches, and consider one step of SGD:
$$
\begin{equation*}
w_{1, k}=w_{0, k}-\eta \nabla_{w} \frac{1}{n_{0}} \sum_{i=1}^{n_{0}}\left(g\left(\left\langle w_{\star}, x_{i}\right\rangle\right)-f\left(x_{i} ; W_{0}, a_{0}\right)\right)^{2} . \tag{3.16}
\end{equation*}
$$
from initial condition $w_{k, 0} \sim \operatorname{Uni}\left(\mathbb{S}^{d-1}(\sqrt{d})\right)$ and $a_{k, 0}$. We will be interested in the following ERM problem
$$
\begin{equation*}
\hat{a}_{\lambda}=\underset{a \in \mathbb{R}^{p}}{\arg \min } \sum_{i=1}^{n}\left(g\left(\left\langle w_{\star}, x_{i}\right\rangle\right)-f\left(x_{i} ; W_{1}, a\right)\right)^{2}+\lambda\|a\|_{2}^{2} \tag{3.17}
\end{equation*}
$$
for a two-layer neural network $f(x ; W, a)=1 / \sqrt{p}\langle a, \sigma(W x)\rangle$ in the feature rich proportional asymptotics where $d \rightarrow \infty$ with:
$$
\begin{equation*}
\frac{n}{d} \rightarrow \alpha, \quad \frac{n_{0}}{d} \rightarrow \alpha_{0}, \quad \frac{p}{d} \rightarrow \gamma, \quad \frac{\eta}{d} \rightarrow \tilde{\eta}, \quad \sqrt{p} a_{0, k} \rightarrow \tilde{a}_{0, k} \tag{3.18}
\end{equation*}
$$
where the right-hand side quantities are $\Theta_{d}(1)$.
Remark 3.4.1 (Unbalanced initialisation). Note that the above is slightly more general than the assumptions we made in section 3.1. In particular, we do not require initialisation to be balanced.

As in the random features case discussed in Chapter 2, deriving sharp asymptotics requires analysing the limiting behaviour of the feature matrix $\Phi_{i k}=\sigma\left(\left\langle w_{1, k}, x_{i}\right\rangle\right)$. At initialisation, this was achieved via Gaussian equivalence; here, an analogous result is needed.

\subsection*{3.4.1 Equivalent spiked random features model}

The starting point is to have a sharper control of the gradient update. By separating the activation in the linear and non-linear parts on the Hermite basis $\sigma(z)=\mu_{1} z+\sigma_{>1}(z)$ in eq. (3.16), one can show that the update can be re-writen as:
$$
\begin{equation*}
W_{1}=W_{0}+u v^{\top}+\Delta \tag{3.19}
\end{equation*}
$$
where:
$$
\begin{equation*}
u=\frac{\mu_{1} \eta a_{0}}{\sqrt{p}}, \quad v=\frac{X^{\top} y}{n_{0}} \tag{3.20}
\end{equation*}
$$
and $\Delta$ account for the remaining, high-frequency terms. Note that $u \in \mathbb{R}^{p}$ is proportional to the second-layer weights at initialisation, while $v \in \mathbb{R}^{d}$ is the signal part of the gradient. Indeed, $v$ can be seen as implementing an average over the gradient of $f_{\star}$ :
$$
\begin{equation*}
v=\frac{1}{n_{0}} \sum_{i=1}^{n_{0}} x_{i} g\left(\left\langle w_{\star}, x_{i}\right\rangle\right) \xrightarrow{n_{0} \rightarrow \infty} \mathbb{E}\left[g^{\prime}\left(\left\langle w_{\star}, x\right\rangle\right) w_{\star}\right]=c_{1} w_{\star} \tag{3.21}
\end{equation*}
$$
where $c_{1}=\mathbb{E}\left[g^{\prime}(z)\right]$. Indeed, this approximation is good as soon as $n_{0}=\Theta\left(d^{1+\delta}\right)$, i.e. $\alpha_{0} \rightarrow \infty$. It is easy to see that the rows of the high-frequency part of the gradient $\Delta_{k} \in \mathbb{R}^{d}$ are independent, and one can show they satisfy the following properties.

Lemma 3.4.1 ([Dan+24a], informal). With high-probability on as $d \rightarrow \infty$ with $n_{0}, p, \eta= \Theta(d)$ :
- Vanishing correlation with the signal:
$$
\begin{equation*}
\left\langle\Delta_{k}, w_{\star}\right\rangle=O\left(\frac{\operatorname{polylog}(d)}{p \sqrt{d}}\right) \tag{3.22}
\end{equation*}
$$
- Operator norm:
$$
\begin{equation*}
\|\Delta\|_{\mathrm{op}}=O\left(\frac{\operatorname{polylog}(d)}{\sqrt{d}}\right) \tag{3.23}
\end{equation*}
$$
- Orthogonality:
$$
\begin{equation*}
\left\langle\Delta_{k}, \Delta_{l}\right\rangle=O\left(\frac{\operatorname{polylog}(d)}{p^{2} \sqrt{d}}\right), \quad k \neq l \tag{3.24}
\end{equation*}
$$

Intuitively, we would like to treat $W_{1}$ as a spiked matrix model, where $W_{0}+\Delta$ plays the role of the bulk and $u v^{\top}$ is a rank-one spike. However, this is not straightforward: while
both $\Delta$ and $W_{0}$ have independent and almost orthogonal rows, differently from $W_{0}$, the rows of $\Delta$ are anisotropic, making the analysis challenging. It can be shown, however, that the anisotropic components of $\Delta$ are of $O\left(\alpha_{0}\right)$, meaning that in the limit $\alpha_{0} \rightarrow \infty$ we can approximate $W_{1}$ by a isotropic spiked model. Together with eq. (3.21), this yields the following result.

Lemma 3.4.2 ([Dan+25]). For any $\delta>0$, in the limit $d \rightarrow \infty$ with $n, p, \eta=\Theta(d)$ and $n_{0}=\Theta\left(d^{1+\delta}\right)$ the first gradient step can be approximated by a isotropic spiked matrix model:
$$
\begin{equation*}
\left\|W_{1}-\left(F+c_{\star} u w_{\star}^{\top}\right)\right\|_{\mathrm{F}} \rightarrow 0, \quad \text { a.s. } \quad \mathrm{d} \rightarrow \infty . \tag{3.25}
\end{equation*}
$$
where $w_{\star} \in \mathbb{S}^{d-1}(\sqrt{d}), u=\gamma^{-1} \mu_{1} \tilde{\eta} \tilde{a}_{0}$ and $F \in \mathbb{R}^{p \times}$ is a matrix i.i.d. rows satisfying $\left\langle f_{k}, f_{l}\right\rangle=d \delta_{k l}\left(1+\Theta\left(d^{-1 / 2}\right)\right)$.

This result effectively means that studying the two-step training procedure in the proportional asymptotics is equivalent to studying the ERM problem in eq. (3.17) with the following spiked random features model (sRF) [Cui+24]:
$$
\begin{equation*}
\min _{a \in \mathbb{R}^{p}} \sum_{i=1}^{n}\left(g\left(\left\langle w_{\star}, x_{i}\right\rangle\right)-\left\langle a, \sigma\left(F x_{i}+u\left\langle v, x_{i}\right\rangle\right)\right\rangle\right)^{2}+\lambda\|a\|_{2}^{2} \tag{3.26}
\end{equation*}
$$
with $\lim _{d \rightarrow \infty} 1 / d\left\langle v, w_{\star}\right\rangle=c_{1}$.

\subsection*{3.4.2 Conditional Gaussian equivalence}

The final step in characterising the risk is to approximate the spiked feature matrix $\Phi= \sigma\left(X F^{\top}+X v u^{\top}\right)$ in the high-dimensional limit. As in the random features model, this relies on an equivalence result showing that only the low-frequency components of the features contribute meaningfully to the error, while the high-frequency components act as effective noise. Unlike the random features case, however, this approximation retains information about the component of the target function already captured during training. In other words, the learned features are crucially correlated with the index $w_{\star}$.

Theorem 3.4.1 ([Dan+24a], informal). Consider the spiked random features model with features:
$$
\begin{equation*}
\Phi_{i k}=\sigma\left(\left\langle f_{k}, x_{i}\right\rangle+u_{k}\left\langle v, x_{i}\right\rangle\right) \tag{3.27}
\end{equation*}
$$

Define the linearised feature map:
$$
\begin{equation*}
G_{i k}=\mu_{0}\left(u_{k}\langle v, x\rangle\right)+\mu_{1}\left(u_{k}\langle v, x\rangle\right)\left\langle f_{k}, x_{i}\right\rangle+\mu_{\star}\left(u_{k}\langle v, x\rangle\right) Z_{i k}, \tag{3.28}
\end{equation*}
$$
where $Z_{i k} \sim \mathcal{N}(0,1), \kappa=\langle v, x\rangle$ and:
$$
\begin{align*}
& \mu_{0}(\kappa)=\mathbb{E}[\sigma(z+\kappa)] \\
& \mu_{1}(\kappa)=\mathbb{E}[z \sigma(z+\kappa)] \\
& \mu_{\star}(\kappa)=\sqrt{\mathbb{E}\left[\sigma^{2}(z+\kappa)\right]-\mu_{1}(\kappa)^{2}-\mu_{0}(\kappa)^{2}} \tag{3.29}
\end{align*}
$$
where $z \sim \mathcal{N}(0,1)$. Then, in the proportional high-dimensional limit the test error of the minimiser in eq. (3.26) is asymptotic to the test error of the conditional equivalent problem with linearised features eq. (3.28).

Remark 3.4.2 (cGET beyond sRF). The intuition behind the derivation of theorem 3.4.1 is that the non-Gaussian components of the features span only a low-dimensional subspace, while the remaining directions behave as isotropic Gaussian. This idea was first introduced in [Dan+23], where it was used to establish conditional universality in mixture models. ${ }^{30}$ We conjecture that this principle extends beyond these two settings, to any problem in which the non-Gaussian components of the features influence the risk only through a limited number of directions.

\subsection*{3.4.3 High-dimensional asymptotics}

Combining the characterisation of the gradient and the conditional Gaussian equivalence for the features allow us to derive a sharp characterisation of the risk in the proportional high-dimensional regime, akin to the results discussed of chapter 2.

Theorem 3.4.2 ([Cui+24; Dan+25], informal). Assume that $\tilde{a}_{0, k}$ is drawn i.i.d. from a finite vocabulary of size $k=\Theta_{d}(1)$ with probabilities $\left(\pi_{q}\right)_{q \in[k]}$. Then, in the limit $d \rightarrow \infty$ with $n, p, \eta=\Theta_{d}(d)$ and $n_{0}=\Theta_{d}\left(d^{1+\delta}\right)$ with $\delta>0$, the excess risk of the minimiser in eq. (3.17) admits a deterministic equivalent:
$$
\begin{equation*}
\left|R\left(\hat{a}_{\lambda}\right)-\mathrm{R}(\alpha, \gamma, \lambda, \tilde{\eta}, \pi)\right| \rightarrow 0, \quad \text { a.s. } \quad d \rightarrow \infty \tag{3.30}
\end{equation*}
$$

The explicit formulas for R are rather cumbersome and are omitted here for brevity; we refer the interested reader to the original works [Cui+24; Dan+25].

Remark 3.4.3 (One step vs. sRF). A deterministic equivalent for the risk, analogous to theorem 3.4.2, can be derived for the spiked random features model in the regime $n_{0}=\Theta_{d}(d)$ (i.e. $\alpha_{0}=\Theta_{d}(1)$ ) under isotropic $F$. However, as discussed in section 3.4.1, this provides only an approximation to the full bulk, which in this regime contains anisotropic corrections.

\footnotetext{
${ }^{30}$ A Gaussian mixture model can also be expressed as a spiked matrix model $X=y \mu^{\top}+Z$, but with the spike appearing in the covariates rather than in the weights.
}

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-082.jpg?height=629&width=1419&top_left_y=199&top_left_x=275}
\captionsetup{labelformat=empty}
\caption{Figure 3.3: (Left) Generalisation error of learning of the isotropic sRF model as a function of $\alpha={ }^{n} / p$ for different values of batch size $\alpha_{0}=n_{0} / d, g=\sin , \sigma=\tanh , \tilde{\eta}=1, \lambda=0.1$ and uniform initialisation $\tilde{a}=1_{p}$. Solid lines denote theoretical results from a generalisation of theorem 3.4.2 to $\alpha_{0}=\Theta_{d}(1)$, and crosses denote finite size simulations with $d=2000$. The dashed black line represents the lowest achievable MSE for kernel/linear methods. (Right) Upper (orange) and lower (blue) bounds for the approximation of a sine function $g=\sin$ with $\sigma=\tanh$ as predicted from corollary 3.4.1. Figures from [Cui+24].}
\end{figure}

Obtaining a sharp characterisation of the risk for the anisotropic spiked random features model remains an open problem.

Theorem 3.4.2 provides a sharp characterisation of feature learning after a single gradient step, yielding not only the asymptotic risk but also an effective description of how the network adapts its features to the low-dimensional structure of the target, as a function of ( $\alpha, \gamma, \tilde{\eta}, \tilde{a}$ ). In Figure 3.3 (left), we compare the best achievable risk of kernel methods at $n=\Theta(d)$, as characterised in section 2.4, with the risk attained after one step of training for different batch sizes $\alpha=n_{0} / d$. While the performance at initialisation is always lower bounded by that of the best linear method (theorem 2.4.1), a single gradient step with moderate sample complexity surpasses this high-dimensional bottleneck thanks to the adaptivity of the features to the target.

The explicit formulas in theorem 3.4.2 can be considerably simplified in the case where the readout layer weights are initialised homogeneously $a_{0}=1 / \sqrt{p} 1_{p}$. From the exact formulas, one can derive interpretable lower and upper bounds from the risk.

Corollary 3.4.1 ([Cui+24], informal). Under the same setting of section 3.4.3 with the additional assumption that $\tilde{a}_{0}=1_{p}$, the excess risk of ridge regression satisfies the following

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-083.jpg?height=691&width=1415&top_left_y=203&top_left_x=374}
\captionsetup{labelformat=empty}
\caption{Figure 3.4: (Left) Asymptotic spectral density of the features empirical covariance matrix before (dashed blue) and after (solid red) training with one-step of SGD. The lines denote the theoretical predictions, while the green histogram denotes finite size simulations. (Right) Risk as a function of $\alpha=n / p$ for different vocabulary sizes $k \in[4]$ and $\lambda=0.01, \tilde{\eta}=0.5$, $\gamma=1.5$. Solid curves denote the theoretical predictions from theorem 3.4.2, and dots denote simulations with $p=2048$. Figure from [Dan+25].}
\end{figure}
upper and lower bounds under optimal choice of regularisation $\lambda \geq 0$ :
$$
\begin{align*}
& \inf _{\lambda \geq 0} \mathrm{R}(\alpha, \gamma, \lambda, \tilde{\eta}) \leq \inf _{\nu_{1}} \mathbb{E}_{\kappa}\left[\left(g(\kappa)-\nu_{1} \mu_{0}(\kappa)\right)^{2}\right],  \tag{3.31}\\
& \inf _{\lambda \geq 0} \mathrm{R}(\alpha, \gamma, \lambda, \tilde{\eta}) \geq \inf _{\nu_{1}, \nu_{2}} \mathbb{E}_{\kappa}\left[\left(g(\kappa)-\nu_{1} \mu_{0}(\kappa)-\nu_{2} \mu_{1}(\kappa) \kappa\right)^{2}\right] . \tag{3.32}
\end{align*}
$$
where $\kappa \sim \mathcal{N}(0,1)$.
The upper bound (3.31) corresponds to Lemma 6 of [Ba+22] in the case of uniform readout initialisation $a_{0}=1_{p} / \sqrt{p}$, and is attained in the limit $\lambda \rightarrow \infty$. The lower bound (3.32), by contrast, shows that the risk cannot fall below the $L^{2}\left(\gamma_{1}\right)$ distance between the target link function $g$ and the span of $\left\{\mu_{0}, \tilde{\mu}_{1}\right\}$, where $\tilde{\mu}_{1}(\kappa)=\kappa \mu_{1}(\kappa)$, with the best approximation given by the orthogonal projection of $g$ onto this span. Figure 3.3 (right) illustrates the functions that realise the upper and lower bounds, and how these compare to the target $g$. Finally, in the random features limit the functions $\mu_{0}(\kappa)$ and $\mu_{1}(\kappa)$ collapse to constants independent of $\kappa$, restricting the class of learnable functions to linear ones - consistent with the discussion in Section 2.4. This result therefore give us a low-dimensional summary of how the high-dimensional features adapt after one step of SGD.

One of the steps in the characterisation of the asymptotic risk in theorem 3.4.2 involves controlling the empirical covariance of the feature matrix, $\hat{\Sigma}_{n}=1 / n \Phi^{\top} \Phi$. A corollary of this result is a deterministic equivalent for $\hat{\Sigma}_{n}$, from which the asymptotic spectral density can be derived; see [Dan+25] for explicit formulas. Figure 3.4 (left) compares the bulk of the
asymptotic spectral density of the empirical feature matrix before and after training. Relative to the initialisation spectrum ${ }^{31}$, training produces a modified bulk with broader support and heavier tails. This theoretical prediction resonates with a range of empirical findings [MM21; MPM21; Wan+24], which have reported the emergence of heavier-tailed spectra following feature learning, often correlating with improved generalisation. Notably, this phenomenon persists even when networks are trained with multiple large stochastic gradient steps or adaptive optimisers such as Adam [Kin14], as observed empirically in [Wan+24].

Remark 3.4.4 (Readout initialisation). A consequence of the theory in [Cui+24; Dan+25] is that the effective number of parameters in the high-dimensional limit is proportional to the number of elements of the alphabet in which $a_{0, j}$ is initialised. This implies that adding diversity in the initial weights $a_{0, j}$ increases the expressivity of the network. Indeed, from the conditional Gaussian equivalent characterisation in theorem 3.4.1, for a vocabulary $V$, the functional basis $\left\{\mu_{0}(\omega \cdot), \tilde{\mu}_{1}(\omega \cdot)\right\}_{\omega \in V}$, thereby allowing the network to span a larger class of functions. This implies that the functional space spanned by these functions is generically of dimension $2|V|$ for non-uniform readout initializations $a_{0}$, compared to just 2 in the uniform readout case. Figure 3.4 (right) illustrates how a larger vocabulary size for a given task leads to an improvement in the risk.

\footnotetext{
${ }^{31}$ Given by a shifted Marchenko-Pastur distribution due to Gaussian universality, see eq. (2.67)
}

\section*{4 Fundamental limitations}

In this chapter, we examine the fundamental computational limits of learning Gaussian multiindex models with limited data in the high-dimensional regime. Our focus is on classifying which multi-index functions are computationally tractable and which are intrinsically hard to learn, depending on how the link function couples the different indices. This analysis serves as a benchmark for the results developed in chapters 2 and 3 on two-layer neural networks, providing a reference point against which the benefits and limitations of feature learning can be assessed.

The results discussed in sections 4.2 and 4.3 are based on [Tro+25], while the results discussed in section 4.4 are based on [Def+25]. The discussion is partially inspired from a lecture taught on these results at the Statistical Physics \& Machine Learning: moving forward summer school in August 2025 [Lou25].

\subsection*{4.1 Approximate message passing}

Let $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ denote a batch of training data drawn from the Gaussian multi-index model introduced in definition 1.3.2, which we recall here for convenience:
$$
\begin{equation*}
y_{i} \sim \mathrm{P}_{y}\left(\cdot \mid W_{\star} x_{i}\right), \quad x_{i} \sim \mathcal{N}\left(0,1 / d I_{d}\right) \quad \text { i.i.d. } \tag{4.1}
\end{equation*}
$$
where $\mathrm{P}_{y}$ is the likelihood parametrising the link function and $W_{\star} \in \mathbb{R}^{r \times d}$ are the indices, which in this chapter we will assume are Gaussian i.i.d. matrices.

Consider the most favourable scenario where the link function (or likelihood) $\mathrm{P}_{y}$ and the distribution of the indices $P_{W}$ are known to the statistician, who seeks to estimate the specific realisation of the indices $W_{\star} \sim p_{W}$ that generated the training data $\mathcal{D}$, also known as the Bayes-optimal scenario. Under the square loss, the estimator achieving the best possible risk is given by the posterior mean:
$$
\begin{equation*}
\text { mmse }=\min _{\hat{W} \in \mathbb{R}^{r \times d}} \mathbb{E}\left[\left\|W_{\star}-\hat{W}(\mathcal{D})\right\|_{\mathrm{F}}^{2}\right]=\mathbb{E}\left[\left\|W_{\star}-\mathbb{E}[W \mid \mathcal{D}]\right\|_{\mathrm{F}}^{2}\right] \tag{4.2}
\end{equation*}
$$
where the posterior distribution is explicitly written as
$$
\begin{equation*}
p(W \mid \mathcal{D})=\frac{p(W)}{Z_{d}(\mathcal{D})} \prod_{i=1}^{n} \mathrm{P}_{y}\left(y_{i} \mid W x_{i}\right) \tag{4.3}
\end{equation*}
$$

Hence, the marginals of this posterior distribution characterise the information-theoretic limits of recovery. Analysing them when $d$ is large, however, is notoriously challenging: sampling from $p(W \mid \mathcal{D})$ is, in the worst case, computationally intractable, requiring time exponential in the dimension.

Our main tool in the following will be the approximate message passing algorithm. This is an iterative algorithm that seeks to approximate the marginals of the posterior eq. (4.3) from an initial guess $\hat{W}_{0}$ :
$$
\begin{align*}
\Omega_{t} & =X f_{\text {in }}\left(B_{t}, A_{t}\right)-g_{\text {out }}\left(y, \Omega_{t-1}, V_{t}\right) V_{t}^{\top}  \tag{4.4}\\
B_{t+1} & =X^{\top} g_{\text {out }}\left(y, \Omega_{t}, V_{t}\right)-f_{\text {in }}\left(B_{t}, A_{t}\right) A_{t}^{\top} \tag{4.5}
\end{align*}
$$
where $\Omega_{t} \in \mathbb{R}^{n \times r}$ and $B_{t} \in \mathbb{R}^{d \times r}$ are matrices with rows $\omega_{i}, b_{j} \in \mathbb{R}^{r}$, respectively, and $f_{\text {in }}(; A): \mathbb{R}^{r} \rightarrow \mathbb{R}^{r}$ and $g_{\text {out }}(y, ; V): \mathbb{R} \times \mathbb{R}^{r} \rightarrow \mathbb{R}$ are two vector-valued functions acting row-wise on the matrices $B_{t}, \Omega_{t}$ :
$$
\begin{equation*}
g_{\text {out }}(y, \omega, V)=\mathbb{E}_{z \sim \mathcal{N}\left(0, I_{r}\right)}\left[V^{-1}(z-\omega) \mathrm{P}_{y}(y \mid z)\right], \quad f_{\text {in }}(b, A)=\left(I_{r}-A\right)^{-1} b \tag{4.6}
\end{equation*}
$$
and $A_{t}, V_{t}$ are given by:
$$
\begin{equation*}
A_{t}=\frac{1}{d} \sum_{i=1}^{n} \nabla_{\omega_{i}} g_{\text {out }}\left(y_{i}, \omega_{i}, V_{i}\right), \quad V_{t}=\frac{1}{d} \sum_{j=1}^{d} \nabla_{b_{j}} f_{\text {in }}\left(b_{j}, A_{j}\right) \tag{4.7}
\end{equation*}
$$

Finally, the estimate of $W_{\star}$ after $T$ steps is obtained by $\hat{W}_{\text {amp }}=f_{\text {in }}\left(B_{T}, A_{T}\right)^{\top}$.
Intuitively, the AMP iterates in eq. (4.4) can be viewed as a two-step procedure: first estimating the pre-activations $z \in \mathbb{R}^{r}$ from the observations $y=g(z)$, and then recovering the indices $W \in \mathbb{R}^{r \times d}$ from the relation $z=W x$. The functions $f_{\text {in }}$ and $g_{\text {out }}$ defined in eq. (4.6) are precisely the Bayes-optimal denoisers for these two subproblems. Moreover, AMP is a first-order method: it requires only the evaluation of $r$-dimensional functions and matrix-vector multiplications by $X \in \mathbb{R}^{n \times d}$ and its transpose. For $r=O(1)$, the computational cost is therefore dominated by these multiplications, scaling linearly with the size of the data matrix, i.e. $\Theta(n d)$.

What distinguishes AMP from other first-order algorithms is that it is provably optimal in the proportional high-dimensional regime $d \rightarrow \infty$ with $n=\Theta(d)$. This has been proven in [CMW20; MW24], showing that AMP achieves the best possible performance among all first-order methods in this limit. As such, AMP provides a fundamental computational
benchmark for this class of algorithms.
The key fact that makes AMP a powerful theoretical tool is that its asymptotic performance can be tracked by a set of state evolution equations, which was first derived and proven for the Gaussian-multi index model in [Aub+18].

Lemma 4.1.1 (State evolution [Aub+18; GB23]). Let $\mathcal{D}=\left\{\left(x_{i}, y_{i}\right) \in \mathbb{R}^{d+1}: i \in[n]\right\}$ denote i.i.d. samples from the Gaussian multi-index model lemma 4.1.1. Run AMP from random initialisation $\hat{W}_{0} \in \mathbb{R}^{r \times d}$ with $\hat{w}_{0, k} \sim \mathcal{N}\left(0, I_{d}\right)$ i.i.d. Denote by $\hat{W}_{t}$ the resulting estimator at time $t \in[T]$. Then, in the high-dimensional limit $n, d \rightarrow \infty$ with fixed ratio $n / d \rightarrow \alpha=\Theta_{d}(1)$, constant $r, T=\Theta_{d}(1)$, the limiting overlaps satisfy:
$$
\begin{equation*}
\frac{1}{d} \hat{W}_{t} \hat{W}_{t}^{\top} \xrightarrow{P} M_{t}, \quad \frac{1}{d} \hat{W}_{t} W_{\star}^{\top} \xrightarrow{P} M_{t}, \tag{4.8}
\end{equation*}
$$
with $M_{t}$ satisfying the state evolution equations from initial condition $M_{0}$ iterated with:
$$
\begin{equation*}
M_{t+1}=F\left(M_{t}\right) \tag{4.9}
\end{equation*}
$$
where:
$$
\begin{equation*}
F\left(M_{t}\right)=G\left(\alpha \mathbb{E} I_{r} g\left[g_{\mathrm{out}}\left(Y_{t}, \sqrt{M_{t}} \xi, I_{r}-M_{t}\right)^{\otimes 2} I_{r} g\right]\right) \tag{4.10}
\end{equation*}
$$
where $G(M)=\left(I_{r}+M\right)^{-1} M \in \mathbb{R}^{r \times r}$ and the expectation is taken over the following effective process
$$
\begin{equation*}
Y_{t} \sim \mathrm{P}_{y}\left(\cdot \mid \sqrt{I_{r}-M_{t}} Z+\sqrt{M_{t}} \xi\right) \tag{4.11}
\end{equation*}
$$
with $Z, \xi \sim \mathcal{N}\left(0, I_{r}\right)$ independently. The asymptotic mean-squared error on the label prediction is then given by:
$$
\mathbb{E}\left[\left(y-g\left(\hat{W}_{t}(X, y) x\right)\right)^{2}\right] \xrightarrow{P} \mathbb{E}\left[\left(Y_{t}-g(Z)\right)^{2}\right]
$$
where the expectation is taken over the effective estimation process eq.(4.11) and $\xrightarrow{P}$ denotes convergence in probability w.r.t the training data as $n, d \rightarrow \infty$.

Remark 4.1.1. It can be shown that $F$ preserves the symmetry and positive semi-definite properties. Therefore, if $M_{0} \succeq 0$ is a symmetric p.s.d. matrix, so is $M_{t+1}=F\left(M_{t}\right)$ for every $t \in[T]$.

The state evolution equations reduce the task of analysing the fundamental computational bottlenecks of learning GMIM in the high-dimensional limit to studying a deterministic dynamical system on the cone of positive semi-definite matrices $M \in \mathbb{R}^{r \times r}$. Next, we can leverage lemma 4.1.1 to classify which problems are easy or hard for AMP in the high-dimensional limit.

\subsection*{4.2 Trivial, easy and hard subspaces}

Since in the Bayes-optimal scenario the prior distribution is known to the statistician, a natural choice of initial condition is $W_{0} \sim P_{W}$. Consequently, at initialisation the overlap matrix is element-wise small:
$$
\begin{equation*}
\frac{\left\langle\hat{w}_{k, 0}, w_{\star, k^{\prime}}\right\rangle}{d}=\tilde{O}_{\mathbb{P}}\left(d^{-1 / 2}\right) \tag{4.12}
\end{equation*}
$$

In the high-dimensional $d \rightarrow \infty$ limit, this implies that state evolution from a so-called uninformed initialisation reduces to the zero matrix, $M_{0}=0 \in \mathbb{R}^{r \times r}$. It is therefore necessary to examine the trajectory of state evolution eq. (4.9) starting from 0 . In particular, the first question is whether the zero matrix constitutes a fixed point.

Lemma 4.2.1 (Existence of uninformed fixed point). $M=0 \in \mathbb{R}^{r \times r}$ is a fixed point of the state evolution eq. (4.9) if and only if the following condition holds almost surely over the effective process $Y=g(Z)$ for $Z \sim \mathcal{N}\left(0, I_{r}\right)$ :
$$
\begin{equation*}
g_{\text {out }}\left(Y, 0, I_{r}\right)=\mathbb{E}[Z \mid Y]=\int_{\mathbb{R}^{r}} \frac{\mathrm{~d} z}{(2 \pi)^{d / 2}} e^{-\frac{1}{2}\|z\|_{2}^{2}} \mathrm{P}_{y}(Y \mid z)=0 \tag{4.13}
\end{equation*}
$$

This is an intrinsic property of the likelihood $\mathrm{P}_{y}(Y \mid \cdot)$, and it is satisfied for instance if $\mathrm{P}_{y}$ is an odd function of $z$.

\subsection*{4.2.1 Trivial subspace}

If $M=0$ is not a fixed point of eq. (4.9), then $M_{1}=F\left(M_{0}\right) \succ 0$. In other words, a single iteration of AMP from the initialisation suffices - regardless of how small the sample complexity $\alpha>0$ may be - to weakly recover a subspace $T_{\star}$ of dimension $\operatorname{rank}\left(M_{1}\right)>0$, in the sense of eq. (1.12). We refer to this subspace $T_{\star} \subset \operatorname{span}\left(W_{\star}\right)$ as a trivial subspace. More formally, this can be define as follows.

Definition 4.2.1 (Trivial subspace). Let $H_{\star} \subset \operatorname{span}\left(W_{\star}\right)$ denote the subspace spanned by the vectors $v \in \mathbb{R}^{r}$ satisfying:
$$
\begin{equation*}
\left\langle g_{\mathrm{out}}\left(Y, 0, I_{r}\right), v\right\rangle=\lim _{d \rightarrow \infty} \mathbb{E}\left[\left\langle W_{\star}^{\top} v, x\right\rangle \mid Y=y\right]=0 \tag{4.14}
\end{equation*}
$$
where equality holds almost surely over $Y=g(Z)$ with $Z \sim \mathcal{N}\left(0, I_{r}\right)$. The trivial subspace $T_{\star}$ is define as the orthogonal complement of $H_{\star}$, i.e. $\operatorname{span}\left(W_{\star}\right)=T_{\star} \oplus H_{\star}$

As previously said, trivial subspaces can be learned at any sample complexity by a single step of AMP.

Theorem 4.2.1. For any $\alpha>0$, with high-probability as $d \rightarrow \infty$, the AMP algorithm in eq. (4.4) weakly recovers $T_{\star}$ as per eq. (1.12) in a single iteration.

Example 4.2.1. To get some intuition, we can have a look at a few examples of trivial subspaces.
- For single-index models ( $r=1$ ), $T_{*}$ is one dimensional if and only if $g$ is non-even, e.g. $g(z)=\mathrm{He}_{3}(z)$. This follows from requiring that $g_{\text {out }}(y, 0,1) \neq 0$ for at least one value of $y$. In particular, on any open interval where $g_{\text {out }}$ is invertible we have $g_{\text {out }}=g^{-1}$.
- For a linear multi-index model, $g(z)=\sum_{k=1}^{r} z_{i}, T_{\star}$ is spanned by $1_{r} \in \mathbb{R}^{r}$ (all-one vector).
- For a committee $g(z)=\sum_{k=1}^{r} \operatorname{sign}\left(z_{k}\right)$, the trivial subspace $T_{\star}$ is again 1 d , spanned by $1_{r} \in \mathbb{R}^{r}$.
- For monomials $g(z)=z_{1} \ldots z_{r}$, the trivial subspace $T_{\star}$ is non-empty if and only if $p=1$.
- For leap one staircase functions [AAM23]:
$$
\begin{equation*}
g(z)=z_{1}+z_{1} z_{2}+z_{1} z_{2} z_{3}+\ldots \tag{4.15}
\end{equation*}
$$

The trivial subspace is $T_{\star}=\mathbb{R}^{r}$ and is spanned by the canonical basis. In other words, AMP learns all the directions with a single step for any $\alpha>0$.

Theorem 4.2.1 already highlights a stark contrast between one-pass SGD and AMP. Indeed, certain functions that can be learned with arbitrarily small sample complexity by a single step of AMP require diverging sample complexity under one-pass SGD. This is exemplified by the cubic single-index function $g(z)=h_{3}(z)$, which is trivial for AMP but, as shown in theorem 3.2.1, requires $n=\Theta\left(d^{2}\right)$ samples for weak recovery under one-pass SGD. As discussed in section 3.2.3, this inefficiency of one-pass SGD can be understood within the statistical query framework as a separation between CSQ and SQ queries. A similar analogy holds for AMP.

Remark 4.2.1 (Optimal label pre-processing). The condition in lemma 4.2.1 admits a natural interpretation in the framework of statistical queries [Kea98]. Specifically, the denoiser $g_{\text {out }}$ can be viewed as a non-linear transformation of the labels, $y \mapsto g_{\text {out }}\left(y, 0, I_{r}\right)$. From this perspective, the condition for the existence of a non-empty trivial subspace translates into the requirement
$$
\begin{equation*}
\mathbb{E}\left[g_{\text {out }}\left(y, 0, I_{r}\right)^{\top} v\left\langle W_{\star}^{\top} v, x\right\rangle\right]=\mathbb{E}\left[\mathbb{E}\left[\left\langle W_{\star}^{\top} v, x\right\rangle \mid Y=y\right]^{2}\right] \neq 0 \tag{4.16}
\end{equation*}
$$
where $v \in T_{\star}$. The left-hand side can be seen as a statistical query of the type $\mathbb{E}[\psi(y) \phi(x)]$ with label pre-processing $\varphi=g_{\text {out }}$. In fact the denoiser $g_{\text {out }}$ is the optimal such transformation in the sense that when $g_{\text {out }}$ fails to obtain a linear correlation along $v$, i.e when $v \in T_{\star}$, then no transformation can.

\subsection*{4.2.2 Easy subspace}

On the other hand, if $M=0$ is a fixed point of eq. (4.9), two qualitatively distinct behaviours may arise: it may be an unstable fixed point (repeller) or a stable fixed point (attractor) of the dynamics. These scenarios have markedly different implications. If we initialise $\hat{W} 0$ such that $\left\|M_{0}\right\|_{\mathrm{F}} \approx \epsilon>0$ with $\epsilon$ arbitrarily small, then in the case of a repeller we have $M 1$ moving away from 0 , whereas in the case of an attractor the dynamics drive $M_{1}$ back towards 0 . In particular, if $M=0$ is an attractor, a random initialisation does not suffice for AMP to develop a meaningful correlation with $W_{\star}$ at later times. To determine the stability of a fixed point, one must examine the Jacobian of $F$ around $M=0$ :
$$
\begin{equation*}
F(M) \approx \alpha \mathcal{F}(\delta M)+O\left(\|\delta M\|^{2}\right) \tag{4.17}
\end{equation*}
$$
where $\mathcal{F}(\delta M)$ is a linear operator on the cone $\mathcal{S}_{r}^{+}$of p.s.d. matrices of dimension $r$ :
$$
\begin{equation*}
\mathcal{F}(M)=\mathbb{E}\left[G(Y) M G(Y)^{\top}\right] . \tag{4.18}
\end{equation*}
$$
where the expectation is with respect to $Y=g(Z)$ with $Z \sim \mathcal{N}\left(0, I_{r}\right)$, and the operator $\hat{G}$ is given by:
$$
\begin{equation*}
\hat{G}(y)=\nabla_{\omega} g_{\text {out }}\left(y, 0, I_{r}\right)=\mathbb{E}\left[Z Z^{\top}-I_{r} \mid y\right] \in \mathbb{R}^{r \times r} \tag{4.19}
\end{equation*}
$$

The stability of the $M=0$ fixed point is then closely related to the operator norm of $\mathcal{F}$ on the psd cone:

Lemma 4.2.2 ([Tro+25]). If $M=0 \in \mathbb{R}^{r \times r}$ is a fixed point of the state evolution equations. Then, it is an unstable fixed point if and only if $\|\mathcal{F}(M)\|_{\mathrm{F}}>0$ and $n>\alpha_{c} d$, where the critical sample complexity $\alpha_{c}$, known as the weak recovery threshold, is given by:
$$
\begin{equation*}
\frac{1}{\alpha_{c}}=\sup _{\substack{M \in \mathbb{R}^{r \times r} \\\|M\|_{F}=1}}\|\mathcal{F}(M)\|_{\mathrm{F}}, \tag{4.20}
\end{equation*}
$$

Moreover, if $\mathcal{F}(M) \neq 0$, there exists at least one $M_{\star} \neq 0 \in \mathcal{S}_{r}^{+}$achieving the above supremum. While if $\mathcal{F}(M)=0$, then $M=0$ is a stable fixed point for any $n=\Theta(d)$.

This implies that for $\alpha>\alpha_{c}$, iterating the state evolution equations eq. (4.9) will eventually move us away from initialisation, provided we have $M_{0} \neq 0$.

We can further characterise the subspace learned in this case, which we denote the easy subspace:

Definition 4.2.2 (Easy subspace $E_{\star}$ ). Let $H_{*} \subset \operatorname{span}\left(W_{\star}\right)$ denote a subspace of directions $v \in \mathbb{R}^{r}$ satisfying
$$
\begin{equation*}
\langle v, \hat{G}(Y) v\rangle=0 \tag{4.21}
\end{equation*}
$$
almost surely over $Y=g(Z), Z \sim \mathcal{N}\left(0, I_{r}\right)$. We define the easy subspace $E_{\star}$ as the orthogonal complement of $H_{\star}$, i.e. $\operatorname{span}\left(W_{\star}\right)=E_{\star} \oplus H_{\star}$

The main difficulty in proving that AMP successfully learns the easy subspace for $\alpha>\alpha_{c}$ from the state evolution equations with random initialisation lies in the fact that $M=0$ is, by construction, a fixed point of the dynamics. A standard way to circumvent this issue is to assume an arbitrarily small (yet $\Theta_{d}(1)$ ) initial overlap, and to show that AMP converges to the easy subspace within a time that does not diverge too rapidly as this initial correlation tends to zero. Formally, this is equivalent to assuming access to an arbitrarily noisy version of $W_{\star}$, referred to as a side information channel:
$$
\begin{equation*}
S=\sqrt{\lambda} W_{\star}+\sqrt{1-\lambda} Z \tag{4.22}
\end{equation*}
$$
where $Z \in \mathbb{R}^{r \times d}$ is a random Gaussian matrix with $\mathcal{N}(0,1)$ entries, and $\lambda>0$ quantifies the amount of side information.

Theorem 4.2.2 ([Tro+25]). Let $M_{d, t}=1 / d \hat{W}_{t} W_{\star}{ }^{\top}$ denote the model-target overlap matrix at any finite time $t$. Suppose that $T_{\star}=0$ and consider the AMP algorithm eq. (4.4). Then, with high probability as $d \rightarrow \infty$ :
(i) For $\alpha \geq \alpha_{c}, \exists \delta>0$ such that for sufficiently small $\lambda, M_{d}^{t} \succ \delta M_{\star}$ for $t=\Theta(\log 1 / \lambda)$, where $M_{\star}$ is any of the extremisers defined in eq. (4.20). Furthermore, there exists an $\alpha \geq \alpha_{c}$ and a $\delta>0$ such that $M_{d}^{t} \succ \delta M_{E_{*}}$ in $t=\Theta(\log 1 / \lambda)$ iterations, where $M_{E^{\star}} \in \mathcal{S}_{r}^{+}$spans $E_{\star}$.
(ii) For $\alpha<\alpha_{c}$ however, $M_{d, t}=0$ is asymptotically stable i.e. there exist constants $\lambda^{\prime}<1$ and $C>0$ such that for $\lambda<\lambda^{\prime}, \sup _{t \geq 0}\left\|M_{d}^{t}\right\| \leq C \sqrt{\lambda}$.

Remark 4.2.2 (Relationship with the literature). The computational weak learnability threshold for single-index models were first established in [MM19; LAL19; Bar+19b]. In this simpler case, the computational and information theoretical thresholds for full-recovery were also studied in [Bar+19b; Mai+20].

Theorem 4.2.2 formalises our intuition about the stability of the uninformed fixed point. It implies that for $\alpha<\alpha_{c}$, not only does AMP fail to find any pertinent directions, but it also fails to improve on the small side-information. For $\alpha>\alpha_{c}$, however, AMP will develop a
growing overlap $M_{t}$ along a non-empty subspace starting with arbitrarily small (but $\Theta_{d}(1)$ ) side information.

Heuristically, we would like to identify $\lambda=\Theta(1 / d)$. Of course, this is not justified, since in the state evolution equations we have already taken the high-dimensional limit, and would imply $\lambda=0$ in this limit. To make sense of this in the AMP framework requires a non-asymptotic control of the state evolution equations. This is mathematically challenging, and only available for a few simpler problems, see [RV18; LW22; LFW23]. Nevertheless, numerical evidence suggests a similar result holds here.

Conjecture 4.2.1 ([Tro+25]). AMP initialized randomly will find a finite overlap with the easy directions for $\alpha>\alpha_{c}$ in $\mathcal{O}(\log d)$ steps, without side information.

Example 4.2.2. Two examples of easy multi-index functions.
- The monomials $g(z)=\prod_{k=1}^{r} z_{k}$ with $r>1$ can always be learned with $\alpha>\alpha_{c}(r)$ [CM20]. For instance, we have $\alpha_{c}(2) \approx 0.5937, \alpha_{c}(3) \approx 3.725, \alpha_{c}(4) \approx 4.912$ and $\alpha_{c}(r) \sim r^{1.2}$ for large $r$.
- The 2 -sparse parity $g(z)=\operatorname{sign}\left(z_{1} z_{2}\right)$ is easy, and can be learned with $\alpha_{c}=\pi^{2} / 4$.

\subsection*{4.2.3 Hard subspace}

Finally, there are functions for which $M=0$ is a stable fixed point for all $\alpha=\Theta_{d}(1)$, meaning $\alpha_{c} \rightarrow \infty$, i.e. the supremum in the right-hand side of eq. (4.20) is zero. This is what we call a hard function. A canonical example of a hard function is the $r$-sparse parity for $r>2$ [BKW03]:
$$
\begin{equation*}
g(z)=\prod_{k=1}^{r} \operatorname{sign}\left(z_{k}\right) \tag{4.23}
\end{equation*}
$$

These are functions that are intrinsically hard for AMP, and for which a more refined analysis - beyond proportional asymptotics - is required. Two alternative notions of typical-case complexity, extensively studied in the theoretical computer science literature, are the statistical query (SQ) framework [Kea98], previously discussed in section 3.2.3, and the low-degree polynomial (LDP) framework [Bar+19a; HS17]. Gaussian single-index models have been analysed under both frameworks in [Dam+24], which established in each case a sample complexity lower bound of $n=\Omega\left(d^{k_{\star} / 2}\right)$, where $k_{\star}$ is the so-called generative exponent:
$$
\begin{equation*}
k_{\star}=\min \left\{m \in \mathbb{Z}_{+}: \mathbb{E}\left[\mathbb{E}\left[h_{m}(Z) \mid Y=y\right]\right] \neq 0\right\} . \tag{4.24}
\end{equation*}
$$

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-093.jpg?height=638&width=796&top_left_y=194&top_left_x=680}
\captionsetup{labelformat=empty}
\caption{Figure 4.1: Risk as a function of the sample complexity $\alpha=n / d$ for Bayes-optimal AMP on the 3 -index function $g\left(z_{1}, z_{2}, z_{3}\right)=z_{1}^{2}+\operatorname{sign}\left(z_{1} z_{2} z_{3}\right)$. The solid lines denote the theoretical prediction from state evolution lemma 4.1.1, while crosses denote finite size runs of the AMP algorithm in eq. (4.4) with $d=500$. The vertical lines denote the weak-recovery thresholds in which the different components are learned. Figure from [Tro+25].}
\end{figure}

For $k_{\star}=2$, the inner conditional expectation coincides with the definition of the function $\hat{G}(y)=\nabla_{\omega} g_{\text {out }}\left(y, 0, I_{r}\right)$ given in eq. (4.19) with $r=1$. In this case, the condition is equivalent to the existence of an easy subspace as discussed in section 4.2.2. In [DLB25], this notion was extended to multi-index models, where an analogous lower bound $n=\Omega\left(d^{k_{\star} / 2}\right)$ was proven in terms of a leap generative exponent $\ell_{\star}$, which again matches the condition for AMP easy subspaces when $\ell_{\star}=2$. Taken together, these results demonstrate that LDP, SQ, and AMP provide consistent notions of typical-case hardness in the proportional high-dimensional regime for multi-index models. An interesting open problem is to determine whether AMP-based analyses can be generalised to capture non-linear scaling regimes.

\subsection*{4.3 The grand staircase}

The discussion so far has focused on the the analysis of the initial condition $M_{0}=0$. The classification of trivial, hard and easy subspaces do not account for what happens after AMP escapes initialisation. Similarly to this case, this will be governed by the other fixed points of the state evolution equations. As in the analysis of multiple SGD steps discussed in section 3.2.2, the key idea here will be to hierarchically study what subspaces are accessible once the algorithm has learned a given space, emplying a similar idea of conditioning. This requires generalising the notion of trivial, easy and hard subspaces conditionally on a learned space.

Suppose that the estimator $\hat{W}_{t}$ has developed an overlap along a subspace contained in $\operatorname{span}\left(W_{\star}\right)$, yielding a non-zero overlap $M_{t} \succ 0$. From this point onwards, the main difference
relative to the previous discussion is that the variable $\omega$ in the linear operator $\mathcal{F}$ defined in eq. (4.18) is no longer zero, since it is distributed as $\omega=\sqrt{M} \xi$. This modification alters the span of $\mathcal{F}(M)$ and consequently the stability condition in theorem 4.2.2. In particular, as we show below, learning certain directions may in turn facilitate the learning of larger subspaces. We refer to this phenomenon as the grand staircase, in analogy with the staircase behaviour for SGD discussed in Section 3.2.2.

Definition 4.3.1 (Conditionally trivial and easy subspaces). Let $U \subset \mathbb{R}^{r}$. We define $H_{T}^{\star}(U)$ to be the subspace spanned by $v \in U^{\perp}$ such that
$$
\begin{equation*}
\left\langle v, g_{\text {out }}\left(Y, \sqrt{M}_{U} \xi, I_{r}-\sqrt{M}_{U}\right)\right\rangle=0 \tag{4.25}
\end{equation*}
$$
almost surely over $\xi \sim \mathcal{N}\left(0, I_{r}\right)$ and $Y$ for any $M_{U} \in \mathcal{S}_{r}^{+}$such that $\operatorname{span}\left(M_{U}\right)=U$. We define the trivially-coupled subspace $T_{U}^{\star}$ for $U$ as the orthogonal complement of $H_{T}^{\star}(U)$.

Analogously, let $H_{E}^{\star}(U)$ be the subspace spanned by directions $v \in U^{\perp}$ such that
$$
\begin{equation*}
\left\langle v, \partial_{\omega} g_{\mathrm{out}}\left(Y, \sqrt{M_{U}} \xi, I_{r}-\sqrt{M}_{U}\right) v\right\rangle=0 \tag{4.26}
\end{equation*}
$$
almost surely over $\xi$ and $Y$ for any $M_{U} \in \mathcal{S}_{r}^{+}$such that $\operatorname{span}\left(M_{U}\right)=U$.
When $M_{U}$ is additionally a fixed point of $\mathcal{F}_{M}$, one can linearise $\mathcal{F}_{M}$ along the orthogonal complement of $U$. We define the easy-coupled subspace $E_{U}^{\star}$ for $U$ as the orthogonal complement of $H_{E}^{\star}(U)$. Next, suppose that $M_{U} \in \mathcal{S}_{r}^{+}$with $\operatorname{span}\left(M_{U}\right)=U$ is a fixed-point of $\mathcal{F}_{M}$. Let $\mathcal{F}_{M_{U}}$ denote the linearization of $F(M)$ along the orthogonal complement $U^{\perp}$ at $M=M_{U}$.

We define the grand staircase threshold $\alpha_{\mathrm{gst}}\left(M_{U}\right)$ at $M=M_{U}$ as the conditional weak recovery threshold.
$$
\begin{equation*}
\frac{1}{\alpha_{\mathrm{gst}}\left(M_{U}\right)}=\sup _{M^{\perp} \in U^{\perp}}\left\|\mathcal{F}_{M_{U}}\left(M^{\perp}\right)\right\|_{\mathrm{F}} \tag{4.27}
\end{equation*}
$$

The above definitions extend the notions of trivial and easy subspaces in definitions 4.2.1 and 4.2.2 to the setting where recovery is conditioned on a previously learned subspace $U$. They identify the directions whose recovery becomes possible once overlap along $U$ has been established. Concretely, after developing an initial overlap on $U$, the directions in $T_{U}^{\star}$ and $E_{U}^{\star}$ can be recovered in direct analogy with the recovery of $T^{\star}$ and $E^{\star}$ in theorems 4.2.1 and 4.2.2.

Proposition 4.3.1 ([Tro+25], informal). Let $U \subseteq \mathbb{R}^{r}$ be a subspace such that $E_{U}^{\star}$ is nonempty. Consider AMP iterates with the Bayes-optimal choice of denoisers $f_{\text {in }}, g_{\text {out }}$ (c.f. eq. (4.6)) for sufficiently small $\lambda>0$. Suppose that $M_{d, t}=1 / d \hat{W}_{t} W_{\star}^{\top}$ is an approximate fixed point of $F(M)$ in eq. (4.10) such that $M_{d, t} \approx M_{U}$ where $M_{U}$ spans $U$. Then:
- For $\alpha>\alpha_{\mathrm{gst}}\left(M_{U}\right)$, AMP recovers $M_{M_{U}}^{*}$ in additional $\Theta(\log 1 / \lambda)$ steps for arbitrarily
small $\lambda$, where $M_{M_{U}}^{*}$ denotes any matrix in $\mathcal{S}_{r}^{+}$achieving the supremum in eq. (4.27).
- For $\alpha<\alpha_{\mathrm{gst}}\left(M_{U}\right)$ and sufficiently small $\lambda$, AMP remains at the approximate fixed point $M_{U}$ and fails to gain weak-recovery along $U^{\perp}$.

A concrete example of a function displaying this phenomenon is a linear combination between hard parity function and an easy polynomial:
$$
\begin{equation*}
g\left(z_{1}, z_{2}, z_{3}\right)=z_{1}^{2}+\operatorname{sign}\left(z_{1} z_{2} z_{3}\right) \tag{4.28}
\end{equation*}
$$

The sign component corresponds to a sparse parity with $r=3$, which cannot be learned with $n=\Theta(d)$ samples. However, the quadratic term $z_{1}^{2}$ in the function enables weak recovery of the first component, i.e. $U=(1,0,0)$, provided that $\alpha>1 / 2$. Conditioned on $U$, the effective multi-index model reduces to $\operatorname{sign}\left(z_{2} z_{3}\right)$, which - as discussed in example 4.2.2 - is an easy function. This behaviour is illustrated in Figure 4.1: the component $z_{1}$ is first recovered at $\alpha_{1} \approx 0.575$, and for larger values $\alpha>\alpha_{2}$, all directions are learned. In other words, knowing $z_{1}$ transforms the hard three-parity problem into an easy two-parity one.

\subsection*{4.4 Spectral methods}

An unsatisfactory aspect of the AMP-based results discussed above is the assumption of a warm start in establishing the weak learnability of easy subspaces in theorem 4.2.2. Although such assumptions are standard in the study of phase transitions in mathematical physics, they stand in fundamental contradiction with the notion of weak learnability in computer science: assuming a $\Theta(1)$ correlation with $W_{\star}$ at initialisation already entails weak recovery of a subspace. Overcoming this assumptions in the context of AMP is a technically challenging problem.

To certify that the weak-recovery threshold in theorem 4.2.2 can be attained without a warm start, we seek an alternative algorithm that both achieves the same threshold from random initialisation and is simpler to analyse. A natural candidate is a spectral method whose success or failure follows a BBP-type transition [BAP05].

This perspective - rooted in the Bethe Hessian and non-backtracking operators for sparse graphs $[\mathrm{Krz}+13 ;$ SKZ14 $]$ and pioneered in the context of AMP for single-index models in [MM19; LAL19; Mai+22] - relies on a simple construction: weak recovery corresponds to a linear instability of the uninformed fixed point. At the threshold, the spectral radius of the Jacobian crosses 1; beyond it, an expanding mode emerges. Consequently, locating the transition reduces to analysing the first-order linearisation of the dynamics, which is equivalent to power iteration of a data-dependent operator. The spectral properties of this operator can then be characterised via random matrix theory, thereby providing a proof of achievability of the computational thresholds without the need for a warm start.

Linearising the AMP iterations around eq. (4.4) $(\Omega, W)=(0,0)$ and keeping only the first order terms yield the following linear system
$$
\begin{align*}
\delta \Omega_{t} & =X \delta \hat{W}_{t}-\operatorname{mat}\left(\hat{G} \operatorname{vec}\left(\delta \Omega_{t-1}\right)\right)  \tag{4.29}\\
\delta \hat{W}_{t+1} & =X^{\top} \operatorname{mat}\left(\hat{G} \operatorname{vec}\left(\delta \Omega_{t}\right)\right) \tag{4.30}
\end{align*}
$$
where vec : $\mathbb{R}^{n \times r} \rightarrow \mathbb{R}^{n r}$ is the vectorisation operation, mat : $\mathbb{R}^{n r} \rightarrow \mathbb{R}^{n \times r}$ its inverse and $\hat{G} \in \mathbb{R}^{(n r) \times(n r)}$ is a block-diagonal matrix with elements $\hat{G}_{i k, j l}=\delta_{i j} \hat{G}\left(y_{i}\right)_{k l}$, with $\hat{G}(y)$ the Jacobian of the $g_{\text {out }}$ denoiser, defined in eq. (4.19):
$$
\begin{equation*}
\hat{G}(y)=\nabla_{\omega} g_{\text {out }}\left(y, 0, I_{r}\right)=\mathbb{E}\left[Z Z^{\top}-I_{r} \mid y\right] \in \mathbb{R}^{r \times r} \tag{4.31}
\end{equation*}
$$

From eqs. (4.29) and (4.30), one can proceed in two ways: either solve for $\delta \Omega$ or for $\delta \hat{W}$. Each of these choices yield a different spectral method. For instance, solving for $\delta \Omega_{t}$ yields a power iteration on a data-dependent operator
$$
\begin{equation*}
\operatorname{vec}\left(\delta \Omega_{t+1}\right)=L \operatorname{vec}\left(\delta \Omega_{t}\right) \tag{4.32}
\end{equation*}
$$
where $L \in \mathbb{R}^{(n r) \times(n r)}$ is the linear operator with entries:
$$
\begin{equation*}
L_{(i k),(j l)}=\left(\left(X X^{\top}\right)_{i j}-\delta_{i j}\right) G\left(y_{j}\right)_{k l}, \quad i, j \in[n], \quad k, l \in[r] . \tag{4.33}
\end{equation*}
$$

Note that this operator is not symmetric, and therefore its eigenvalues are complex. For $r=1$, this is the LAMP method from [Mai+22]. On the other hand, solving for $\delta \hat{W}_{t}$ yield a second spectral method:
$$
\begin{equation*}
\operatorname{vec}\left(\delta \Omega_{t+1}\right)=T \operatorname{vec}\left(\delta \Omega_{t}\right) \tag{4.34}
\end{equation*}
$$
where $T \in \mathbb{R}^{(r d) \times(r d)}$ is the linear operator with entries
$$
\begin{equation*}
T_{(k \mu),(l \nu)}=\sum_{i=1}^{n} X_{i \mu} X_{i \nu}\left[G\left(y_{i}\right)\left(G\left(y_{i}\right)+I_{r}\right)\right]_{k l}^{-1}, \quad \mu, \nu \in[d], \quad k, l \in[r] \tag{4.35}
\end{equation*}
$$

This is a symmetric operator, with real eigenvalues. For $r=1$, this corresponds to the Bethe Hessian method from [Mai+22].

These two methods were analysed in detail in [Def+25]. A first set of result is obtained by translating the state evolution of AMP into an analogous state evolution for these methods, yielding a precise characterisation of the spectral edge and of the asymptotic correlation between the leading eigenvectors and the target indices. However, as with AMP, these state-evolution-based results rely on the same warm start assumption.

\begin{figure}
\includegraphics[alt={},max width=\textwidth]{https://cdn.mathpix.com/cropped/0d90a223-a005-4ef9-850b-a086453646d2-097.jpg?height=545&width=1571&top_left_y=189&top_left_x=296}
\captionsetup{labelformat=empty}
\caption{Figure 4.2: Distribution of the eigenvalues of $T, d=10^{4}$, for the link function $g(z)=r^{-1}\|z\|^{2}$, $p=4$. The critical threshold is $\alpha_{c}=2$. The distribution is truncated on the left. (Left) $\alpha=1<\alpha_{c}$. (Center) $\alpha=\alpha_{c}$. (Right) $\alpha=6>\alpha_{c}$. As predicted by the state evolution, we observe four eigenvalues (in green) separated from the main bulk, centred around $\lambda_{s}=1$ (green vertical line). The vertical purple line correspond to the value $\lambda_{b}$ provided in Theorem 4.4.1 as a bound for the bulk. Figure from [Def+25].}
\end{figure}

An alternative analysis which does not rely on side information is possible using tools from random matrix theory. In particular, under an additional technical assumption, one can establish the existence of a BBP transition for the top eigenvalue, occurring precisely at the weak-recovery threshold identified in theorem 4.2.2.

Theorem 4.4.1 ([Def+25]). Assume that the matrix $G\left(y_{i}\right) \in \mathbb{R}^{r \times r}$ admits a basis of orthonormal eigenvectors independent of $y$. Then, in the high-dimensional limit $n, d \rightarrow \infty$, $n / d \rightarrow \alpha$, above the AMP weak recovery threshold $\alpha>\alpha_{c}$ defined in theorem 4.2.2, the largest eigenvalue of $T \in \mathbb{R}^{r d \times r d}$ converges to $\lambda_{s}=1$. Moreover, the empirical spectral distribution of the $p d$ eigenvalues of $T$ converges weakly almost surely to a density upper bounded by $\lambda_{b}<1$.

Remark 4.4.1 (Relationship to the literature). A concurrent proof of theorem 4.4.1 appeared in [KZM25], under similar technical assumptions.

The joint diagonalisability assumption is satisfied by all the examples discussed in this chapter, including the monomials $g(z)=\prod_{k \in[r]} z_{k}$ and the 2 -sparse parity $g(z)=\operatorname{sign}\left(z_{1} z_{2}\right)$. However, it fails for certain natural functions, such as $g(z)=\frac{z_{1}}{z_{2}}$. Extending the proof to the general case presents a substantially more difficult problem in random matrix theory. We believe, nevertheless, that this is only a technical limitation: both state evolution and numerical evidence strongly support the validity of theorem 4.4.1 without this assumption. Figure 4.2 illustrates the BBP transition on the spectrum of the symmetric method $T$, as predicted from theorem 4.4.1.

\section*{5 Conclusion}

This manuscript summarises a major strand of my research activity over the past seven years, since the completion of my PhD in August 2018. The unifying theme of the results presented here is the question of adaptivity in two-layer neural networks, namely how feature learning - adjusting to structure in the data during training - enables efficient generalisation in regimes where data is scarce. The guiding perspective has been that of typical-case analysis, whereby the investigation of synthetic generative models for high-dimensional structured data allows for a precise description of the training procedure and the resulting risk. Our main thread has been the study of multi-index models, a class of functions capturing the inductive bias that many tasks depend on a small number of linear projections combined through a non-linear transformation. This class, which includes both simple functions such as linear models and notably hard ones such as sparse parities, offers a tractable yet flexible laboratory in which the role of adaptativity in two-layer neural networks can be made precise.

The starting point of our discussion was the theory of generalisation for non-adaptive networks, where the features are frozen and only the readout layer is trained. Also known as the random features model, this hypothesis implements a finite width approximation of a kernel method. Chapter 2 presented a detailed analysis of the excess risk for empirical risk minimisation in this problem. Despite its simplicity, this analysis yields important insights into the interplay (or lack thereof) between overparametrisation and generalisation, helping to demystify some of the non-intuitive statistical phenomena first observed in the learning curves of overparametrised neural networks (section 2.2). Building on these formulas, section 2.3 investigated the scaling laws of the risk, uncovering cross-overs between fast and slow scaling regimes, as well as width- and data-driven bottlenecks reminiscent of the neural scaling laws observed in large-scale models. This analysis also provided a sharp lower bound on the width required to achieve the optimal kernel rates in the random features model. We further discussed extensions to other losses and penalties (section 2.5), to deep random features (section 2.7), and explored the extent to which these asymptotic formulas describe real data (section 2.6). Nevertheless, as emphasised in section 2.4, the absence of adaptivity to the underlying data structure in fixed-feature models implies a fundamental limitation of their generalisation capacity under finite samples.

Overcoming this high-dimensional bottleneck requires adaptivity. In Chapter 3, we studied how the network features evolve during the first few steps of training the first-layer weights. Section 3.2 provided a sharp characterisation of the amount of data required for the weights to develop meaningful correlation with the target low-dimensional space, identifying precisely which subspaces are learned in the early stages of training. Section 3.3 analysed how weak-recovery of a subspace translates into generalisation when the second layer is trained in a step-wise procedure. A key outcome is that, in the proportional asymptotic regime, feature learning enables access to a one-dimensional subspace of the target, allowing the network to potentially learn any non-linear function in this direction. Finally, Section 3.4.3 provided an in-depth investigation of this regime, showing that feature learning after a single step can be understood as a BBP transition in the weights, and established via random matrix theory a sharp characterisation of the excess risk, together with upper and lower bounds that provide a precise summary-statistics picture of adaptivity in two-layer networks after one training step. These results show that even limited training suffices to unlock a qualitatively richer generalisation regime, unattainable at initialisation.

Finally, Chapter 4 discussed the fundamental computational limits of learning Gaussian multi-index functions in the proportional regime. Leveraging an optimal message passing scheme, we provided a classification of what what link functions are trivial, easy or hard to weakly learn from initialisation in the high-dimensional regime, and discuss its relationship to the SQ framework and low-degree polynomials methods. section 4.3 discussed how the way subspaces are coupled through the link function can lead to a grand staircase phenomenon, a hierarchical learning phenomena where hard directions become accessible once they are coupled to easy directions. To conclude, in section 4.4 we discussed how to remove a warm start assumptions by deriving optimal spectral methods that allow to study weak recovery using random matrix theory techniques. These results serve as a benchmark, allowing us to situate the performance of two-layer networks trained by empirical risk minimisation relative to the fundamental computational limits.

Taken together, the typical-case analysis of high-dimensional two-layer neural networks discussed in this manuscript provides a clear mathematical picture of the mechanisms underlying feature learning, and shows how adaptivity to structure in the data enables efficient generalisation. Yet this is just the tip of the iceberg. The fast-paced evolution of deep learning practice only widens the already considerable gap between our understanding of learning and generalisation in simple, shallow networks and the methods currently deployed in the field. Nevertheless, and despite the view that theory risks obsolescence in an increasingly practice-driven discipline, a solid mathematical foundation remains essential for the sustainable and reliable development of this area. I hope this manuscript makes a strong case that the continued cross-pollination between statistical physics and learning theory, which began in the 1980s, can play a central role in advancing that understanding.

\section*{Bibliography}
[AAM22] Emmanuel Abbe, Enric Boix Adsera, and Theodor Misiakiewicz. "The mergedstaircase property: a necessary and nearly sufficient condition for sgd learning of sparse functions on two-layer neural networks". In: Conference on Learning Theory. PMLR. 2022, pp. 4782-4887.
[AAM23] Emmanuel Abbe, Enric Boix Adsera, and Theodor Misiakiewicz. "Sgd learning on neural networks: leap complexity and saddle-to-saddle dynamics". In: The Thirty Sixth Annual Conference on Learning Theory. PMLR. 2023, pp. 2552-2623.
[Abb+21] Emmanuel Abbe, Enric Boix-Adsera, Matthew S Brennan, Guy Bresler, and Dheeraj Nagaraj. "The staircase property: How hierarchical structure can guide deep learning". In: Advances in Neural Information Processing Systems 34 (2021), pp. 26989-27002.
[Ado+24] Urte Adomaityte, Defilippis, Leonardo, Bruno Loureiro, and Gabriele Sicuro. "High-dimensional robust regression under heavy-tailed data: Asymptotics and universality". In: Journal of Statistical Mechanics: Theory and Experiment 2024.11 (2024), p. 114002.
[AFP25] Fabián Aguirre-López, Silvio Franz, and Mauro Pastore. "Random features and polynomial rules". In: SciPost Physics 18.1 (2025), p. 039.
[AGJ21] Gerard Ben Arous, Reza Gheissari, and Aukosh Jagannath. "Online stochastic gradient descent on non-convex losses from high-dimensional inference". In: Journal of Machine Learning Research 22.106 (2021), pp. 1-51.
[AGS85] Daniel J Amit, Hanoch Gutfreund, and Haim Sompolinsky. "Storing infinite numbers of patterns in a spin-glass model of neural networks". In: Physical Review Letters 55.14 (1985), p. 1530.
[And87] Dana Z Anderson. Neural Information Processing Systems: Proceedings of a conference held in Denver, Colorado, November 1987. American Institute of Physics, 1987.
[AP20] Ben Adlam and Jeffrey Pennington. "Understanding double descent requires a fine-grained bias-variance decomposition". In: Advances in neural information processing systems 33 (2020), pp. 11022-11032.
[Arn+23] Luca Arnaboldi, Ludovic Stephan, Florent Krzakala, and Bruno Loureiro. "From high-dimensional \& mean-field dynamics to dimensionless odes: A unifying approach to sgd in two-layers networks". In: The Thirty Sixth Annual Conference on Learning Theory. PMLR. 2023, pp. 1199-1227.
[Arn+24a] Luca Arnaboldi, Yatin Dandi, Florent Krzakala, Bruno Loureiro, Luca Pesce, and Ludovic Stephan. "Online Learning and Information Exponents: The Importance of Batch size \& Time/Complexity Tradeoffs". In: International Conference on Machine Learning. PMLR. 21-27 Jul 2024, pp. 1730-1762.
[Arn+24b] Luca Arnaboldi, Yatin Dandi, Florent Krzakala, Luca Pesce, and Ludovic Stephan. "Repetita iuvant: Data repetition allows sgd to learn high-dimensional multi-index functions". In: arXiv preprint arXiv:2405.15459 (2024).
[Arn+24c] Luca Arnaboldi, Florent Krzakala, Bruno Loureiro, and Ludovic Stephan. "Escaping mediocrity: how two-layer networks learn hard generalized linear models with SGD". In: arXiv preprint arXiv:2305.18502 (2024).
[Arn+25] Luca Arnaboldi, Bruno Loureiro, Ludovic Stephan, Florent Krzakala, and Lenka Zdeborova. "Asymptotics of SGD in Sequence-Single Index Models and Single-Layer Attention Networks". In: arXiv preprint arXiv:2506.02651 (2025).
[Aub+18] Benjamin Aubin, Antoine Maillard, Florent Krzakala, Nicolas Macris, Lenka Zdeborová, et al. "The committee machine: Computational to statistical gaps in learning a two-layers neural network". In: Advances in Neural Information Processing Systems 31 (2018).
[Aub+19] Benjamin Aubin, Bruno Loureiro, Antoine Maillard, Florent Krzakala, and Lenka Zdeborová. "The spiked matrix model with generative priors". In: Advances in Neural Information Processing Systems 32 (2019).
[Aub+20] Benjamin Aubin, Bruno Loureiro, Antoine Baker, Florent Krzakala, and Lenka Zdeborová. "Exact asymptotics for phase retrieval and compressed sensing with random generative priors". In: Mathematical and Scientific Machine Learning. PMLR. 2020, pp. 55-73.
[AZP24] Alexander Atanasov, Jacob A Zavatone-Veth, and Cengiz Pehlevan. "Scaling and renormalization in high-dimensional regression". In: arXiv preprint arXiv:2405.00592 (2024).
[Ba+22] Jimmy Ba, Murat A Erdogdu, Taiji Suzuki, Zhichao Wang, Denny Wu, and Greg Yang. "High-dimensional asymptotics of feature learning: How one gradient step improves the representation". In: Advances in Neural Information Processing Systems 35 (2022), pp. 37932-37946.
[Bac17a] Francis Bach. "Breaking the curse of dimensionality with convex neural networks". In: Journal of Machine Learning Research 18.19 (2017), pp. 1-53.
[Bac17b] Francis Bach. "On the equivalence between kernel quadrature rules and random feature expansions". In: Journal of machine learning research 18.21 (2017), pp. 138.
[Bac24] Francis Bach. "High-dimensional analysis of double descent for linear regression with random projections". In: SIAM Journal on Mathematics of Data Science 6.1 (2024), pp. 26-50.
[Bah+24] Yasaman Bahri, Ethan Dyer, Jared Kaplan, Jaehoon Lee, and Utkarsh Sharma. "Explaining neural scaling laws". In: Proceedings of the National Academy of Sciences 121.27 (2024), e2311878121.
[BAP05] Jinho Baik, Gérard Ben Arous, and Sandrine Péché. "Phase transition of the largest eigenvalue for nonnull complex sample covariance matrices". In: The Annals of Probability 33.5 (2005), pp. 1643-1697. dor: 10. 1214/009117905000000233. URL: https://doi.org/10.1214/009117905000000233.
[BAP24] Blake Bordelon, Alexander Atanasov, and Cengiz Pehlevan. "A dynamical model of neural scaling laws". In: arXiv preprint arXiv:2402.01092 (2024).
[Bar+19a] Boaz Barak, Samuel Hopkins, Jonathan Kelner, Pravesh K Kothari, Ankur Moitra, and Aaron Potechin. "A nearly tight sum-of-squares lower bound for the planted clique problem". In: SIAM Journal on Computing 48.2 (2019), pp. 687-735.
[Bar+19b] Jean Barbier, Florent Krzakala, Nicolas Macris, Léo Miolane, and Lenka Zdeborová. "Optimal errors and phase transitions in high-dimensional generalized linear models". In: Proceedings of the National Academy of Sciences 116.12 (2019), pp. 5451-5460.
[Bar+20] Peter L Bartlett, Philip M Long, Gábor Lugosi, and Alexander Tsigler. "Benign overfitting in linear regression". In: Proceedings of the National Academy of Sciences 117.48 (2020), pp. 30063-30070.
[Bar19] David Aaron Barmherzig. The Phase Retrieval Problem: Theory, Algorithms, and Applications. Stanford University, 2019.
[Bar93] Andrew R Barron. "Universal approximation bounds for superpositions of a sigmoidal function". In: IEEE Transactions on Information theory 39.3 (1993), pp. 930-945.
[BB08] Petros T Boufounos and Richard G Baraniuk. "1-bit compressive sensing". In: 2008 42nd Annual Conference on Information Sciences and Systems. IEEE. 2008, pp. 16-21.
[BBV06] Maria-Florina Balcan, Avrim Blum, and Santosh Vempala. "Kernels as features: On kernels, margins, and low-dimensional mappings". In: Machine Learning 65.1 (2006), pp. 79-94.
[BC64] George EP Box and David R Cox. "An analysis of transformations". In: Journal of the Royal Statistical Society Series B: Statistical Methodology 26.2 (1964), pp. 211243.
[BCC57] R. Bellman, Rand Corporation, and Karreman Mathematics Research Collection. Dynamic Programming. Rand Corporation research study. Princeton University Press, 1957. isbn: 9780691079516. url: https://books. google. fr/books?id=wdtoPwAACAAJ.
[BCP20a] Blake Bordelon, Abdulkadir Canatar, and Cengiz Pehlevan. "Spectrum dependent learning curves in kernel regression and wide neural networks". In: International Conference on Machine Learning. PMLR. 2020, pp. 1024-1034.
[BCP20b] Blake Bordelon, Abdulkadir Canatar, and Cengiz Pehlevan. "Spectrum dependent learning curves in kernel regression and wide neural networks". In: International Conference on Machine Learning. PMLR. 2020, pp. 1024-1034.
[BCR20] Giulio Biroli, Chiara Cammarota, and Federico Ricci-Tersenghi. "How to iron out rough landscapes and get optimal performances: averaged gradient descent and its application to tensor PCA". In: Journal of Physics A: Mathematical and Theoretical 53.17 (2020), p. 174003.
[BD81] Peter J Bickel and Kjell A Doksum. "An analysis of transformations revisited". In: Journal of the american statistical association 76.374 (1981), pp. 296-311.
[Bel+19] Mikhail Belkin, Daniel Hsu, Siyuan Ma, and Soumik Mandal. "Reconciling modern machine-learning practice and the classical bias-variance trade-off". In: Proceedings of the National Academy of Sciences 116.32 (2019), pp. 15849-15854.
[Ben22] Yoshua Bengio. A Deep Learning Journey. New in ML NeurIPS workshop. 2022. URL: https: / / nehzux. github.io / NewInML2022NeurIPS / assets / YoshuaBengio-NewInML-NeurIPS-28nov2022.pdf.
[Bie+22] Alberto Bietti, Joan Bruna, Clayton Sanford, and Min Jae Song. "Learning single-index models with shallow neural networks". In: Advances in neural information processing systems 35 (2022), pp. 9768-9783.
[BKW03] Avrim Blum, Adam Kalai, and Hal Wasserman. "Noise-tolerant learning, the parity problem, and the statistical query model". In: J. ACM 50.4 (July 2003), pp. 506-519. issn: 0004-5411. dor: 10.1145/792538.792543. url: https: //doi.org/10.1145/792538.792543.
[BM02] Peter L Bartlett and Shahar Mendelson. "Rademacher and gaussian complexities: Risk bounds and structural results". In: Journal of machine learning research 3.Nov (2002), pp. 463-482.
[BMZ24] Raphaël Berthier, Andrea Montanari, and Kangjie Zhou. "Learning time-scales in two-layers neural networks". In: Foundations of Computational Mathematics (2024), pp. 1-84.
[Bol77] L. Boltzmann. Über die Beziehung zwischen dem zweiten Hauptsatze des mechanischen Wärmetheorie und der Wahrscheinlichkeitsrechnung, respective den Sätzen über das Wärmegleichgewicht. K.k. Hof- und Staatsdruckerei, 1877.
[BR88] Avrim Blum and Ronald Rivest. "Training a 3-node neural network is NPcomplete". In: Advances in neural information processing systems 1 (1988).
[CB18] Lenaic Chizat and Francis Bach. "On the global convergence of gradient descent for over-parameterized models using optimal transport". In: Advances in neural information processing systems 31 (2018).
[CD07] Andrea Caponnetto and Ernesto De Vito. "Optimal rates for the regularized least-squares algorithm". In: Foundations of Computational Mathematics 7.3 (2007), pp. 331-368.
[Cla+23a] Lucas Clarté, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Expectation consistency for calibration of neural networks". In: Uncertainty in Artificial Intelligence. PMLR. 2023, pp. 443-453.
[Cla+23b] Lucas Clarté, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "On double-descent in uncertainty quantification in overparametrized models". In: International Conference on Artificial Intelligence and Statistics. PMLR. 2023, pp. 7089-7125.
[Cla+23c] Lucas Clarté, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Theoretical characterization of uncertainty in high-dimensional linear classification". In: Machine Learning: Science and Technology 4.2 (2023), p. 025029.
[Cla+24] Lucas Clarté, Adrien Vandenbroucque, Guillaume Dalle, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Analysis of Bootstrap and Subsampling in High-dimensional Regularized Regression". In: Uncertainty in Artificial Intelligence. PMLR. 2024, pp. 787-819.
[CM20] Sitan Chen and Raghu Meka. "Learning Polynomials in Few Relevant Dimensions". In: Proceedings of Thirty Third Conference on Learning Theory. Ed. by Jacob Abernethy and Shivani Agarwal. Vol. 125. Proceedings of Machine Learning Research. PMLR, Sept. 2020, pp. 1161-1227. url: https: / / proceedings. mlr.press/v125/chen20a.html.
[CM24] Chen Cheng and Andrea Montanari. "Dimension free ridge regression". In: The Annals of Statistics 52.6 (2024), pp. 2879-2912.
[CMT10] Corinna Cortes, Mehryar Mohri, and Ameet Talwalkar. "On the impact of kernel approximation on learning accuracy". In: Proceedings of the thirteenth international conference on artificial intelligence and statistics. JMLR Workshop and Conference Proceedings. 2010, pp. 113-120.
[CMW20] Michael Celentano, Andrea Montanari, and Yuchen Wu. "The estimation error of general first order methods". In: Conference on Learning Theory. PMLR. 2020, pp. 1078-1141.
[COB19] Lenaic Chizat, Edouard Oyallon, and Francis Bach. "On lazy training in differentiable programming". In: Advances in neural information processing systems 32 (2019).
[Cov65] Thomas M Cover. "Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition". In: IEEE transactions on electronic computers 3 (1965), pp. 326-334.
[CRT06] Emmanuel J Candes, Justin K Romberg, and Terence Tao. "Stable signal recovery from incomplete and inaccurate measurements". In: Communications on Pure and Applied Mathematics: A Journal Issued by the Courant Institute of Mathematical Sciences 59.8 (2006), pp. 1207-1223.
[CRW17] Krzysztof M Choromanski, Mark Rowland, and Adrian Weller. "The unreasonable effectiveness of structured random orthogonal embeddings". In: Advances in neural information processing systems 30 (2017).
[CSV13] Emmanuel J Candes, Thomas Strohmer, and Vladislav Voroninski. "Phaselift: Exact and stable signal recovery from magnitude measurements via convex programming". In: Communications on Pure and Applied Mathematics 66.8 (2013), pp. 1241-1274.
[Cui+21] Hugo Cui, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Generalization error rates in kernel regression: The crossover from the noiseless to noisy regime". In: Advances in Neural Information Processing Systems 34 (2021), pp. 10131-10143.
[Cui+24] Hugo Cui, Luca Pesce, Yatin Dandi, Florent Krzakala, Yue Lu, Lenka Zdeborova, and Bruno Loureiro. "Asymptotics of feature learning in two-layer networks after one gradient-step". In: International Conference on Machine Learning. PMLR. 21-27 Jul 2024, pp. 9662-9695.
[Cyb89] George Cybenko. "Approximation by superpositions of a sigmoidal function". In: Mathematics of control, signals and systems 2.4 (1989), pp. 303-314.
[Dam+23] Alex Damian, Eshaan Nichani, Rong Ge, and Jason D Lee. "Smoothing the landscape boosts the signal for sgd: Optimal sample complexity for learning single index models". In: Advances in Neural Information Processing Systems 36 (2023), pp. 752-784.
[Dam+24] Alex Damian, Loucas Pillaud-Vivien, Jason Lee, and Joan Bruna. "ComputationalStatistical Gaps in Gaussian Single-Index Models". In: Conference on Learning Theory. PMLR. 2024, pp. 1262-1262.
[Dan+23] Yatin Dandi, Ludovic Stephan, Florent Krzakala, Bruno Loureiro, and Lenka Zdeborová. "Universality laws for gaussian mixtures in generalized linear models". In: Advances in Neural Information Processing Systems 36 (2023), pp. 5475454768.
[Dan+24a] Yatin Dandi, Florent Krzakala, Bruno Loureiro, Luca Pesce, and Ludovic Stephan. "How two-layer neural networks learn, one (giant) step at a time". In: Journal of Machine Learning Research 25.349 (2024), pp. 1-65.
[Dan+24b] Yatin Dandi, Ludovic Stephan, Florent Krzakala, Bruno Loureiro, and Lenka Zdeborová. "Universality laws for Gaussian mixtures in generalized linear models*". In: Journal of Statistical Mechanics: Theory and Experiment 2024.10 (Oct. 2024), p. 104015. doi: 10. 1088/1742-5468/ad65e7.
[Dan+24c] Yatin Dandi, Emanuele Troiani, Luca Arnaboldi, Luca Pesce, Lenka Zdeborova, and Florent Krzakala. "The Benefits of Reusing Batches for Gradient Descent in Two-Layer Networks: Breaking the Curse of Information and Leap Exponents". In: International Conference on Machine Learning. PMLR. 2024, pp. 9991-10016.
[Dan+25] Yatin Dandi, Luca Pesce, Hugo Cui, Florent Krzakala, Yue Lu, and Bruno Loureiro. "A Random Matrix Theory Perspective on the Spectrum of Learned Features and Asymptotic Generalization Capabilities". In: International Conference on Artificial Intelligence and Statistics. PMLR. 2025, pp. 2224-2232.
[dAs+20] Stéphane d'Ascoli, Maria Refinetti, Giulio Biroli, and Florent Krzakala. "Double trouble in double descent: Bias and variance (s) in the lazy regime". In: International Conference on Machine Learning. PMLR. 2020, pp. 2280-2290.
[DB16] Aymeric Dieuleveut and Francis Bach. "Nonparametric stochastic approximation with large step-sizes". In: The Annals of Statistics 44.4 (2016), pp. 1363-1399. doI: 10.1214/15-AOS1391. URL: https://doi.org/10.1214/15-AOS1391.
[DDV00] Lieven De Lathauwer, Bart De Moor, and Joos Vandewalle. "A multilinear singular value decomposition". In: SIAM journal on Matrix Analysis and Applications 21.4 (2000), pp. 1253-1278.
[Def+25] Defilippis, Leonardo, Yatin Dandi, Pierre Mergny, Florent Krzakala, and Bruno Loureiro. "Optimal Spectral Transitions in High-Dimensional MultiIndex Models". In: arXiv preprint arXiv:2502.02545 (2025).
[DLB25] Alex Damian, Jason D Lee, and Joan Bruna. "The Generative Leap: Sharp Sample Complexity for Efficiently Learning Gaussian Multi-Index Models". In: arXiv preprint arXiv:2506.05500 (2025).
[DLM24] Defilippis, Leonardo, Bruno Loureiro, and Theodor Misiakiewicz. "Dimensionfree deterministic equivalents and scaling laws for random feature regression". In: Advances in Neural Information Processing Systems. Ed. by A. Globerson, L. Mackey, D. Belgrave, A. Fan, U. Paquet, J. Tomczak, and C. Zhang. Vol. 37. Curran Associates, Inc., 2024, pp. 104630-104693.
[DLS22] Alexandru Damian, Jason Lee, and Mahdi Soltanolkotabi. "Neural networks can learn representations with gradient descent". In: Conference on Learning Theory. PMLR. 2022, pp. 5413-5452.
[DW18] Edgar Dobriban and Stefan Wager. "High-dimensional asymptotics of prediction: Ridge regression and classification". In: The Annals of Statistics 46.1 (2018), pp. 247-279.
[ES16] Ronen Eldan and Ohad Shamir. "The power of depth for feedforward neural networks". In: Conference on learning theory. PMLR. 2016, pp. 907-940.
[Fan+25a] Zhou Fan, Justin Ko, Bruno Loureiro, Yue M Lu, and Yandi Shen. "Dynamical mean-field analysis of adaptive Langevin diffusions: Propagation-of-chaos and convergence of the linear response". In: arXiv preprint arXiv:2504.15556 (2025).
[Fan+25b] Zhou Fan, Justin Ko, Bruno Loureiro, Yue M Lu, and Yandi Shen. "Dynamical mean-field analysis of adaptive Langevin diffusions: Replica-symmetric fixed point and empirical Bayes". In: arXiv preprint arXiv:2504.15558 (2025).
[FRS18] Alyson K Fletcher, Sundeep Rangan, and Philip Schniter. "Inference in deep networks in high dimensions". In: 2018 IEEE International Symposium on Information Theory (ISIT). IEEE. 2018, pp. 1884-1888.
[FS81] Jerome H Friedman and Werner Stuetzle. "Projection pursuit regression". In: Journal of the American statistical Association 76.376 (1981), pp. 817-823.
[Gab+18] Marylou Gabrié, Andre Manoel, Clément Luneau, Nicolas Macris, Florent Krzakala, Lenka Zdeborová, et al. "Entropy and mutual information in models of deep neural networks". In: Advances in neural information processing systems 31 (2018).
[GB23] Cédric Gerbelot and Raphaël Berthier. "Graph-based approximate message passing iterations". In: Information and Inference: A Journal of the IMA 12.4 (2023), pp. 2562-2628.
[GBD92] Stuart Geman, Elie Bienenstock, and René Doursat. "Neural networks and the bias/variance dilemma". In: Neural computation 4.1 (1992), pp. 1-58.
[GD88] Elizabeth Gardner and Bernard Derrida. "Optimal storage properties of neural network models". In: Journal of Physics A: Mathematical and general 21.1 (1988), p. 271.
[GD89] Elizabeth Gardner and Bernard Derrida. "Three unfinished works on the optimal storage capacity of networks". In: Journal of Physics A: Mathematical and General 22.12 (1989), p. 1983.
[Ger+20] Federica Gerace, Bruno Loureiro, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. "Generalisation error in learning with random features and the hidden manifold model". In: International Conference on Machine Learning. PMLR. 2020, pp. 3452-3462.
[Ger+24] Federica Gerace, Florent Krzakala, Bruno Loureiro, Ludovic Stephan, and Lenka Zdeborová. "Gaussian universality of perceptrons with random labels". In: Physical Review E 109.3 (2024), p. 034305.
[Gib02] Josiah Willard Gibbs. Elementary principles in statistical mechanics: developed with especial reference to the rational foundations of thermodynamics. C. Scribner's sons, 1902.
[Gol+20] Sebastian Goldt, Marc Mézard, Florent Krzakala, and Lenka Zdeborová. "Modeling the influence of data structure on learning in neural networks: The hidden manifold model". In: Physical Review X 10.4 (2020), p. 041044.
[Gol+22] Sebastian Goldt, Bruno Loureiro, Galen Reeves, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. "The gaussian equivalence of generative models for learning with shallow neural networks". In: Mathematical and Scientific Machine Learning. PMLR. 2022, pp. 426-471.
[Goo+14] Ian J Goodfellow, Jean Pouget-Abadie, Mehdi Mirza, Bing Xu, David WardeFarley, Sherjil Ozair, Aaron Courville, and Yoshua Bengio. "Generative adversarial nets". In: Advances in neural information processing systems 27 (2014).
[Gor85] Yehoram Gordon. "Some inequalities for Gaussian processes and applications". In: Israel Journal of Mathematics 50.4 (1985), pp. 265-289.
[Gre12] W.H. Greub. Multilinear Algebra. Grundlehren der mathematischen Wissenschaften. Springer Berlin Heidelberg, 2012. ISBN: 9783662007952.
[Gut+24] Florentin Guth, Brice Ménard, Gaspar Rochette, and Stéphane Mallat. "A rainbow in deep network black boxes". In: Journal of Machine Learning Research 25.350 (2024), pp. 1-59.
[Guy16] Isabelle Guyon. Data Mining History: The Invention of Support Vector Machines. 2016. url: https://www.kdnuggets.com/2016/07/guyon-data-mining-history-svm-support-vector-machines.html.
[Has+22] Trevor Hastie, Andrea Montanari, Saharon Rosset, and Ryan J Tibshirani. "Surprises in high-dimensional ridgeless least squares interpolation". In: Annals of statistics 50.2 (2022), p. 949.
[Heb49] D.O. Hebb. The Organization of Behavior: A Neuropsychological Theory. Wiley and Sons, 1949. Isbn: 978-0-471-36727-7.
[Hes+17] Joel Hestness, Sharan Narang, Newsha Ardalani, Gregory Diamos, Heewoo Jun, Hassan Kianinejad, Md Mostofa Ali Patwary, Yang Yang, and Yanqi Zhou. "Deep learning scaling is predictable, empirically". In: arXiv preprint arXiv:1712.00409 (2017).
[Hin19] Geoffrey Hinton. The Deep Learning Revolution. Royal Society of Edinburgh. 2019. URL: https://rse.org.uk/wp-content/uploads/2021/08/HintonsPresentation_20190718.pdf.
[HL22] Hong Hu and Yue M Lu. "Universality laws for high-dimensional learning with random features". In: IEEE Transactions on Information Theory 69.3 (2022), pp. 1932-1964.
[HLM24] Hong Hu, Yue M. Lu, and Theodor Misiakiewicz. "Asymptotics of Random Feature Regression Beyond the Linear Scaling Regime". In: arXiv preprint arXiv:2403.08160 (2024).
[Hoe59] Arthur E Hoerl. "Optimum solution of many variables equations". In: Chemical Engineering Progress 55.11 (1959), pp. 69-78.
[Hop82] John J Hopfield. "Neural networks and physical systems with emergent collective computational abilities." In: Proceedings of the national academy of sciences 79.8 (1982), pp. 2554-2558.
[HS17] Samuel B Hopkins and David Steurer. "Efficient bayesian estimation from few samples: community detection and related problems". In: 2017 IEEE 58th Annual Symposium on Foundations of Computer Science (FOCS). IEEE. 2017, pp. 379-390.
[HSW89] Kurt Hornik, Maxwell Stinchcombe, and Halbert White. "Multilayer feedforward networks are universal approximators". In: Neural networks 2.5 (1989), pp. 359-366.
[Jam+13] G. James, D. Witten, T. Hastie, and R. Tibshirani. An Introduction to Statistical Learning: with Applications in R. Springer Texts in Statistics. Springer New York, 2013. isbn: 9781461471387.
[JGH18] Arthur Jacot, Franck Gabriel, and Clément Hongler. "Neural tangent kernel: Convergence and generalization in neural networks". In: Advances in neural information processing systems 31 (2018).
[Kap+20] Jared Kaplan, Sam McCandlish, Tom Henighan, Tom B Brown, Benjamin Chess, Rewon Child, Scott Gray, Alec Radford, Jeffrey Wu, and Dario Amodei. "Scaling laws for neural language models". In: arXiv preprint arXiv:2001.08361 (2020).
[Kea98] Michael Kearns. "Efficient noise-tolerant learning from statistical queries". In: Journal of the ACM (JACM) 45.6 (1998), pp. 983-1006.
[KG00] Vladimir Koltchinskii and Evarist Giné. "Random Matrix Approximation of Spectra of Integral Operators". In: Bernoulli 6.1 (2000), pp. 113-167. issn: 13507265. (Visited on 09/03/2025).
[KGV83] Scott Kirkpatrick, C Daniel Gelatt Jr, and Mario P Vecchi. "Optimization by simulated annealing". In: science 220.4598 (1983), pp. 671-680.
[KH91] Anders Krogh and John Hertz. "A simple weight decay can improve generalization". In: Advances in neural information processing systems 4 (1991).
[Kin14] Diederik P Kingma. "Adam: A method for stochastic optimization". In: arXiv preprint arXiv:1412.6980 (2014).
[KOS04] Adam R Klivans, Ryan O'Donnell, and Rocco A Servedio. "Learning intersections and thresholds of halfspaces". In: Journal of Computer and System Sciences 68.4 (2004), pp. 808-840.
[KRT17] Gillat Kol, Ran Raz, and Avishay Tal. "Time-space hardness of learning sparse parities". In: Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing. 2017, pp. 1067-1080.
[Krz+13] Florent Krzakala, Cristopher Moore, Elchanan Mossel, Joe Neeman, Allan Sly, Lenka Zdeborová, and Pan Zhang. "Spectral redemption in clustering sparse networks". In: Proceedings of the National Academy of Sciences 110.52 (2013), pp. 20935-20940.
[KT85] Scott Kirkpatrick and Gérard Toulouse. "Configuration space analysis of travelling salesman problems". In: Journal de physique 46.8 (1985), pp. 1277-1292.
[KZM25] Filip Kovačević, Yihan Zhang, and Marco Mondelli. "Spectral estimators for multi-index models: Precise asymptotics and optimal weak recovery". In: arXiv preprint arXiv:2502.01583 (2025).
[LAL19] Wangyu Luo, Wael Alghamdi, and Yue M Lu. "Optimal spectral initialization for signal recovery with applications to phase retrieval". In: IEEE Transactions on Signal Processing 67.9 (2019), pp. 2347-2356.
[LD21] Licong Lin and Edgar Dobriban. "What causes the test error? going beyond bias-variance via anova". In: Journal of Machine Learning Research 22.155 (2021), pp. 1-82.
[LeC19a] Yann LeCun. "Deep learning hardware: Past, present, and future". In: 2019 IEEE International Solid-State Circuits Conference-(ISSCC). IEEE. 2019, pp. 1219.
[LeC19b] Yann LeCun. Quand la machine apprend: la révolution des neurones artificiels et de l'apprentissage profond. Odile Jacob, 2019.
[Led01] M. Ledoux. The Concentration of Measure Phenomenon. Mathematical surveys and monographs. American Mathematical Society, 2001. IsBN: 9780821837924. URL: https://books.google.fr/books?id=mCX_cWL6rqwC.
[Lee+19] Jaehoon Lee, Lechao Xiao, Samuel Schoenholz, Yasaman Bahri, Roman Novak, Jascha Sohl-Dickstein, and Jeffrey Pennington. "Wide neural networks of any depth evolve as linear models under gradient descent". In: Advances in neural information processing systems 32 (2019).
[Lee+24] Jason D Lee, Kazusato Oko, Taiji Suzuki, and Denny Wu. "Neural network learns low-dimensional polynomials with sgd near the information-theoretic limit". In: Advances in Neural Information Processing Systems 37 (2024), pp. 5871658756.
[Les+93] Moshe Leshno, Vladimir Ya Lin, Allan Pinkus, and Shimon Schocken. "Multilayer feedforward networks with a nonpolynomial activation function can approximate any function". In: Neural networks 6.6 (1993), pp. 861-867.
[Lév40] M Paul Lévy. "Le mouvement brownien plan". In: American Journal of Mathematics 62.1 (1940), pp. 487-550.
[LFW23] Gen Li, Wei Fan, and Yuting Wei. "Approximate message passing from random initialization with applications to Z 2 synchronization". In: Proceedings of the National Academy of Sciences 120.31 (2023), e2302930120.
[Lin+24] Licong Lin, Jingfeng Wu, Sham M Kakade, Peter L Bartlett, and Jason D Lee. "Scaling laws in linear regression: Compute, parameters, and data". In: Advances in Neural Information Processing Systems 37 (2024), pp. 60556-60606.
[Lou+21a] Bruno Loureiro, Cedric Gerbelot, Hugo Cui, Sebastian Goldt, Florent Krzakala, Marc Mezard, and Lenka Zdeborová. "Learning curves of generic features maps for realistic datasets with a teacher-student model". In: Advances in Neural Information Processing Systems 34 (2021), pp. 18137-18151.
[Lou+21b] Bruno Loureiro, Gabriele Sicuro, Cédric Gerbelot, Alessandro Pacco, Florent Krzakala, and Lenka Zdeborová. "Learning gaussian mixtures with generalized linear models: Precise asymptotics in high-dimensions". In: Advances in Neural Information Processing Systems 34 (2021), pp. 10144-10157.
[Lou+22] Bruno Loureiro, Cedric Gerbelot, Maria Refinetti, Gabriele Sicuro, and Florent Krzakala. "Fluctuations, bias, variance \& ensemble oflearners: Exact asymptotics for convex losses in high-dimension". In: International conference on machine learning. PMLR. 2022, pp. 14283-14314.
[Lou25] Bruno Loureiro. "A (very) biased overview of Gaussian multi-index models". In: (2025). URL: https://brloureiro.github.io/assets/pdf/cargese2025. pdf.
[LW22] Gen Li and Yuting Wei. "A non-asymptotic framework for approximate message passing in spiked models". In: arXiv preprint arXiv:2208.03313 (2022).
[Mai+20] Antoine Maillard, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Phase retrieval in high dimensions: Statistical and computational phase transitions". In: Advances in Neural Information Processing Systems 33 (2020), pp. 1107111082.
[Mai+22] Antoine Maillard, Florent Krzakala, Yue M Lu, and Lenka Zdeborová. "Construction of optimal spectral methods in phase retrieval". In: Mathematical and Scientific Machine Learning. PMLR. 2022, pp. 693-720.
[Man+17] Andre Manoel, Florent Krzakala, Marc Mézard, and Lenka Zdeborová. "Multilayer generalized linear estimation". In: 2017 IEEE International Symposium on Information Theory (ISIT). IEEE. 2017, pp. 2098-2102.
[Méz24] Marc Mézard. "Spin glass theory and its new challenge: structured disorder". In: Indian Journal of Physics 98.11 (2024), pp. 3757-3768.
[MM19] Marco Mondelli and Andrea Montanari. "Fundamental Limits of Weak Recovery with Applications to Phase Retrieval". In: Foundations of Computational Mathematics 19.3 (June 2019), pp. 703-773. ISSN: 1615-3383. dor: 10.1007/s10208-018-9395-y.
[MM21] Charles H Martin and Michael W Mahoney. "Implicit self-regularization in deep neural networks: Evidence from random matrix theory and implications for learning". In: Journal of Machine Learning Research 22.165 (2021), pp. 1-73.
[MM22] Song Mei and Andrea Montanari. "The Generalization Error of Random Features Regression: Precise Asymptotics and the Double Descent Curve". In: Communications on Pure and Applied Mathematics 75.4 (2022), pp. 667-766. dor: https://doi.org/10.1002/cpa.22008.
[MMM22] Song Mei, Theodor Misiakiewicz, and Andrea Montanari. "Generalization error of random feature and kernel methods: Hypercontractivity and kernel matrix concentration". In: Applied and Computational Harmonic Analysis 59 (2022), pp. 3-84.
[MMN18] Song Mei, Andrea Montanari, and Phan-Minh Nguyen. "A mean field view of the landscape of two-layer neural networks". In: Proceedings of the National Academy of Sciences 115.33 (2018), E7665-E7671.
[MPM21] Charles H Martin, Tongsu Peng, and Michael W Mahoney. "Predicting trends in the quality of state-of-the-art neural networks without access to training or testing data". In: Nature Communications 12.1 (2021), p. 4122.
[MRS22] Alexander Maloney, Daniel A Roberts, and James Sully. "A solvable model of neural scaling laws". In: arXiv preprint arXiv:2210.16859 (2022).
[MS22] Andrea Montanari and Basil N Saeed. "Universality of empirical risk minimization". In: Conference on Learning Theory. PMLR. 2022, pp. 4310-4312.
[MS24] Theodor Misiakiewicz and Basil Saeed. "A non-asymptotic theory of Kernel Ridge Regression: deterministic equivalents, test error, and GCV estimator". In: arXiv preprint arXiv:2403.08938 (2024).
[MW24] Andrea Montanari and Yuchen Wu. "Statistically optimal firstorder algorithms: a proof via orthogonalization". In: Information and Inference: A Journal of the IMA 13.4 (2024), iaae027.
[Nak+21a] Preetum Nakkiran, Gal Kaplun, Yamini Bansal, Tristan Yang, Boaz Barak, and Ilya Sutskever. "Deep double descent: Where bigger models and more data hurt". In: Journal of Statistical Mechanics: Theory and Experiment 2021.12 (2021), p. 124003.
[Nak+21b] Preetum Nakkiran, Prayaag Venkat, Sham M. Kakade, and Tengyu Ma. "Optimal Regularization can Mitigate Double Descent". In: International Conference on Learning Representations. 2021.
[NW72] John Ashworth Nelder and Robert WM Wedderburn. "Generalized linear models". In: Journal of the Royal Statistical Society Series A: Statistics in Society 135.3 (1972), pp. 370-384.
[Opp+90] Manfred Opper, W Kinzel, J Kleinz, and R Nehl. "On the ability of the optimal perceptron to generalise". In: Journal of Physics A: Mathematical and General 23.11 (1990), p. L581.
[OTH13] Samet Oymak, Christos Thrampoulidis, and Babak Hassibi. "The squarederror of generalized lasso: A precise analysis". In: 2013 51st Annual Allerton Conference on Communication, Control, and Computing (Allerton). IEEE. 2013, pp. 1002-1009.
[Paq+24] Elliot Paquette, Courtney Paquette, Lechao Xiao, and Jeffrey Pennington. " $4+3$ phases of compute-optimal neural scaling laws". In: Advances in Neural Information Processing Systems 37 (2024), pp. 16459-16537.
[Ped+11] F. Pedregosa, G. Varoquaux, A. Gramfort, V. Michel, B. Thirion, O. Grisel, M. Blondel, P. Prettenhofer, R. Weiss, V. Dubourg, J. Vanderplas, A. Passos, D. Cournapeau, M. Brucher, M. Perrot, and E. Duchesnay. "Scikit-learn: Machine Learning in Python". In: Journal of Machine Learning Research 12 (2011), pp. 2825-2830.
[Pes+22] Luca Pesce, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Subspace clustering in high-dimensions: Phase transitions \& Statistical-to-Computational gap". In: Advances in Neural Information Processing Systems 35 (2022), pp. 2708727099.
[Pes+23] Luca Pesce, Florent Krzakala, Bruno Loureiro, and Ludovic Stephan. "Are Gaussian data all you need? The extents and limits of universality in highdimensional generalized linear estimation". In: International Conference on Machine Learning. PMLR. 2023, pp. 27680-27708.
[PRB18] Loucas Pillaud-Vivien, Alessandro Rudi, and Francis Bach. "Statistical optimality of stochastic gradient descent on hard learning problems through multiple passes". In: Advances in Neural Information Processing Systems 31 (2018).
[RR07] Ali Rahimi and Benjamin Recht. "Random features for large-scale kernel machines". In: Advances in neural information processing systems 20 (2007).
[RR08] Ali Rahimi and Benjamin Recht. "Weighted sums of random kitchen sinks: Replacing minimization with randomization in learning". In: Advances in neural information processing systems 21 (2008).
[RR17] Alessandro Rudi and Lorenzo Rosasco. "Generalization properties of learning with random features". In: Advances in neural information processing systems 30 (2017).
[RV18] Cynthia Rush and Ramji Venkataramanan. "Finite sample analysis of approximate message passing algorithms". In: IEEE Transactions on Information Theory 64.11 (2018), pp. 7264-7286.
[RV22] Grant Rotskoff and Eric Vanden-Eijnden. "Trainability and accuracy of artificial neural networks: An interacting particle system approach". In: Communications on Pure and Applied Mathematics 75.9 (2022), pp. 1889-1935.
[RZH03] Saharon Rosset, Ji Zhu, and Trevor Hastie. "Margin maximizing loss functions". In: Advances in neural information processing systems 16 (2003).
[Sch+23] Dominik Schröder, Hugo Cui, Daniil Dmitriev, and Bruno Loureiro. "Deterministic equivalent and error universality of deep random features learning". In: International Conference on Machine Learning. PMLR. 2023, pp. 30285-30320.
[Sch+24a] Dominik Schröder, Hugo Cui, Daniil Dmitriev, and Bruno Loureiro. "Deterministic equivalent and error universality of deep random features learning*". In: Journal of Statistical Mechanics: Theory and Experiment 2024.10 (Oct. 2024), p. 104017. dor: 10.1088/1742-5468/ad65e2.
[Sch+24b] Dominik Schröder, Daniil Dmitriev, Hugo Cui, and Bruno Loureiro. "Asymptotics of Learning with Deep Structured (Random) Features". In: International Conference on Machine Learning. Vol. 235. PMLR, 21-27 Jul 2024, pp. 4386243894.
[SGL25] Soletskyi, Roman, Marylou Gabrié, and Bruno Loureiro. "A theoretical perspective on mode collapse in variational inference". In: Machine Learning: Science and Technology 6.2 (2025), p. 025056.
[SGW20] Stefano Spigler, Mario Geiger, and Matthieu Wyart. "Asymptotic learning curves of kernel methods: empirical data versus teacher-student paradigm". In: Journal of Statistical Mechanics: Theory and Experiment 2020.12 (2020), p. 124001.
[SGW20b] Stefano Spigler, Mario Geiger, and Matthieu Wyart. "Asymptotic learning curves of kernel methods: empirical data versus teacher-student paradigm". In: Journal of Statistical Mechanics: Theory and Experiment 2020.12 (2020), p. 124001.
[SKZ14] Alaa Saade, Florent Krzakala, and Lenka Zdeborová. "Spectral clustering of graphs with the bethe hessian". In: Advances in neural information processing systems 27 (2014).
[Sou+18] Daniel Soudry, Elad Hoffer, Mor Shpigel Nacson, Suriya Gunasekar, and Nathan Srebro. "The implicit bias of gradient descent on separable data". In: Journal of Machine Learning Research 19.70 (2018), pp. 1-57.
[Spi+19] Stefano Spigler, Mario Geiger, Stéphane d'Ascoli, Levent Sagun, Giulio Biroli, and Matthieu Wyart. "A jamming transition from under-to over-parametrization affects generalization in deep learning". In: Journal of Physics A: Mathematical and Theoretical 52.47 (2019), p. 474001.
[SS20] Justin Sirignano and Konstantinos Spiliopoulos. "Mean field analysis of neural networks: A central limit theorem". In: Stochastic Processes and their Applications 130.3 (2020), pp. 1820-1852.
[SS95a] David Saad and Sara Solla. "Dynamics of on-line gradient descent learning for multilayer neural networks". In: Advances in neural information processing systems 8 (1995).
[SS95b] David Saad and Sara A Solla. "Exact solution for on-line learning in multilayer neural networks". In: Physical Review Letters 74.21 (1995), p. 4337.
[SS95c] David Saad and Sara A Solla. "On-line learning in soft committee machines". In: Physical Review E 52.4 (1995), p. 4225.
[SS96] David Saad and Sara Solla. "Learning with noise and regularizers in multilayer neural networks". In: Advances in Neural Information Processing Systems 9 (1996).
[Sto13] Mihailo Stojnic. "A framework to characterize performance of lasso algorithms". In: arXiv preprint arXiv:1303.7291 (2013).
[Tan+25] Kasimir Tanner, Matteo Vilucchio, Bruno Loureiro, and Florent Krzakala. "A High Dimensional Statistical Model for Adversarial Training: Geometry and Trade-Offs". In: International Conference on Artificial Intelligence and Statistics. PMLR. 2025, pp. 2530-2538.
[TB23] Alexander Tsigler and Peter L Bartlett. "Benign overfitting in ridge regression". In: Journal of Machine Learning Research 24.123 (2023), pp. 1-76.
[Tro+25] Emanuele Troiani, Yatin Dandi, Defilippis, Leonardo, Lenka Zdeborova, Bruno Loureiro, and Florent Krzakala. "Fundamental computational limits of weak learnability in high-dimensional multi-index models". In: International Conference on Artificial Intelligence and Statistics. PMLR. 2025, pp. 2467-2475.
[TSL00] Joshua B Tenenbaum, Vin de Silva, and John C Langford. "A global geometric framework for nonlinear dimensionality reduction". In: science 290.5500 (2000), pp. 2319-2323.
[Tsy08] A.B. Tsybakov. Introduction to Nonparametric Estimation. Springer Series in Statistics. Springer New York, 2008. isbn: 9780387790527.
[TV11] Terence Tao and Van Vu. "Random matrices: Universality of local eigenvalue statistics". In: Acta Mathematica 206.1 (2011), pp. 127-204. dor: 10. 1007 / s11511-011-0061-3.
[TV23] Yan Shuo Tan and Roman Vershynin. "Online stochastic gradient descent with arbitrary initialization solves non-smooth, non-convex phase retrieval". In: Journal of Machine Learning Research 24.58 (2023), pp. 1-47.
[Var66] SR Srinivasa Varadhan. "Asymptotic probabilities and differential equations". In: Communications on Pure and Applied Mathematics 19.3 (1966), pp. 261-286.
[Vei+22] Rodrigo Veiga, Ludovic Stephan, Bruno Loureiro, Florent Krzakala, and Lenka Zdeborová. "Phase diagram of stochastic gradient descent in high-dimensional two-layer neural networks". In: Advances in Neural Information Processing Systems 35 (2022), pp. 23244-23255.
[Vem10] Santosh S Vempala. "A random-sampling-based algorithm for learning intersections of halfspaces". In: Journal of the ACM (JACM) 57.6 (2010), pp. 114.
[Ver18] R. Vershynin. High-Dimensional Probability: An Introduction with Applications in Data Science. Cambridge Series in Statistical and Probabilistic Mathematics. Cambridge University Press, 2018. isbn: 9781108415194.
[Vil+24] Matteo Vilucchio, Nikolaos Tsilivis, Bruno Loureiro, and Julia Kempe. "On the Geometry of Regularization in Adversarial Training: High-Dimensional Asymptotics and Generalization Bounds". In: arXiv preprint arXiv:2410.16073 (2024).
[VZL25] Matteo Vilucchio, Lenka Zdeborová, and Bruno Loureiro. "On the existence of consistent adversarial attacks in high-dimensional linear classification". In: arXiv preprint arXiv:2506.12454 (2025).
[Wan+24] Zhichao Wang, Andrew Engel, Anand D Sarwate, Ioana Dumitriu, and Tony Chiang. "Spectral evolution and invariance in linear-width neural networks". In: Advances in Neural Information Processing Systems 36 (2024).
[Wig93] Eugene P Wigner. "Characteristic vectors of bordered matrices with infinite dimensions i". In: The Collected Works of Eugene Paul Wigner: Part A: The Scientific Papers. Springer, 1993, pp. 524-540.
[WX20] Denny Wu and Ji Xu. "On the optimal weighted $\ell_{2}$ regularization in overparameterized linear regression". In: Advances in Neural Information Processing Systems 33 (2020), pp. 10112-10123.
[Xia+22] Lechao Xiao, Hong Hu, Theodor Misiakiewicz, Yue M Lu, and Jeffrey Pennington. "Precise learning curves and higher-order scaling limits for dot product kernel regression". In: Thirty-sixth Conference on Neural Information Processing Systems (NeurIPS). 2022.
[XRV17] Han Xiao, Kashif Rasul, and Roland Vollgraf. "Fashion-mnist: a novel image dataset for benchmarking machine learning algorithms". In: arXiv preprint arXiv:1708.07747 (2017).
[Yan+12] Tianbao Yang, Yu-Feng Li, Mehrdad Mahdavi, Rong Jin, and Zhi-Hua Zhou. "Nyström method vs random fourier features: A theoretical and empirical comparison". In: Advances in neural information processing systems 25 (2012).
[Yua11] Ming Yuan. "On the identifiability of additive index models". In: Statist. Sinica 21.4 (2011), pp. 1901-1911. Issn: 1017-0405,1996-8507. dor: $10.5705 / \mathrm{ss}$. 2008.117. URL: https://doi.org/10.5705/ss.2008.117.
[Zha+16] Chiyuan Zhang, Samy Bengio, Moritz Hardt, Benjamin Recht, and Oriol Vinyals. "Understanding deep learning requires rethinking generalization". In: arXiv preprint arXiv:1611.03530 (2016).
[Zha05] Tong Zhang. "Learning bounds for kernel regression using effective data dimensionality". In: Neural computation 17.9 (2005), pp. 2077-2098.

\section*{RÉSUMÉ}

Ce manuscrit résume une partie de mon activité de recherche menée au cours des sept dernières années. Le fil conducteur des résultats présentés est la question de l'adaptativité dans les réseaux de neurones à deux couches, c'est-à-dire la manière dont l'apprentissage des représentations - l'ajustement à la structure des données au cours de l'entraînement - permet une généralisation efficace dans des régimes où les données sont limitées. L'accent principal est mis sur l'analyse asymptotique de la performance de généralisation typique des réseaux à deux couches entraînés sur des tâches présentant une structure latente de basse dimension, le modèle multi-indices. Le Chapitre 2 présente une caractérisation précise du risque dans un cadre non adaptatif où les représentations du réseau sont figées, aussi connu sous le nom de random features model. Le Chapitre 3 étudie comment l'apprentissage des représentations au cours des premières étapes de l'entraînement améliore la généralisation par rapport à ce modèle de référence à caractéristiques figées. Enfin, le Chapitre 4 aborde les limites computationnelles fondamentales de l'apprentissage des fonctions multi-indices dans le régime proportionnel. Pris dans leur ensemble, ces résultats offrent une image mathématique des mécanismes qui sous-tendent l'apprentissage des représentations et montrent comment l'adaptativité à la structure des données permet une généralisation efficace.

\section*{ABSTRACT}

This manuscript summarises part of my research activity over the past seven years. The unifying theme of the results presented here is the question of adaptivity in two-layer neural networks - namely, how feature learning, i.e. adjusting to structure in the data during training, enables efficient generalisation in regimes where data is scarce. The main focus is the typical-case asymptotic analysis of the generalisation performance of twolayer networks trained on tasks with underlying low-dimensional structure, the multi-index model. Chapter 2 discusses a sharp characterisation of the risk in a non-adaptive setting where the network features are fixed, known as the random features model. Chapter 3 investigates how representational learning during the first few steps of training improves generalisation compared with this fixed-feature benchmark. Finally, Chapter 4 addresses the fundamental computational limits of learning multi-index functions in the proportional regime. Taken together, these results provide a clear mathematical picture of the mechanisms underlying feature learning, and demonstrate how adaptivity to structure in the data enables efficient generalisation.
