**English** · [简体中文](EDR.md) · [日本語](EDR.ja.md) · [한국어](EDR.ko.md) · [Русский](EDR.ru.md) · [PDF](../output/pdf/EDR.en.pdf) · [README](../README.md)

# From the Halting Problem to Virus Detection

**Predicting program behavior and blocking individual events in EDR**

endlessparadox · GPT 6.3 Astra

## Abstract

Can an endpoint detection and response (EDR) system make one final decision for every program, allowing all harmless programs and blocking every virus? In a model of exact self-copying, we give an injective primitive recursive reduction from the halting problem to virus recognition. Every program produced by the reduction terminates on every input. Depending on the original instance, it either stays silent on all inputs or copies itself on every sufficiently large input. Every total computable binary classifier therefore errs on infinitely many program codes. Even a system that can wait forever on dangerous programs cannot guarantee eventual admission of all safe programs while keeping every dangerous program out.

The timing of the decision matters. If a trusted monitor sees the source and full output of every write before it takes effect, a computable rule can block exactly the prohibited copies. We formalize both results in Lean 4 and identify the assumptions behind each guarantee.

**Keywords**  Halting problem, self-copying, computable enumerability, endpoint detection and response, formal verification

## 1  What would perfect accuracy require?

Suppose a system receives a program. If it grants permission once and never intervenes again, its decision must account for every environment the program might encounter. If it rules on a particular write just before that write takes effect, it only has to judge the current request. The answers to these two questions can differ.

| Decision | Required guarantee | Result |
| --- | --- | --- |
| Whole program | Always return the correct binary verdict | Undecidable |
| Final admission | Eventually admit all safe programs and never admit a dangerous one | Impossible even with unlimited waiting |
| One write | Mediate every write with source and output visible | Exact blocking is possible |
| One write | Observe the output alone | Insufficient information |

A system can block everything by denying every request. Our question is whether it can avoid both kinds of error. A **false negative** labels a program harmless when it has the target behavior. A **false positive** labels a program harmful when it lacks that behavior. If a positive verdict prevents launch, these errors respectively allow a prohibited program and block an innocent one. This universal guarantee makes no assumption about the sample distribution in a test set.

<!-- page -->

## 2  Defining a verifiable self-copy event

### 2.1  Programs, environments and outputs

Let $C$ be mathlib’s type `Nat.Partrec.Code` of partial recursive programs. Write $\varphi_c(n)$ for the partial value of program $c$ on environment input $n\in\mathbb{N}$. We write $\downarrow$ for convergence and $\uparrow$ for divergence. Program codes $e:C\to\mathbb{N}$ can be decoded effectively. For an instance $a=(p,x)$ consisting of a program and an input, define the halting predicate by

$$
H(p,x)\ \Longleftrightarrow\ \varphi_p(x)\downarrow .
$$

A source slot holds $c$ and a target slot starts empty. The natural number returned by a run is its only request to the target. Output $0$ leaves the slot alone. Output $m+1$ installs the program with code $m$. A divergent run makes no request. Installing the source’s own code puts the same program in the target, with identical behavior on the same inputs. Define

$$
\tau(c)=e(c)+1,\qquad V(c)\ \Longleftrightarrow\ \exists n\;\varphi_c(n)=\tau(c).
$$

Equality requires the computation to return the indicated number. The policy prohibits every exact self-copy into the empty target. The predicate $V$ captures that behavior alone. It does not infer intent or recognize variants. Even a program that emits its own tag by accident qualifies. Throughout, “safe” means that this behavior is absent.

### 2.2  Why Rice’s theorem does not apply directly

Rice’s theorem concerns nontrivial properties determined by the computed partial function. Here the comparison uses the program’s own code. Programs returning identical results on every input can receive opposite labels.

> **Lemma 1. Self-copying depends on code identity.** There exist programs $p,q$ with $\varphi_p=\varphi_q$ for which $V(p)$ holds and $V(q)$ fails.

**Proof.** Kleene’s second recursion theorem gives a program $p$ that returns $\tau(p)$ on every input. Fix its first argument at $0$ to obtain $q=\mathrm{curry}(p,0)$. Since $p$ is constant, $q$ also always returns $\tau(p)$. In this syntax encoding a composition has a strictly larger code than either component, so $e(q)>e(p)$. Thus $q$ never emits $\tau(q)$.

This example explains the use of a fixed point in the reduction. Each generated program must refer to its own exact code. The Lean theorem `not_extensional` also supplies the two realizable observations used in Section 6.

### 2.3  The diagonal contradiction for halting

Suppose a total algorithm $d$ predicts whether any code halts on input $0$. For candidate code $r$, define a partial computation that diverges if $d(r)$ predicts termination and returns $0$ otherwise. The second recursion theorem gives code $q$ whose behavior is that computation with $r=q$. Then $H(q,0)$ holds exactly when $d(q)$ predicts divergence, contradicting correctness. Halting is undecidable even with the input fixed at $0$.

<!-- page -->

## 3  Reducing halting to a test on total programs

> **Theorem 1. Injective reduction.** There is a primitive recursive injection $f:C\times\mathbb{N}\to C$ such that for each instance $a$, the program $f(a)$ halts on every input and $H(a)\Longleftrightarrow V(f(a))$.

### 3.1  Quantifying over inputs instead of waiting forever

Let $B(a,n)$ mean that mathlib’s bounded evaluator `evaln` returns a result for instance $a$ with budget $n$. Each trial terminates. This internal budget has no fixed conversion to elapsed time or CPU instructions. Soundness, completeness and monotonicity of the evaluator yield

$$
B(a,n)\Rightarrow H(a),\qquad H(a)\Rightarrow\exists k\;\forall n\geq k,\ B(a,n).
$$

We use the input $n$ of the program under test as its budget. Each run performs one bounded trial. Asking whether some run copies the program quantifies over all budgets. We seek the following pointwise equations, where $0$ means no action.

$$
B(a,n)\Rightarrow\varphi_{f(a)}(n)=\tau(f(a)),\qquad
\neg B(a,n)\Rightarrow\varphi_{f(a)}(n)=0.
$$

### 3.2  Making self-reference uniform and computable

Choosing a separate fixed point for each instance would leave open whether the choice is computable. We take **one fixed point** for the entire template. Let $i$ encode $a$ and let $S(r,i)$ specialize program $r$ by fixing its first argument to $i$. The parameter theorem gives

$$
\varphi_{S(r,i)}(n)=\varphi_r(\langle i,n\rangle).
$$

Given candidate root code $r$ and input $\langle i,n\rangle$, the template decodes $i$ and evaluates $B(a,n)$. On success it returns $\tau(S(r,i))$, otherwise $0$. All these operations are primitive recursive. The second recursion theorem gives a root code $r_*$ whose behavior agrees with the template using $r_*$ as root. Fix this constant and set $f(a)=S(r_*,e(a))$, using $e$ also for the encoding of pairs.

Substitution gives the desired equations. Encoding and specialization are primitive recursive. Here `curry` preserves the embedded argument, so $f$ is injective. If $H(a)$ fails, all outputs are $0$. If it holds, every sufficiently large budget produces the program’s own tag. Each evaluation terminates in either case. In Lean, `uniform_specialization` proves the equations and `gap_reduction` separates the two behaviors.

### 3.3  A checkable example

Take the constant-zero program $p$ and input $x=2$. Even for this program the evaluator requires a budget strictly greater than the input. Budget $2$ yields no result and budget $3$ yields $0$. Thus the generated program stays silent on input $2$ and emits its tag on input $3$. Only the existence of the original result matters, whatever its value. `Audit.lean` checks both budgets by reducing the definitions.

<!-- page -->

## 4  Why finding one copy is easier than ruling out all copies

### 4.1  Positive instances have finite witnesses

> **Theorem 2. Completeness for computably enumerable predicates.** $V$ is computably enumerable. Every computably enumerable predicate reduces to $V$ by a computable injection, and $\neg V$ is not computably enumerable.

A predicate is computably enumerable if a procedure eventually succeeds exactly on its positive instances. It may run forever on negative instances. An environment $n$ and evaluation budget $k$ suffice as a witness for self-copying. Define the witness test by

$$
W(c,\langle n,k\rangle)\ \Longleftrightarrow\ \mathrm{evaln}(k,c,n)=\mathrm{some}(\tau(c)).
$$

**Proof.** A primitive recursive test checks this equality. Soundness ensures that an accepted witness represents a real copy. Completeness gives a sufficiently large budget for each actual copy. Hence $V(c)\Longleftrightarrow\exists w\,W(c,w)$. Enumerating the paired codes $w$ in numerical order prevents a divergent environment from stalling the search.

For any computably enumerable predicate $P$, compile its recognizer into a fixed program $p$. The map $x\mapsto(p,e(x))$ is injective and the instance halts exactly when $P(x)$ holds. Composing with the injection in Theorem 1 gives $P\leq_1 V$. If $\neg V$ also had a recognizer, we could alternate steps of the two procedures until one succeeded. This would decide $V$ and hence halting, a contradiction.

In particular, one call to a perfect detector $D$ would solve any halting instance. Compute $f(a)$, submit it to $D$, and use its verdict directly.

$$
H(a)\ \Longleftrightarrow\ V(f(a))\ \Longleftrightarrow\ D(f(a))=1.
$$

Constructing $f(a)$ requires no advance knowledge of the answer. Even if the original computation never stops, the detector must return a negative verdict. A search for a positive witness has no such obligation.

### 4.2  What changes when the environment is fixed?

For a known input $n_0$, the predicate $V_{n_0}(c)$ asks whether this one run copies the program. Theorem 1 relies on an existential quantifier over inputs. Dropping it requires a different reduction for arbitrary partial programs.

> **Theorem 3. Fixed input.** For every fixed $n_0$, $V_{n_0}$ is undecidable on arbitrary partial programs. Under the promise that this run terminates, a simulator halts with the correct verdict on the promised domain.

**Proof.** Use the single root and specialization of Section 3. The new template ignores the environment parameter and evaluates $a$ directly. It maps any result to the specialized program’s own tag. The resulting $g(a)$ diverges when $a$ diverges and returns $\tau(g(a))$ when $a$ halts. Thus $H(a)\Longleftrightarrow V_{n_0}(g(a))$. Under the termination promise, one can simply await the result and compare it with the tag. The theorem `inspectRun_spec` gives the simulator’s domain and verdict.

<!-- page -->

## 5  Can EDR wait until it knows a program is safe?

Suppose an EDR system grants irrevocable permission and never intervenes after admission. Write $A(c)$ if it eventually admits program $c$. Analysis may involve static scanning, bounded simulation or progressively larger budgets. If an effective procedure can grant admission at a finite stage, then $A$ is computably enumerable. No uniform timeout is required, and the system may remain silent when it withholds permission.

Let $T(c)$ mean that the program halts on every input. Consider two classes with sharply different behavior.

$$
Q(c)\ \Longleftrightarrow\ \forall n,\ \varphi_c(n)=0,\qquad
R(c)\ \Longleftrightarrow\ \exists k\;\forall n\geq k,\ \varphi_c(n)=\tau(c).
$$

> **Theorem 4. Limits of eventual admission.** No computably enumerable predicate $A$ eventually admits every program in $Q$ while never admitting any program satisfying $T\land R$.

**Proof.** Suppose such an $A$ exists. Submit $f(a)$ from Theorem 1. If the original instance diverges, $f(a)$ belongs to $Q$ and will eventually be admitted. If it halts, $f(a)$ satisfies $T\land R$ and will never be admitted. Therefore

$$
A(f(a))\ \Longleftrightarrow\ \neg H(a).
$$

This semi-decides nonhalting. Take $a=(p,0)$ and alternate steps of $p$ on input zero with steps of the admission procedure. One of them must succeed. That would decide halting on input $0$, contradicting Section 2.3.

If admission requires a finite, computably checkable certificate, enumerating certificates recognizes the admission set. The same contradiction applies. Safety proofs can cover some programs. No such proof system can certify every silent program while excluding every total program that copies itself on all sufficiently large inputs.

### 5.1  Every total computable classifier makes infinitely many errors

> **Corollary 4.1.** Let $D$ be a total computable binary classifier with $1$ denoting an alarm. For every natural number $b$, there exists a total program $c$ with code at least $b$ such that $D(c)$ differs from the truth value of $V(c)$.

If a perfect classifier existed, granting permission on its negative verdicts would contradict Theorem 4. If a classifier erred on only finitely many total programs, store their codes and correct labels in a finite table. Return the corrected label on a match and otherwise use the original classifier. This total computable procedure would be correct on all total programs, a contradiction. The proof needs only the existence of the table. It does not require a way to find the errors.

The order of quantifiers matters. Each classifier has counterexamples, which may differ across classifiers. Infinitely many errors can lie on samples of arbitrarily small probability mass. The result gives no estimate of a deployed system’s error rate.

<!-- page -->

## 6  When can a monitor block exactly the right writes?

### 6.1  A positive result under complete mediation

Now let the program compute first. A monitor intercepts every output before it takes effect, sees the authentic source $c$ and proposed value $y$, and can prevent the write at that boundary. Define its denial rule by

$$
D_{\mathrm{event}}(c,y)=1\ \Longleftrightarrow\ y=\tau(c).
$$

> **Theorem 5. Exact event enforcement.** This rule is primitive recursive. Let $M(c,n)$ be the partial output committed after filtering. For all $c,n,y$ we have

$$
y\in M(c,n)\ \Longleftrightarrow\ (\varphi_c(n)=y\ \land\ y\ne\tau(c)).
$$

**Proof.** A run without a result submits nothing. Otherwise compare the unique result with the source tag. Suppress equal values and pass every other value through unchanged. No self-copy takes effect. For every program satisfying $\neg V(c)$, the filtered and original partial outputs agree pointwise. The model represents every absence of a committed value by the same empty result. It does not compare blocking time, exit codes or overhead.

### 6.2  What missing observations cost

Let $o:E\to O$ be an observation map and $P$ the set of events to block. An exact rule based only on what the monitor observes exists if and only if

$$
\forall u,v,\quad o(u)=o(v)\ \Longrightarrow\ (P(u)\Longleftrightarrow P(v)).
$$

Necessity follows because identical observations lead to the same verdict. For sufficiency, deny exactly the observations arising from at least one prohibited event. The condition prevents false denials. This criterion establishes existence as a mathematical function. Computability needs a separate proof. If only the output is visible, both programs in Lemma 1 produce $\tau(p)$, yet only one copies itself. In that case no exact rule exists, even without a computability requirement.

### 6.3  Scope of the conclusions

Applying Theorem 4 to another language or policy requires an effective embedding of the two classes and a proof that the policy admits the silent class and rejects the persistent copiers. Enlarging the set of viruses alone need not preserve undecidability. With finitely many inputs and known effective bounds on each run, exhaustive evaluation decides the property. Perfect scores on fixed test sets, confinement of unauthorized writes and revocation during execution are all compatible with Theorem 4.

**Conclusion.** A system that must predict whether any program could ever copy itself and decide admission once and for all faces an undecidable task. For a policy about observable events, the decisive questions concern when the event becomes visible, whether it can still be stopped, and which legitimate behavior must be preserved.

<!-- page -->

## 7  Formalization and verification

The proofs use Lean 4.37.1 and the matching mathlib release. The library supplies the program representation, universal evaluator, parameter theorem, second recursion theorem and computable enumerability of the halting set. The main declarations below belong to the `EDR` namespace. `Part` denotes a possibly undefined computation, and `REPred` a computably enumerable predicate.

| Result | File | Main declaration |
| --- | --- | --- |
| Lemma 1 | `Model.lean` | `not_extensional` |
| Halting problem | `Reduction.lean` | `halting_zero_diagonal` |
| Theorem 1 | `Reduction.lean` | `total_reduction` |
| Theorem 2 | `Recognition.lean` | `virus_re`, `virus_complete` |
| Theorem 3 | `SingleRun.lean` | `fixed_input_undecidable` |
| Theorem 4 | `Admission.lean` | `no_perfect_release` |
| Corollary 4.1 | `Admission.lean` | `unbounded_errors` |
| Theorem 5 | `Enforcement.lean` | `committed_iff` |
| Observability | `Enforcement.lean` | `observation_criterion` |

Run `lake build` in the repository root to compile the proofs. The command `lake env lean Audit.lean` checks the axiom dependencies of public declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`. Run `lake env leanchecker EDR` to replay the project declarations in each module’s import environment. The formalization supplies no semantics-preserving translation from any particular binary format, operating system or commercial product into this model.

### Related work and references

Turing laid the foundations for the study of undecidability [1]. Cohen studied the theoretical limits of virus defense [2]. Bonfante and colleagues characterized replication using recursion theorems [3]. Schneider studied policies enforceable by runtime monitoring [4]. Following the formalization of partial recursive functions [5, 6], we compare a reduction to total programs, eventual admission and event mediation in a single model.

[1] A. M. Turing. [On Computable Numbers, with an Application to the Entscheidungsproblem](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf). Proceedings of the London Mathematical Society, 42, 230–265, 1936–1937.

[2] F. Cohen. [Computer Viruses: Theory and Experiments](https://doi.org/10.1016/0167-4048%2887%2990122-2). Computers & Security, 6(1), 22–35, 1987.

[3] G. Bonfante, M. Kaczmarek, J.-Y. Marion. [A Classification of Viruses Through Recursion Theorems](https://doi.org/10.1007/978-3-540-73001-9_8). Computation and Logic in the Real World, 2007.

[4] F. B. Schneider. [Enforceable Security Policies](https://www.cs.cornell.edu/fbs/publications/EnfSecPols.pdf). ACM Transactions on Information and System Security, 3(1), 30–50, 2000.

[5] M. Carneiro. [Formalizing Computability Theory via Partial Recursive Functions](https://arxiv.org/abs/1810.08380). arXiv:1810.08380, 2019.

[6] Lean mathlib community. [PartrecCode](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean), [Halting](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Halting.lean), [Reduce](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Reduce.lean). mathlib v4.37.1.
