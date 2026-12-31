[English](EDR.en.md) · **简体中文** · [日本語](EDR.ja.md) · [한국어](EDR.ko.md) · [Русский](EDR.ru.md) · [PDF](../output/pdf/EDR.pdf) · [README](../README.zh-CN.md)

# 从停机问题到病毒检测

**EDR 对程序的预判与对事件的拦截有何不同**

endlessparadox · GPT 6.3 Astra

## 摘要

终端检测与响应系统（EDR）能否在程序启动前作出一次最终裁决，放行全部无害程序，同时拦住全部病毒？在精确自复制模型中，我们用原始递归单射把停机问题归约到病毒识别。待测程序在每个输入上都停机，且要么始终静默，要么在所有足够大的输入上都复制自身。即使系统可以无限期等待，任何可计算枚举的放行规则仍会在这两类程序中合计犯下无穷多个错误。

这个限制取决于裁决的时机。若每次写入在生效前都经过可信仲裁，且能看见来源与完整输出，同一复制规则存在精确可计算的拦截器。文中给出两方面的 Lean 4 证明，明确程序级预判与事件级控制各自所需的条件。

**关键词**　停机问题　自复制　可计算枚举　终端检测与响应　形式化验证

## 1　“百分之百正确”要求什么

设系统收到一个程序。若它先回答“允许”，此后就不再干预，判断依据必须覆盖程序在所有可能环境中的行为。若它只需在一次具体写入即将生效时回答“允许”，判断对象就缩小到了眼前这次请求。两个问题的答案可以不同。

| 裁决对象 | 必须满足的规格 | 本文的结果 |
| --- | --- | --- |
| 整个程序 | 每次给出正确的二元结论 | 不可判定 |
| 最终放行 | 安全者终获放行，危险者永不放行 | 即使允许等待也不可能 |
| 一次写入 | 完全仲裁，来源与输出均可见 | 可精确拦截 |
| 一次写入 | 仅能看到输出，来源不可见 | 信息不足 |

“全部拦截”单独看很容易实现，拒绝一切即可。本文关心的是同时避免两种错误。**漏报**指具有目标行为却判为无害，**误报**指没有目标行为却判为有害。把正判解释为禁止启动时，两者分别对应漏放与误拦。这个全称规格不涉及某个测试集的样本分布。

<!-- page -->

## 2　把自复制定义为一个可验证的事件

### 2.1　程序、环境与输出

取 mathlib 的偏递归程序类型 `Nat.Partrec.Code`，记为 $C$。程序 $c$ 在环境输入 $n\in\mathbb{N}$ 上的偏函数值记作 $\varphi_c(n)$。记号 $\downarrow$ 表示计算有结果，$\uparrow$ 表示无结果。程序编码 $e:C\to\mathbb{N}$ 可有效解码。对程序与输入构成的实例 $a=(p,x)$，定义停机谓词

$$
H(p,x)\ \Longleftrightarrow\ \varphi_p(x)\downarrow .
$$

模型有一个源位置和一个初始为空的目标位置。源位置存放 $c$。运行产生的自然数是交给目标位置的唯一请求。输出 $0$ 表示不写，输出 $m+1$ 表示安装编码为 $m$ 的程序。若运行发散，就没有请求。在模型内，安装自己的编码意味着目标得到相同的程序，之后在相同输入上具有相同行为。定义

$$
\tau(c)=e(c)+1,\qquad V(c)\ \Longleftrightarrow\ \exists n\;\varphi_c(n)=\tau(c).
$$

这里的等号要求计算确实返回右侧的数。$V$ 只描述未经授权的精确自复制，模型约定空目标上的这类复制一律禁止。它不推断作者意图，也不识别变体。程序即便偶然产生自己的编码，也满足这个行为定义。文中“安全”仅指没有该行为。

### 2.2　为什么不能直接套用 Rice 定理

Rice 定理处理由所计算的偏函数决定的非平凡性质。这里的比较对象含程序自己的编码。两个程序即便对每个输入都返回相同结果，也可能得到相反的标签。

> **引理 1　自复制性质依赖代码身份。** 存在程序 $p,q$ 满足 $\varphi_p=\varphi_q$，且 $V(p)$ 成立，$V(q)$ 不成立。

**证明。** Kleene 第二递归定理给出一个程序 $p$，在每个输入上都返回 $\tau(p)$。把 $p$ 的第一个参数固定为 $0$，得到 $q=\mathrm{curry}(p,0)$。由于 $p$ 是常值程序，$q$ 同样始终返回 $\tau(p)$。在这里采用的语法编码中，组合程序的编码严格大于其子程序的编码，因此 $e(q)>e(p)$。于是 $q$ 从不输出 $\tau(q)$。证毕。

这个例子也解释了为何固定点需要出现在归约里。我们需要生成的程序能指称自己的精确编码。Lean 中的 `not_extensional` 还为第 6 节提供了两个可实现的观测样本。

### 2.3　停机问题的对角线矛盾

假设有总算法 $d$ 能判断任意代码在输入 $0$ 时是否停机。对候选代码 $r$，定义一个偏计算，若 $d(r)$ 预测停机就发散，若预测不停机就返回 $0$。第二递归定理给出代码 $q$，其行为恰好是这个偏计算取 $r=q$ 时的行为。于是 $H(q,0)$ 等价于 $d(q)$ 预测不停机，与预测正确性矛盾。故即使固定输入为 $0$，停机问题也不可判定。

<!-- page -->

## 3　从停机实例构造总停机的待测程序

> **定理 1　单射归约。** 存在原始递归单射 $f:C\times\mathbb{N}\to C$。对每个实例 $a$，程序 $f(a)$ 在所有输入上停机，并且 $H(a)\Longleftrightarrow V(f(a))$。

### 3.1　把无限等待换成对输入的存在量化

令 $B(a,n)$ 表示 mathlib 的有界求值器 `evaln` 在预算 $n$ 下对实例 $a$ 返回了结果。每个这样的试验都结束。预算是求值器的内部界，与真实时间或 CPU 指令条数没有固定换算关系。求值器的可靠性、完备性和单调性共同给出

$$
B(a,n)\Rightarrow H(a),\qquad H(a)\Rightarrow\exists k\;\forall n\geq k,\ B(a,n).
$$

用待测程序的输入 $n$ 作为预算。模板用一次有界求值的结果定义输出，对输入的存在量化覆盖所有预算。下面的逐点等式描述输入输出行为，不对具体实现的调用次数作保证。$0$ 表示无操作。

$$
B(a,n)\Rightarrow\varphi_{f(a)}(n)=\tau(f(a)),\qquad
\neg B(a,n)\Rightarrow\varphi_{f(a)}(n)=0.
$$

### 3.2　如何同时保证自指与可计算性

对每个实例分别挑一个固定点，不能保证挑选过程可计算。下面只取**一个**模板的固定点。令 $i$ 为实例 $a$ 的编码，$S(r,i)$ 表示把程序 $r$ 的第一个参数固定为 $i$。由参数化定理，

$$
\varphi_{S(r,i)}(n)=\varphi_r(\langle i,n\rangle).
$$

给定候选根代码 $r$ 和输入 $\langle i,n\rangle$，模板先解码 $i$ 并计算 $B(a,n)$。成功时返回 $\tau(S(r,i))$，否则返回 $0$。这些都是原始递归运算。第二递归定理给出根代码 $r_*$，使其行为等于模板以 $r_*$ 为根时的行为。现在固定这个常数并定义 $f(a)=S(r_*,e(a))$，其中 $e$ 也表示配对实例的编码。

代回即得所需等式。参数化运算和编码都是原始递归的，且这里的 `curry` 保留嵌入参数，故 $f$ 为单射。若 $H(a)$ 不成立，所有输出均为 $0$。若成立，从某个预算开始每个输出都等于自身标记。两种情况的每次求值都结束，定理得证。Lean 中 `uniform_specialization` 给出逐点等式，`gap_reduction` 给出两类行为的分离。

### 3.3　一个可复核的例子

取 $p$ 为 `Code.zero`，令 $x=2$。预算 $2$ 不足，预算 $3$ 时求值得到 $0$。所以待测程序在输入 $2$ 时静默，在输入 $3$ 时输出自身标记。预算还取决于代码结构。`Code.comp .zero .succ` 也恒为零，但它先将输入加一，再把 $3$ 交给常零代码，预算要到 $4$ 才够。`PaperClaims.lean` 核验了两种代码的结果和待测程序的两个输出。

<!-- page -->

## 4　为什么发现一次复制比排除所有复制容易

### 4.1　正例有有限证据

> **定理 2　可计算枚举完备性。** $V$ 是可计算枚举的。任意可计算枚举谓词均可通过可计算单射归约到 $V$，而 $\neg V$ 不可计算枚举。

称一个谓词可计算枚举，是指存在一个过程，恰好在正例上最终成功。负例上可以一直运行。对自复制而言，一个证据只需给出环境 $n$ 及求值预算 $k$。检验谓词为

$$
W(c,\langle n,k\rangle)\ \Longleftrightarrow\ \mathrm{evaln}(k,c,n)=\mathrm{some}(\tau(c)).
$$

**证明。** 该等式可由原始递归运算检验。有界求值的可靠性保证通过检验就确有复制，完备性保证每次真正的复制都有某个足够大的预算。因此 $V(c)\Longleftrightarrow\exists w\,W(c,w)$。按自然数顺序枚举配对编码 $w$，就不会被某个发散的环境卡住。

任取可计算枚举谓词 $P$，把它的识别过程编成固定程序 $p$。映射 $x\mapsto(p,e(x))$ 是单射，且 $P(x)$ 等价于该实例停机。再复合定理 1 的单射便得到 $P\leq_1 V$。若 $\neg V$ 也能被识别，交替运行两边的识别过程，总有一边成功。这就判定了 $V$，进而判定停机问题，矛盾。证毕。

特别地，假如手里有一个完美检测器 $D$，求解任意停机实例只需一次调用。先计算 $f(a)$，再把它交给 $D$，直接采用检测结果即可。写成等式就是

$$
H(a)\ \Longleftrightarrow\ V(f(a))\ \Longleftrightarrow\ D(f(a))=1.
$$

计算 $f(a)$ 时无需预知 $a$ 的答案。若原实例永不停止，检测器依然必须给出否定结论。正是这一要求使它与只寻找复制证据的半判定过程有了区别。

### 4.2　固定环境后，困难来自哪里

如果已经知道实际输入 $n_0$，程序级问题就变成 $V_{n_0}(c)$，只问这一次运行是否复制。定理 1 依赖对输入的存在量化，不能直接消去这个量词。对于任意偏程序，可以改用另一项归约。

> **定理 3　固定输入。** 对每个固定的 $n_0$，$V_{n_0}$ 在任意偏程序上不可判定。若承诺该次运行停机，存在对承诺域正确且终止的模拟过程。

**证明。** 沿用第 3 节的单一根代码与参数化方法。新模板忽略环境参数，直接求值实例 $a$，若有结果就将结果映射为特化程序自身的标记。这样产生的 $g(a)$ 在 $a$ 不停机时发散，在 $a$ 停机时返回 $\tau(g(a))$，故 $H(a)\Longleftrightarrow V_{n_0}(g(a))$。反之，在该次运行必停机的承诺下，直接等到结果并与标记比较即可。`inspectRun_spec` 刻画了这个模拟过程的定义域和答案。

<!-- page -->

## 5　EDR 可以等到确认安全再放行吗

设放行不可撤销，此后系统不再干预。用 $A(c)$ 表示程序 $c$ 最终获准执行。只要有效过程能在有限阶段发出许可，$A$ 就可计算枚举。未获准包括明确拒绝和无限期等待。

令 $T(c)$ 表示每个输入上都停机。用 $Q$ 表示始终静默，用 $R$ 表示从某个输入起持续复制。

$$
Q(c)\ \Longleftrightarrow\ \forall n,\ \varphi_c(n)=0,\qquad
R(c)\ \Longleftrightarrow\ \exists k\;\forall n\geq k,\ \varphi_c(n)=\tau(c).
$$

> **定理 4　最终放行必有无穷多个错误。** 对任意可计算枚举的放行集合 $A$ 和任意自然数 $b$，都存在程序 $c$ 满足

$$
e(c)\geq b\ \land\ [(Q(c)\land\neg A(c))\ \vee\ (T(c)\land R(c)\land A(c))].
$$

**证明。** 先假设所有静默程序都获准，且所有持续复制的总程序都未获准。取第 3.2 节构造的 $f$。由 `gap_reduction`，原实例不停机时 $f(a)$ 属于 $Q$，停机时满足 $T\land R$。于是

$$
A(f(a))\ \Longleftrightarrow\ \neg H(a).
$$

这能半判定不停机。取 $a=(p,0)$，交替执行 $p$ 和放行过程即可判定输入 $0$ 上的停机问题，违反第 2.3 节。通过枚举有限证书来放行也受此限制，只要证书检验可计算。

若出错的程序编码都小于 $b$，就能用一张有限表纠正这些错误。遇到表中的静默程序便放行，遇到表中持续复制的总程序便拒绝，其余沿用原过程。这个放行集合仍可计算枚举，却满足刚排除的两项保证。这里只用到有限表的存在性，无需能找出错误。证毕。

### 5.1　每个总可计算二分类器都有无穷多个错误

> **推论 4.1。** 设 $D$ 为总可计算二分类器，$1$ 表示报警。对任意 $b$，都有编码至少为 $b$ 的静默程序被误报，或有编码至少为 $b$ 的持续复制的总程序被漏报。

取 $A(c)\Longleftrightarrow D(c)=0$ 即可应用定理 4。静默程序不会复制，持续复制的总程序一定会复制。因此两类反例都在每个输入上停机，且 $D(c)$ 与 $V(c)$ 的真值不同。错误合计无穷，未必两种都发生。例如，始终报警的分类器只会误报。

每个分类器都有反例，反例可以因分类器而异。无穷多个错误可以集中在总概率极小的样本上，无法据此估计实际错误率。

<!-- page -->

## 6　写入前的精确拦截何时可行

### 6.1　完全仲裁的正面结果

考虑不同的接口。系统允许程序先计算。所有输出在生效前都经过仲裁器，仲裁器看到真实来源 $c$ 和候选值 $y$，且能在这个边界上阻止写入。定义拒绝规则

$$
D_{\mathrm{event}}(c,y)=1\ \Longleftrightarrow\ y=\tau(c).
$$

> **定理 5　事件级精确性。** 该规则原始递归。记 $M(c,n)$ 为过滤后被提交的偏输出。对任意 $c,n,y$，有

$$
y\in M(c,n)\ \Longleftrightarrow\ (\varphi_c(n)=y\ \land\ y\ne\tau(c)).
$$

**证明。** 若运行没有结果，就无可提交的值。否则把唯一结果与来源标记比较，相等就抑制，不等就原样提交。因此没有一次自复制能够提交。对满足 $\neg V(c)$ 的程序，过滤前后的偏输出逐点相等。这里用同一个空结果表示无提交，模型不比较阻塞时长、退出码或系统开销。

### 6.2　若观测缺失，计算能力无法补足信息

设 $o:E\to O$ 是观测映射，$P$ 是待拦截事件的集合。只依赖观测的精确规则存在，当且仅当

$$
\forall u,v,\quad o(u)=o(v)\ \Longrightarrow\ (P(u)\Longleftrightarrow P(v)).
$$

必要性来自相同观测只能得到同一个答案。充分性可令规则拒绝恰好那些至少对应一个禁止事件的观测。条件保证它不会误拦。这个判据只保证数学上的规则存在，还须单独证明可计算性。若只能看到输出，引理 1 的两个程序产生相同的 $\tau(p)$，一个在复制自己，另一个没有。此时连任意集合意义下的精确规则都不存在。

### 6.3　结论适用于哪些系统

要把定理 4 用于另一种语言或策略，需要有效地嵌入两类实例，并证明策略确实放行静默类、拒绝持续复制类。仅仅把病毒集合扩大，并不能自动继承不可判定性。若输入集合有限且每次计算有已知有效界，逐一求值即可判定本模型的性质。对固定测试集取得满分、隔离所有未授权写入、或者在运行途中撤回权限，也都不与定理 4 冲突。

**结论。** 如果一个系统承诺对任意程序准确识别其全部未来复制能力，并据此一次性决定是否允许执行，那么它已承担了不可判定的任务。若承诺只涉及某类可见事件，则必须说明事件在何时可见、系统能否在生效前阻止事件，以及哪些正常行为必须保留。这些条件决定拦截规格能否实现。

<!-- page -->

## 7　形式化范围与复核方法

证明基于 Lean 4.37.1 和同版 mathlib。程序表示、通用求值、参数化定理、递归定理及停机集合的可计算枚举性来自 mathlib。下表列出 `EDR` 命名空间的主要声明。`Part` 表示可能无结果的计算，`REPred` 表示可计算枚举谓词。

| 论文结果 | 文件 | 主要声明 |
| --- | --- | --- |
| 引理 1 | `Model.lean` | `not_extensional` |
| 停机问题 | `Reduction.lean` | `halting_zero_diagonal` |
| 定理 1 | `Reduction.lean` | `total_reduction`, `gap_reduction` |
| 定理 2 | `Recognition.lean` | `virus_re`, `virus_complete`, `virus_not_co_re` |
| 定理 3 | `SingleRun.lean` | `fixed_input_undecidable`, `inspectRun_partrec`, `inspectRun_spec` |
| 定理 4 | `Admission.lean` | `no_perfect_release`, `unbounded_release_errors` |
| 推论 4.1 | `Admission.lean` | `unbounded_gap_errors`, `unbounded_errors` |
| 定理 5 | `Enforcement.lean` | `deny_primrec`, `committed_iff` |
| 观测判据 | `Enforcement.lean` | `observation_criterion`, `output_only_impossible` |

在仓库根目录运行 `lake --wfail build` 编译证明及 `PaperClaims.lean` 中的回归测试。`lake env lean -DwarningAsError=true Audit.lean` 检查公开声明的传递公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。`lake env leanchecker -v EDR PaperClaims` 在内核中重放证明与测试。具体产品到模型的语义保持翻译仍需另证。

### 相关工作与文献

图灵奠定了不可判定性理论的基础 [1]。Cohen 讨论病毒防御的极限 [2]，Bonfante 等用递归定理刻画自复制 [3]，Schneider 研究运行时监控 [4]。本文采用偏递归函数的形式化 [5, 6]。Case 和 Moelius 研究对给定病毒不漏报的总判决 [7]。本文考察代码自身的复制，允许放行过程一直等待。

[1] A. M. Turing. [On Computable Numbers, with an Application to the Entscheidungsproblem](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf). Proceedings of the London Mathematical Society, 42, 230–265, 1936–1937.

[2] F. Cohen. [Computer Viruses: Theory and Experiments](https://doi.org/10.1016/0167-4048%2887%2990122-2). Computers & Security, 6(1), 22–35, 1987.

[3] G. Bonfante, M. Kaczmarek, J.-Y. Marion. [A Classification of Viruses Through Recursion Theorems](https://doi.org/10.1007/978-3-540-73001-9_8). Computation and Logic in the Real World, 2007.

[4] F. B. Schneider. [Enforceable Security Policies](https://www.cs.cornell.edu/fbs/publications/EnfSecPols.pdf). ACM Transactions on Information and System Security, 3(1), 30–50, 2000.

[5] M. Carneiro. [Formalizing Computability Theory via Partial Recursive Functions](https://doi.org/10.4230/LIPIcs.ITP.2019.12). ITP 2019, LIPIcs 141, 12:1–12:17.

[6] Lean mathlib community. [PartrecCode](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean), [Halting](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Halting.lean), [Reduce](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Reduce.lean). mathlib v4.37.1.

[7] J. Case and S. E. Moelius III. [Cautious Virus Detection in the Extreme](https://www.eecis.udel.edu/~case/papers/v_plas.pdf). PLAS 2007, 47–51.
