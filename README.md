# 从停机问题到病毒检测

[阅读论文（PDF，7 页）](output/pdf/EDR.pdf) · [阅读 Markdown 与公式](paper/EDR.md) · [Lean 证明入口](EDR.lean) · [公理审计](Audit.lean)

**能不能让 EDR 在程序启动前，对任意程序一次判准，既不漏放也不误拦？** 在本文的精确自复制模型下，答案是否定的。即使被测程序承诺对每个输入都停机，这个任务仍然不可判定。若决策推迟到每次实际写入生效之前，而且能完整观察来源和写入值，本文同时证明了该事件可以被精确拦截。

## 归约如何工作

程序向一个初始为空的抽象位置提交自然数。零表示不写，正数表示安装该数减一所编码的程序。谓词 $V(c)$ 表示存在某个输入，使程序 $c$ 输出自己的完整编码加一。模型约定这种复制未经授权。这里不涉及真实文件、操作系统或恶意代码样本。

给定程序 $p$ 和输入 $x$，构造总停机的待测程序 $f(p,x)$。每次输入一个预算，只做一次有界求值。用 Kleene 第二递归定理和参数化定理保证程序能得到自己的精确标记，并证明从实例到程序的变换是原始递归单射。

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| 原实例 | 待测程序在所有输入上的表现 | 理想检测器必须回答 |
| --- | --- | --- |
| 不停机 | 每个输入都返回零 | 放行 |
| 停机 | 所有足够大的输入都返回自身标记 | 拦截 |

因此，一次完美检测就能求解停机问题。即使允许系统永远不答复危险样本，只要所有静默程序最终都获得不可撤销的放行，就能半判定不停机，同样矛盾。

## 机器检查了哪些结论

| 证明文件 | 主要结论 |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional` 说明同一偏函数可以有相反的自复制标签，不能直接套用 Rice 定理。 |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal` 证明停机不可判定，`total_reduction` 给出总程序归约，`halts_oneOne_virus` 给出 $H\leq_1 V$。 |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`、`virus_complete` 和 `virus_not_co_re` 证明正例可计算枚举且完备，反例不可计算枚举。 |
| [SingleRun.lean](EDR/SingleRun.lean) | 固定一次输入后，任意偏程序上的问题仍不可判定。承诺该次运行终止时，`inspectRun_spec` 给出模拟判决。 |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release` 排除完美最终放行，`unbounded_errors` 证明每个总可计算二分类器在无穷多个总程序编码上出错。 |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff` 证明可完全仲裁的写入规则精确，`output_only_impossible` 证明只看输出不足以判断。 |

“无穷多个错误”没有给出现实流量上的错误率下界，也不意味着存在一个能骗过所有系统的共同样本。对实际端点系统套用结论前，需证明其可表达这些实例，且策略按上述规格区分两类程序。受限语言、有限评测集、运行时撤权与单项事件控制有各自的适用条件。

## 复现 Lean 验证

需要 Git 与 [Elan](https://lean-lang.org/install/manual/)。`lean-toolchain` 固定 Lean 4.37.1，`lake-manifest.json` 固定 mathlib v4.37.1 及传递依赖。首次构建需要联网。进入仓库根目录后执行

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake build
lake env lean Audit.lean
lake env leanchecker -v EDR
```

第一条命令只取相关模块的二进制缓存。`Audit.lean` 还核验了论文第 3.3 节的两个例子，并遍历 `EDR` 命名空间下的公开声明，检查传递公理依赖。只允许 `propext`、`Classical.choice`、`Quot.sound`。最后一条命令使用 Lean 自带的内核重放工具复核项目模块。仓库提供[自动验证工作流](.github/workflows/verify.yml)。

若使用已解压到仓库 `.local` 目录的便携版 Lean，可在当前 PowerShell 会话中先运行

```powershell
$env:Path = "$PWD\.local\lean-4.37.1-windows\bin;$env:Path"
```

## 重建 PDF

论文源文件为 [paper/EDR.md](paper/EDR.md)，可以独立编辑和阅读。可选的 [排版程序](paper/render.py) 在 Windows 下使用宋体、微软雅黑、Times New Roman、Consolas 和 Matplotlib 自带的 STIX 数学字体。以下命令使用 Python 3.10，在仓库根目录执行。Lean 验证不依赖 Python。

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r paper/requirements.txt
.\.venv\Scripts\python.exe paper/render.py
```

主要文献、mathlib 源码链接及论文与形式化声明的对照表见[论文第 7 节](paper/EDR.md)。
