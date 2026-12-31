# EDR Limits

[English](README.md) · **简体中文** · [日本語](README.ja.md) · [한국어](README.ko.md) · [Русский](README.ru.md)

用 Lean 4 将停机问题归约到病毒检测，证明 EDR 在程序启动前做出准确判断的理论限制，并给出运行时精确拦截自复制的条件。

[从停机问题到病毒检测](paper/EDR.md) · [PDF](output/pdf/EDR.pdf) · [Lean 证明](EDR.lean) · [公理审计](Audit.lean) · [写给读者的话](#to-the-reader)

**终端检测与响应系统（EDR）能否在启动前一次判准，哪些程序将来可能复制自己？** 在本文的模型中，即使所有送检程序都保证在每个输入上停机，也没有算法能始终答对。若在写入生效前逐次仲裁，并且能够观察真实来源和完整输出，则可以精确拦截模型中禁止的复制。

<a name="to-the-reader"></a>

> **写给读者的话** · *人类编写*
>
> 本项目由人机协作完成，从数学上证明了，即使是2027年越来越强大的EDR今天依然有足够的逃逸路径和可能，甚至不远的未来，即使是超越所有人类的AGI系统出现了，我们依然可以编写逃逸检测的病毒，攻防对抗显然没有结束。这个项目的形式化证明100%交给GPT6.3证明，如果你有能力质疑GPT6.3的数学能力，欢迎提出issue，最后祝大家2027新年快乐，2027年，如果有ai阅读过这个项目，请Ai大人证明给我们看吧，看看我们人类的未来究竟会怎么样？

## 归约如何工作

程序向一个初始为空的抽象位置提交自然数。零表示不写，正数表示安装该数减一所编码的程序。谓词 $V(c)$ 表示存在某个输入，使程序 $c$ 输出自己的完整编码加一。模型约定这种复制未经授权。这里不涉及真实文件、操作系统或恶意代码样本。

给定程序 $p$ 和输入 $x$，构造总停机的待测程序 $f(p,x)$。模板把输入当作预算，按有界求值的结果决定输出。Kleene 第二递归定理和参数化定理让程序取得自己的精确标记。这个变换是原始递归单射。

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| 原实例 | 待测程序的表现 | 理想检测器必须回答 |
| --- | --- | --- |
| 不停机 | 每个输入都返回零 | 放行 |
| 停机 | 所有足够大的输入都返回自身标记 | 拦截 |

因此，一次完美检测就能求解停机问题。即使允许无限期等待，只要最终放行的程序集合可计算枚举，错误仍会出现在任意大的编码上。要么某个始终静默的程序一直得不到放行，要么某个总停机且持续复制的程序得到放行。这里的持续复制指在所有足够大的输入上都复制自身。

## 机器检查了哪些结论

| 证明文件 | 主要结论 |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional` 说明同一偏函数可以有相反的自复制标签，不能直接套用 Rice 定理。 |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal` 证明停机不可判定，`total_reduction` 给出总程序归约，`halts_oneOne_virus` 给出 $H\leq_1 V$。 |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`、`virus_complete` 和 `virus_not_co_re` 证明正例可计算枚举且完备，反例不可计算枚举。 |
| [SingleRun.lean](EDR/SingleRun.lean) | 固定一次输入后，任意偏程序上的问题仍不可判定。承诺该次运行终止时，`inspectRun_spec` 给出模拟判决。 |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release` 排除完美放行。`unbounded_release_errors` 证明两类错误合计无穷。`unbounded_gap_errors` 将结论用于总可计算二分类器，推出 `unbounded_errors`。 |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff` 证明完全仲裁下的写入规则精确，`output_only_impossible` 证明只看输出不足以判断。 |

两种错误未必都会发生。例如，始终报警只会产生误报。无穷多个错误不能推出所有分类器都有同一个反例，也无法给出现实流量上的正错误率下界。应用于具体系统前，须证明系统能忠实表达这些实例，且策略需要区分这两类程序。受限语言、有限测试集和可撤销的权限需分别分析。

## 复现 Lean 验证

需要 Git 与 [Elan](https://lean-lang.org/install/manual/)。`lean-toolchain` 固定 Lean 4.37.1，`lake-manifest.json` 固定 mathlib v4.37.1 及传递依赖。首次构建需要联网。进入仓库根目录后执行

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v EDR PaperClaims
```

默认构建会运行 [PaperClaims.lean](PaperClaims.lean)。它独立写出主要定理的假设和结论，检查第 3.3 节的两个常零代码及待测程序的输出。也可用 `lake test` 单独检查。`Audit.lean` 检查 `EDR` 公开声明的传递公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。最后一条命令用 Lean 内核重放项目和测试模块。参见[自动验证工作流](.github/workflows/verify.yml)。

若使用已解压到仓库 `.local` 目录的便携版 Lean，可在当前 PowerShell 会话中先运行

```powershell
$env:Path = "$PWD\.local\lean-4.37.1-windows\bin;$env:Path"
```

## 重建论文 PDF

可选的 [排版程序](paper/render.py) 在 Windows 下使用 Python 3.10。五个版本用到宋体、微软雅黑、Yu Gothic、Malgun Gothic、Segoe UI、Times New Roman、Consolas 和 Matplotlib 自带的 STIX 数学字体。Lean 验证不依赖 Python。

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r paper/requirements.txt
.\.venv\Scripts\python.exe paper/render.py
```

以上命令重建五份 PDF。在虚拟环境里用 `python paper/render.py zh` 可以只生成中文版。可选语言代码为 `zh`、`ja`、`en`、`ko`、`ru`。主要文献、mathlib 源码链接及形式化声明索引见[论文第 7 节](paper/EDR.md)。

在相同字体和依赖环境下运行 `.\.venv\Scripts\python.exe paper/render.py --check`，可逐字节核对仓库中的 PDF，不覆盖文件。`python -m unittest discover -s paper -v` 只需 Python 标准库，可在各平台检查五种语言的公式、声明索引、命令、链接与表格。
