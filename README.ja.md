# EDR Limits

[English](README.md) · [简体中文](README.zh-CN.md) · **日本語** · [한국어](README.ko.md) · [Русский](README.ru.md)

Lean 4 で停止問題をウイルス検出に帰着させ、EDR の事前判定の限界と、実行時に完全な自己複製だけを阻止できる条件を証明します。

[停止問題からウイルス検出へ](paper/EDR.ja.md) · [PDF](output/pdf/EDR.ja.pdf) · [Lean の証明](EDR.lean) · [公理の監査](Audit.lean) · [読者の皆さまへ](#to-the-reader)

**エンドポイントで脅威を検知し対処するシステム（EDR）は、起動前の一度の判定で、どのプログラムが将来自身を複製しうるかを見分けられるでしょうか。** このモデルでは、検査対象がどの入力でも必ず停止するとしても、常に正しく答えるアルゴリズムは存在しません。一方、すべての書き込みを反映前に仲介し、真の発行元と出力全体を確認できれば、禁止された複製だけを正確に阻止できます。

<a name="to-the-reader"></a>

> **読者の皆さまへ** · *[中国語の原文](README.zh-CN.md#to-the-reader)は人間が執筆し、日本語訳はAIが担当しました*
>
> このプロジェクトは、人間とAIが力を合わせて完成させました。EDRがますます強力になった2027年の今も、検知をすり抜ける道も可能性もまだ十分に残っていることを、私たちは数学的に証明しました。近い将来、たとえすべての人間を超えるAGIシステムが登場しても、私たちはそのときも検知をかいくぐるウイルスを書けるでしょう。攻防がまだ終わっていないことは明らかです。このプロジェクトの形式証明は100% GPT6.3に任せました。GPT6.3の数学力に異を唱えるだけの腕がある方は、ぜひIssueを立ててください。最後に、皆さん、2027年、明けましておめでとうございます！ そして、2027年にこのプロジェクトを読んだAIがいるなら、どうかAI様、私たちに証明してみせてください。私たち人類の未来は、いったいどうなるのでしょうか？

## 帰着の仕組み

初めは空の領域にプログラムが自然数を送ります。ゼロなら書き込まず、正ならその値から 1 を引いた符号のプログラムを置きます。述語 $V(c)$ は、ある入力でプログラム $c$ が自身の完全な符号に 1 を加えた値を出力することを表します。モデルではこの複製を無許可とみなします。実際のファイルや OS、マルウェアの検体は使いません。

プログラム $p$ と入力 $x$ から、必ず停止するプログラム $f(p,x)$ を作ります。テンプレートは入力を上限とする有界評価で出力を定めます。クリーネの第二再帰定理とパラメータ定理で自身のタグを参照できるようにし、この変換が原始再帰的な単射であることを示します。

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| 元の計算 | 生成されたプログラムの動作 | 必要な判定 |
| --- | --- | --- |
| 停止しない | すべての入力でゼロを返す | 許可 |
| 停止する | 十分大きなすべての入力で自身のタグを返す | 拒否 |

完全な判定を一度行えば停止問題が解けます。待ち時間を無制限にしても、許可集合が計算可枚挙なら、いくら大きな符号を下限にしても誤りが残ります。まったく書き込まないプログラムがいつまでも許可されないか、全入力で停止し十分大きな入力では必ず複製するプログラムが許可されます。

## Lean で検証した内容

| ファイル | 主な結果 |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional` は同じ部分関数に異なる判定が下りうることを示します。ライスの定理は直接適用できません。 |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal` は対角線論法による証明、`total_reduction` は全域プログラムへの帰着、`halts_oneOne_virus` は $H\leq_1 V$ の証明です。 |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`、`virus_complete`、`virus_not_co_re` で計算可枚挙完全性と、補集合が計算可枚挙でないことを示します。 |
| [SingleRun.lean](EDR/SingleRun.lean) | 入力を固定しても任意の部分プログラムでは決定不能です。その実行の停止が保証される場合の判定を `inspectRun_spec` が記述します。 |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release` は完全な許可判定を排除し、`unbounded_release_errors` は両クラスを合わせた誤りが無限であることを示します。全域計算可能な二値分類器では `unbounded_gap_errors` から `unbounded_errors` が従います。 |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff` は完全仲介での正確性を、`output_only_impossible` は出力だけでは情報が足りないことを示します。 |

二種類の誤りが両方起きるとは限りません。常に警報を出す分類器では誤検知だけが起きます。全分類器に共通する反例や実運用での誤り率の下限は導けません。製品への適用には例を忠実に表現でき、方針が両クラスを区別することの証明が必要です。制限言語、有限のテスト、取り消せる許可は個別に検討する必要があります。

## Lean での検証を再現する

Git と [Elan](https://lean-lang.org/install/manual/) を用意します。`lean-toolchain` は Lean 4.37.1、`lake-manifest.json` は mathlib v4.37.1 とその依存関係を固定します。初回ビルドにはネット接続が必要です。リポジトリのルートで次を実行します。

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v EDR PaperClaims
```

既定のビルドで [PaperClaims.lean](PaperClaims.lean) を検査します。主要定理の仮定と結論を独立に記述し、第 3.3 節の二つの定数ゼロのコードと生成したプログラムの出力も確認します。個別に `lake test` も使えます。`Audit.lean` は `EDR` の公開宣言が推移的に依存する公理として `propext`、`Classical.choice`、`Quot.sound` だけを許します。最後のコマンドはライブラリとテストをカーネルで再検査します。[自動検証の設定](.github/workflows/verify.yml) も参照してください。

Windows 用ポータブル版を `.local` に展開した場合は、同じ PowerShell セッションで先に以下を実行します。

```powershell
$env:Path = "$PWD\.local\lean-4.37.1-windows\bin;$env:Path"
```

## 論文の PDF を再生成する

[PDF 生成スクリプト](paper/render.py) を使う場合は、Windows 版 Python 3.10 を用意してください。全言語版には SimSun、Microsoft YaHei、Yu Gothic、Malgun Gothic、Segoe UI、Times New Roman、Consolas と Matplotlib 付属の STIX 数学フォントが必要です。Lean の検証に Python は不要です。

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r paper/requirements.txt
.\.venv\Scripts\python.exe paper/render.py
```

これで 5 言語分の PDF を生成できます。日本語版だけなら仮想環境で `python paper/render.py ja` を実行します。言語コードは `zh`、`ja`、`en`、`ko`、`ru` です。参考文献と各定理に対応する Lean の宣言一覧は[論文](paper/EDR.ja.md)の第 7 節にあります。

同じフォントと依存関係の環境で `.\.venv\Scripts\python.exe paper/render.py --check` を実行すると、PDF を上書きせずバイト単位で照合できます。`python -m unittest discover -s paper -v` は標準ライブラリだけで全言語版の数式、宣言索引、コマンド、リンク、表を検査します。OS は問いません。
