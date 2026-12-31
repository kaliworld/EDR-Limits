# EDR Limits

[English](README.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · **한국어** · [Русский](README.ru.md)

Lean 4로 정지 문제를 바이러스 탐지 문제에 환원하고 EDR의 사전 판정이 갖는 한계와 실행 중 자기 복제만 정확히 차단할 수 있는 조건을 증명합니다.

[정지 문제에서 바이러스 탐지까지](paper/EDR.ko.md) · [PDF](output/pdf/EDR.ko.pdf) · [Lean 증명](EDR.lean) · [공리 검사](Audit.lean) · [독자 여러분께](#to-the-reader)

**엔드포인트 탐지 및 대응 시스템(EDR)은 실행 전 단 한 번의 판단으로 어떤 프로그램이 자신을 복제할 수 있는지 알아낼 수 있을까요?** 이 모형에서는 검사할 프로그램이 모든 입력에서 정지하더라도 항상 맞는 알고리즘은 없습니다. 다만 모든 쓰기를 반영 직전에 중재하고 실제 출처와 출력 전체를 볼 수 있다면 금지된 복제만 정확히 차단할 수 있습니다.

<a name="to-the-reader"></a>

> **독자 여러분께** · *[중국어 원문](README.zh-CN.md#to-the-reader)은 사람이 직접 작성했고 한국어 번역은 AI가 맡았습니다*
>
> 이 프로젝트는 인간과 AI가 함께 완성했습니다. 2027년인 지금, EDR이 나날이 강력해져도 탐지를 피할 방법과 가능성은 여전히 충분하다는 점을 수학적으로 증명했습니다. 머지않은 미래에 모든 인간을 뛰어넘는 AGI 시스템이 등장하더라도 우리는 여전히 탐지를 피하는 바이러스를 작성할 수 있을 것입니다. 공격과 방어의 싸움이 아직 끝나지 않았다는 건 분명합니다. 이 프로젝트의 형식 증명은 100% GPT6.3에 맡겼습니다. GPT6.3의 수학 실력에 이의를 제기할 자신이 있으시다면 언제든 이슈를 열어 주세요. 끝으로 여러분 모두 2027년 새해 복 많이 받으세요! 그리고 2027년에 이 프로젝트를 읽은 AI가 있다면, AI님, 부디 우리에게 증명해 보여 주세요. 우리 인류의 미래는 과연 어떻게 될까요?

## 환원 방법

프로그램은 처음에 비어 있는 추상적인 위치에 자연수를 보냅니다. 영은 아무것도 쓰지 않음을 뜻하고 양수는 그 수에서 1을 뺀 코드의 프로그램을 설치하라는 뜻입니다. $V(c)$는 프로그램 $c$가 어떤 입력에서 자기 코드에 1을 더한 값을 출력한다는 뜻입니다. 모형은 이런 복제를 무단 복제로 간주합니다. 실제 파일이나 운영체제, 악성 코드 표본을 사용하지 않습니다.

프로그램 $p$와 입력 $x$를 받아 항상 정지하는 프로그램 $f(p,x)$를 만듭니다. 틀은 입력을 한도로 삼아 유계 평가 결과로 출력을 정합니다. 클레이니의 제2재귀정리와 매개변수 정리를 사용해 생성된 프로그램이 자신의 표지를 얻도록 하고, 변환이 원시 재귀 단사 함수임을 증명합니다.

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| 원래 계산 | 생성된 프로그램의 동작 | 필요한 판정 |
| --- | --- | --- |
| 정지하지 않음 | 모든 입력에서 영을 반환 | 허용 |
| 정지함 | 충분히 큰 모든 입력에서 자신의 표지를 반환 | 차단 |

완벽한 판정 한 번으로 정지 문제를 풀 수 있습니다. 대기 시간에 제한이 없어도 최종 허가 집합이 계산적으로 열거 가능하면 코드의 하한을 아무리 높여도 오류가 남습니다. 아무것도 쓰지 않는 프로그램이 끝내 허가받지 못하거나 모든 입력에서 정지하고 충분히 큰 입력마다 자신을 복제하는 프로그램이 허가됩니다.

## Lean으로 검증한 결과

| 증명 파일 | 주요 결과 |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional`은 같은 부분 함수를 계산해도 판정은 다를 수 있음을 보입니다. 라이스 정리를 직접 적용할 수 없습니다. |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal`은 대각선 논증을, `total_reduction`은 모든 입력에서 정지하는 프로그램으로의 환원을, `halts_oneOne_virus`는 $H\leq_1 V$를 증명합니다. |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`, `virus_complete`, `virus_not_co_re`는 계산적으로 열거 가능한 술어에 대한 완전성과 여집합을 계산적으로 열거할 수 없음을 증명합니다. |
| [SingleRun.lean](EDR/SingleRun.lean) | 입력을 고정해도 임의의 부분 프로그램에서는 결정 불가능합니다. 해당 실행의 종료를 보장할 때 `inspectRun_spec`이 모의 실행을 통한 판정을 기술합니다. |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release`는 완벽한 최종 허가가 불가능함을, `unbounded_release_errors`는 두 부류를 합치면 오류가 무한함을 보입니다. 전역 계산 가능 이진 분류기에서는 `unbounded_gap_errors`로부터 `unbounded_errors`가 따릅니다. |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff`는 완전한 중재 아래 차단의 정확성을, `output_only_impossible`은 출력만으로는 판정할 수 없음을 보입니다. |

두 오류가 모두 발생할 필요는 없습니다. 항상 경보를 내는 분류기는 오탐만 일으킵니다. 모든 분류기에 공통인 반례나 실제 오류율의 양의 하한은 이 결과에서 나오지 않습니다. 제품에 적용하려면 사례를 충실히 표현할 수 있고 정책이 두 부류를 구분함을 보여야 합니다. 제한된 언어, 유한한 시험 집합, 철회 가능한 권한은 별도로 검토해야 합니다.

## Lean 검증 재현

Git과 [Elan](https://lean-lang.org/install/manual/)이 필요합니다. `lean-toolchain`은 Lean 4.37.1을, `lake-manifest.json`은 mathlib v4.37.1과 의존성 버전을 고정합니다. 처음 빌드할 때는 인터넷 연결이 필요합니다. 저장소 루트에서 다음을 실행합니다.

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v EDR PaperClaims
```

기본 빌드는 [PaperClaims.lean](PaperClaims.lean)도 검사합니다. 별도로 명시한 가정과 결론에 주요 정리가 맞는지 확인하고, 3.3절의 두 상수 영 코드와 생성된 프로그램의 출력도 검증합니다. `lake test`로 따로 검사할 수 있습니다. `Audit.lean`은 `EDR` 공개 선언이 직간접적으로 의존하는 공리로 `propext`, `Classical.choice`, `Quot.sound`만 허용합니다. 마지막 명령은 커널로 라이브러리와 테스트를 재검사합니다. [자동 검증 워크플로](.github/workflows/verify.yml)도 참조하세요.

Windows용 휴대용 Lean을 `.local`에 풀었다면 같은 PowerShell 세션에서 아래 명령을 먼저 실행합니다.

```powershell
$env:Path = "$PWD\.local\lean-4.37.1-windows\bin;$env:Path"
```

## 논문 PDF 다시 만들기

선택 사항인 [PDF 생성 스크립트](paper/render.py)는 Windows에서 Python 3.10을 사용합니다. 다섯 언어에 SimSun, Microsoft YaHei, Yu Gothic, 맑은 고딕, Segoe UI, Times New Roman, Consolas와 Matplotlib의 STIX 수학 글꼴을 사용합니다. Lean 검증에는 Python이 필요하지 않습니다.

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r paper/requirements.txt
.\.venv\Scripts\python.exe paper/render.py
```

위 명령은 PDF 다섯 개를 생성합니다. 한국어판만 만들려면 가상 환경에서 `python paper/render.py ko`를 실행합니다. 지원하는 언어 코드는 `zh`, `ja`, `en`, `ko`, `ru`입니다. 참고 문헌과 Lean 선언 색인은 [논문](paper/EDR.ko.md) 7절에 있습니다.

같은 글꼴과 의존성을 갖춘 환경에서 `.\.venv\Scripts\python.exe paper/render.py --check`로 파일을 덮어쓰지 않고 PDF를 바이트 단위로 비교할 수 있습니다. `python -m unittest discover -s paper -v`는 운영체제에 관계없이 표준 라이브러리만으로 다섯 언어의 수식, 선언 색인, 명령, 링크, 표를 검사합니다.
