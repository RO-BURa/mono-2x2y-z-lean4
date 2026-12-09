# 2x + 2y = z: 단색 해 최솟값의 정확한 점근값 n²/616

**Theorem.** Let M(n) be the minimum, over all 2-colourings of {1,…,n}, of the number of monochromatic
ordered solutions (x, y, z) ∈ [n]³ of 2x + 2y = z. Then

    M(n) = n²/616 + O(n).

If only unordered solutions {x ≤ y} are counted (the convention of the table of De Loera et al.), the value is n²/1232 + O(n).

**Lean 4 + Mathlib로 전부 형식 검증했다** (`lean/`, 정리 `L221.mono_2x2y_z`). 오차 상수까지 명시돼 있다.

    n²/616 − 7(n+1) ≤ M(n) ≤ n²/616 + 12(n+1)      (모든 n)

비순서 해 {x ≤ y}로 세는 경우도 따로 증명했다(`L221.mono_2x2y_z_unordered`).

    n²/1232 − 4(n+1) ≤ M'(n) ≤ n²/1232 + 7(n+1)    (모든 n)

최종 명제는 자연수와 Finset만으로 쓰여 있고, 표준 공리 세 개(propext, Classical.choice, Quot.sound)만 쓴다. sorry도 `native_decide`도 없다.

**Optimal colouring.** Write R = −1 and B = +1.
- Even x: R on [1, 8n/77), B on [8n/77, 38n/77), R on [38n/77, n].
- Odd x: R below 10n/77, B from 10n/77 on. Odd x > n/2 can be any colour, because they are in no solution.

## 기존 결과와의 관계 (2026-12-09 검색 기준)
- **De Loera, Ventura, Wang, Wesley** (arXiv:2410.21651):
  - ax + ay = z에 대해 상한 n²/(2a⁴) + O(n)을 줬다. a = 2이면 n²/32이다. 저자들도 tight하지 않다고 썼다.
  - n ≤ 100에서 정수계획으로 구한 최적값을 표로 냈다. 2x + 2y = z의 값은 n = 34, 50, 75, 100에서 1, 2, 4, 7이다.
  - 본문에는 (x, y, z)와 (y, x, z)를 따로 센다고 쓰여 있지만, 표의 값은 비순서 개수 {x ≤ y}와 맞는다. 우리가 정수계획으로 다시 풀어 보니 비순서 최솟값은 1, 2, 4, 7이고, 순서 최솟값은 1, 2, 6, 11이었다(`ilp_small.py`, `logs/ilp_small.txt`).
  - 우리 색칠은 이 네 n에서 두 방식 모두 정확한 최솟값을 낸다(`logs/compare_deloera.txt`, `logs/ilp_small.txt`).
- **Costello–Elvin** (arXiv:2103.03350): ax + ay = cz 꼴에 대해 Ω(n²) 하한을 보였다. 상수는 없다.
- 2x + 2y = z의 정확한 상수를 준 문헌은 찾지 못했다.

## 증명 구조

### 1. 환원 (정확함, 오차가 색칠과 무관한 O(n))
z = 2(x+y)는 항상 짝수다. 짝수/홀수 류마다 ±1 계단함수 g₀ (짝수, [0,1] 위)와 g₁ (홀수, [0,1/2] 위)을 둔다.

[f_x = f_y = f_z] = ¼(1 + f_x f_y + f_x f_z + f_y f_z)를 모든 해에 대해 더하면 다음을 얻는다.

    #mono = (n²/4)·F(g) + O(n)
    F(g) = 1/8 + ¼[ A(G,G) + 2B(G,g₀) ]
    G = g₀ + g₁  (s ∈ [0,1/2] 위)
    A(U,V) = ∬_{s+t≤1/2} U(s)V(t)
    B(U,v) = ∬_{t≥2s} U(s)v(t)

오차가 O(n)인 이유: 각 해 (x,y)는 한 변이 2/n인 칸 하나에 대응하고, 영역 경계에 걸치는 칸은 O(n)개뿐이다.
이 공식은 일반 도구 `mono3.py`(EqC)의 F와 정확히 일치한다(`test_expansion.py`가 확인).
이 환원도 Lean으로 증명했다. 오차는 14⌈n/2⌉ 이하다(아래 4단계).

g*가 위 색칠일 때 F(g*) = 1/154이다. 따라서 **모든 ±1 함수 g에서 F(g) ≥ 1/154**임을 보이면 끝난다.

### 2. 최적해 주변 전개 (정확한 항등식)
σ = {g ≠ g*}, u = g*·1_σ, U = (u₀+u₁)|[0,1/2]라 하면 다음이 성립한다.

    F(g) − 1/154 = ∫_σ h + Q(u)
    Q(u) = A(U,U) + 2B(U,u₀)

- h는 1차 변분이고 조각별 선형이다. 정의는 `hfun.py`에 있다.
- h ≥ 0이다. 0이 되는 곳은 g₀의 8/77, 38/77과 g₁의 10/77, 1/2뿐이다.
- 그 근처 기울기는 각각 5, 5, 4, 4다.
- 이 항등식은 무작위 색칠 6개에서 유리수 연산으로 정확히 확인했다(`logs/test_expansion.txt`).

### 3. 국소 보조정리: |σ| ≤ r = 20/693이면 F(g) ≥ 1/154 (`local_lemma.py`)
**구역.** 0점 네 곳에 구역 Z_a, Z_b, Z_c, Z_d를 잡는다.
- Z_a = 8/77 ± 8/231
- Z_b = 10/77 ± 12/231
- Z_c = [38/77 − 10/231, 38/77 + 34/231]
- Z_d = [1/2 − 12/231, 1/2]

**확인하는 사항 (모두 정확한 유리수 연산).**
1. 구역 밖에서는 h ≥ h_far = 40/231이다.
2. 구역 안에서는 h(β ± y) ≥ κ·y이고, κ = 5, 4, 20/17, 4다. 그러면 bathtub 원리로 ∫_{σ∩Z_β} h ≥ (κ/2)·U_β²이다. 여기서 U_β = ∫_{Z_β} u = ±(m_L − m_R)이다.
3. 모든 구역×구역 블록에서 커널이 상수다. 그래서 Q(u_N) = (U_a+U_b)² + 2(U_a+U_b)U_c가 된다.
4. 행렬 M = [[κa/2+1, 1, 1], [1, κb/2+1, 1], [1, 1, κc/2]]은 양의 정부호다. 주소행렬식은 3.5, 9.5, 1.088이다.
5. 커널 값이 {0,1}이므로 |Q(u) − Q(u_N)| ≤ 6 m_N m_F + 3 m_F²이다.

**결론.**

    E ≥ UᵀMU + m_F(h_far − 6|σ|) ≥ 0     (|σ| ≤ h_far/6 = 20/693일 때)

### 4. 먼 영역: |σ| ≥ r이고 |Ω| − |σ| ≥ r (`sdpD.py`, `verifyD.py`)
- 44셀 정렬 격자 위에서 기존 SDP 완화를 쓴다. 절단 셀쌍에는 B1/B3 부등식을 쓰고, 삼각부등식을 더한다.
- 여기에 거리 제약 ⟨wwᵀ, X⟩ ≤ (3/2 − 2r)²를 추가한다. w_i = (셀 길이)·g*_i이다.
- ±1 색칠에서는 wᵀn = |Ω| − 2|σ|이다. 따라서 이 제약은 정확히 "g*와 −g* 둘 다에서 거리가 r 이상"이라는 뜻이다.
- 쌍대 인증서를 정확한 유리수로 검증했다. 결과는 **F ≥ 0.0067561 > 1/154**로, 여유가 2.6·10⁻⁴이다(`logs/verifyD.txt`).
- 양의 정부호성은 두 가지 방법으로 증명한다.
  - float Cholesky와 Higham 오차한계
  - 정수 잔차와 Gershgorin

### 5. 결론
- F(−g) = F(g)이다. 그래서 −g가 g*에 가까운 경우도 3번이 처리한다.
- 3번과 4번을 합치면 모든 ±1 색칠에서 F ≥ 1/154이다.
- 따라서 M(n) ≥ n²/616 − O(n)이다.
- 위 색칠이 M(n) ≤ n²/616 + O(n)를 준다. 큰 n에서 정확히 세어 보면 #mono − n²/616 ≈ −0.052n이다(`logs/count_upper.txt`).
- 이 모든 단계를 Lean이 확인한 결과가 `L221.mono_2x2y_z`다(1~4단계, 아래).

## Lean 형식 검증 — 1단계: 계산 부분 (`lean/`)
Lean 4 (v4.37.0-rc2)와 Mathlib으로 만든 프로젝트다.

**Lean이 확인한 정리** (`Far221.far_bound_kernel`):

    ∀ x ∈ ℚ⁸⁸, (∀ i, |x_i| ≤ 1) → (Σ w_i x_i)² ≤ B → 1/154 ≤ 1/8 + C + Σ_ij Q_ij x_i x_j

- Q, C, w, B는 `lean/Far221/Data.lean`에 들어 있는 명시적 유리수 데이터다.
  - `export_lean.py`가 `certificates/certD_2_2_1_far_small.json`(삼각부등식 824개로 줄인 인증서)에서 만든다.
  - 조립 방식은 `verifyD.py`와 같다. 다만 숫자를 작게 하려고 승수를 2⁻³² 단위로 맞추고, bathtub 상수 γ를 2⁻³⁰ 단위로 올림했다. 둘 다 부등식을 약하게만 만들므로 타당성은 그대로다.
  - 다시 생성하면 같은 파일이 나온다.
- **모든 수치 검사는 `decide +kernel`, 즉 Lean 커널만으로 확인한다.**
  - `#print axioms`의 결과는 Lean 표준 공리 `propext, Classical.choice, Quot.sound`뿐이다(`lean/logs/axioms.txt`).
  - sorry도 `native_decide`도 없다.
- 빌드 방법: `cd lean && lake exe cache get && lake build`. CPU 2개 기준으로 약 7분, 메모리는 최대 3GB다(`lean/logs/build_kernel.txt`).
- `Far221/Main.lean`은 같은 정리를 `native_decide`로 확인하는 빠른 버전이다(약 40초). 이 버전은 컴파일러도 믿어야 한다.

**파일 구성**
- `Core.lean`: 일반 보조정리.
  - 이차형식의 선형성
  - 대각지배 ⇒ xᵀRx ≥ 0
  - 삼각부등식 s₁ab + s₂bc + s₃ac ≥ −1
  - 핵심 정리 `core`
- `Kernel.lean`: 커널 계산을 빠르게 하는 재정식화(행별 삼각 목록, 정수 내적)와, 그것이 원래 정의와 같다는 증명.
- `KernelRows.lean`: 88개 행마다 대각지배를 커널로 검사한다.
- `KernelFinal.lean`: 최종 정리.

## Lean 형식 검증 — 2단계: 국소 보조정리 (`lean/Far221/Local*.lean`)
F를 Mathlib의 르베그 적분으로 직접 정의했다.

    F(g₀, g₁) = 1/8 + ¼ [ A(G,G) + 2B(G,g₀) ],  G = g₀ + g₁
    A(U,V) = ∬_{[0,½]²} 1[s+t ≤ ½] U(s)V(t),   B(U,v) = ∬_{[0,½]×[0,1]} 1[2s < t] U(s)v(t)

**Lean이 확인한 정리**
- `L221.F_opt`: 최적 색칠에서 F(g*) = 1/154.
- `L221.local_bound`: 임의의 가측집합 σ₀ ⊆ [0,1], σ₁ ⊆ [0,½]에 대해, vol(σ₀) + vol(σ₁) ≤ 20/693이면, g*를 σ₀(짝수), σ₁(홀수)에서 뒤집은 색칠의 F는 1/154 이상이다.
- 두 정리 모두 표준 공리 세 개만 쓰고, sorry가 없다(`lean/logs/axioms.txt`).

**파일 구성**
- `LocalDefs.lean`: F의 정의, 쌍선형성, 대칭성, 푸비니 정리로 반복적분 변환.
- `LocalCalc.lean`: 계단함수 적분의 닫힌 식(Φ, φ, ψ).
- `LocalExp.lean`: 정확한 전개식 F(g) = F(g*) + ∫_{σ₀} h₀ + ∫_{σ₁} h₁ + Q(u).
- `LocalBounds.lean`: h₀(12조각)와 h₁(7조각)의 구간별 공식, 그리고 필요한 하한.
- `LocalTools.lean`: bathtub 부등식, 블록 계산, L¹ 상한.
- `LocalQuad.lean`: 구역 분해와, 구역 안 2차항의 정확한 값 (U_a+U_b)² + 2(U_a+U_b)U_c.
- `LocalMain.lean`: 국소 보조정리 F(g) ≥ F(g*).
- `LocalValue.lean`: F(g*) = 1/154와 최종 형태 `local_bound`.

## Lean 형식 검증 — 연결부 (`lean/Far221/RealCore.lean`, `lean/Far221/Glue.lean`)
1단계와 2단계를 정리 하나로 묶었다.

**Lean이 확인한 정리** (`L221.main_conditional`):

    CellIneq → (모든 가측 ±1 색칠 g₀, g₁에 대해) F(g₀, g₁) ≥ 1/154

- `CellIneq`는 셀 부등식이다. 모든 색칠에서 F(g) ≥ 1/8 + C + xᵀQx가 성립한다는 명제다. 여기서 x는 88개 셀 평균(`L221.xm`)이고, Q와 C는 1단계에서 쓴 바로 그 데이터다. 이 정리에서 남은 가정은 이것 하나다.
- 뒤집힌 부분의 측도를 d = vol(σ₀) + vol(σ₁)이라 하면, 증명은 세 갈래로 나뉜다.
  - d ≤ 20/693: 국소 보조정리(`local_bound`)를 쓴다.
  - d ≥ 3/2 − 20/693: −g에 국소 보조정리를 쓴다. F(−g) = F(g)이다(`F_neg`).
  - 그 사이: 먼 영역 인증서(`far_bound_real`)와 셀 부등식을 쓴다. 인증서가 요구하는 거리 조건 (wᵀx)² ≤ B는 항등식 wᵀx = ∫g*·g = 3/2 − 2d(`lin_identity`)에서 나온다.
- `RealCore.lean`은 1단계의 유리수 정리를 실수 x에 대한 정리 `far_bound_real`로 옮긴다.
- `Glue.lean`은 격자 데이터와 g*의 부호가 인증서의 w와 맞는지 `decide +kernel`로 확인한다.
- 표준 공리 세 개만 쓰고 sorry가 없다(`lean/logs/axioms.txt`).

## Lean 형식 검증 — 3단계: 셀 부등식 (`lean/Far221/Cell*.lean`)
연결부에 남아 있던 가정 `CellIneq`를 Lean으로 증명했다(`L221.cell_ineq`). 그래서 연속 문제는 이제 가정 없이 닫힌다.

**Lean이 확인한 정리**

    L221.main_theorem : Col g₀ g₁ → 1/154 ≤ F g₀ g₁      (모든 가측 ±1 색칠)
    L221.main_sharp   : F g*₀ g*₁ = 1/154                (최적 색칠에서 등호)

- 표준 공리 세 개(propext, Classical.choice, Quot.sound)만 쓰고 sorry가 없다(`lean/logs/axioms.txt`).
- `native_decide`는 쓰지 않는다. 계산은 모두 `decide +kernel`로 커널이 직접 확인한다.

증명은 셀 쌍마다 하한을 세우고 그것을 더하는 방식이다.

| 파일 | 내용 |
|---|---|
| `CellTools.lean` | 1차원 도구. 기울어진 절단 함수 φ에 대한 날카로운 욕조 부등식 \|∫(u−x)φ\| ≤ γℓ(1−x²), 그리고 γ를 유리수로 정확히 검사하는 `checkV` |
| `CellData.lean` | 인증서의 절단 셀 쌍 156개 데이터(정규화된 승수 ρ, μ, κ와 γ). `export_cells.py`가 만든다 |
| `CellCoef.lean` | 셀 쌍별 계수(면적은 닫힌 식으로 계산)와 조립 행렬 |
| `CellCheck.lean` | 커널 검사 두 가지. 모든 절단 쌍의 데이터가 타당하다(γ 검사 포함). 그리고 계수를 조립하면 인증서의 Q, C와 정확히 같다. 약 8분 걸린다 |
| `CellPair.lean`, `CellFacts.lean` | 셀 쌍 하나의 해석. 분해, 섬유 함수, B1과 교차항 부등식, 완전 쌍과 빈 쌍의 정확한 값 |
| `CellAlg.lean` | B1/B3 부등식의 대수(AM-GM 문턱값 포함) |
| `CellBound.lean` | 절단 쌍 하나의 하한(`pair_xy`, `pair_xz`) |
| `CellMain.lean`, `CellSum.lean`, `CellFinal.lean` | F를 셀 쌍으로 분해하고 하한을 더해 1/8 + C + xᵀQx와 맞춘다. 마지막에 `main_theorem`이 나온다 |

교차항은 인증서가 쓴 상수 W = max(k̄, 1−k̄)보다 강한 1/2로 증명했다. 증명에는 W ≥ 1/2만 필요하다.

## Lean 형식 검증 — 4단계: 이산 환원 (`lean/Far221/Disc*.lean`)
1번 절의 "#mono = (n²/4)·F(g) + O(n)"를 오차 상수까지 명시해서 Lean으로 증명했다. 이제 이산 정리 전체가 Lean 안에서 닫힌다.

**Lean이 확인한 정리** (`L221.mono_2x2y_z`):

    ∀ n, (∀ col, n²/616 − 7(n+1) ≤ monoTriples n col) ∧ (∃ col, monoTriples n col ≤ n²/616 + 12(n+1))

- `monoTriples n col`은 (x, y, z) ∈ [1, n]³ 중 2x + 2y = z이고 세 색이 같은 것의 개수다. Finset으로 직접 정의했고, 정의는 `lean/logs/axioms.txt`에도 찍혀 있다.
- 하한 `disc_lower`는 모든 색칠 col : ℕ → Bool에 대해 성립한다.
- 상한 `disc_upper`는 명시적 색칠 `colStar`로 얻는다. 짝수 x는 8n ≤ 77x ≤ 38n일 때 파랑, 홀수 x는 10n ≤ 77x일 때 파랑이다.
- 표준 공리 세 개만 쓰고 sorry가 없다(`lean/logs/axioms.txt`).

**증명 방법**
- 수 2j+1과 2j+2를 폭 h = 2/n인 칸 j 하나로 묶는다. 색칠 col에서 계단함수 g₀(짝수)와 g₁(홀수)을 만든다(`gst`). 이것은 ±1 값 가측 색칠이므로 `main_theorem`을 그대로 쓸 수 있다.
- [a=b=c] = (1 + ab + ac + bc)/4로 개수를 세 합으로 쪼갠다(`monoPairs_split`).
- 각 합을 칸 쌍 (i, j)별로 묶고, 칸 쌍마다 이산 합과 (n²/4)×(적분)을 비교한다.
  - 영역 안에 완전히 들어간 칸 쌍과 완전히 밖인 칸 쌍에서는 둘이 정확히 같다.
  - 경계에 걸친 칸 쌍에서는 차이가 8(A항) 또는 4(B항) 이하다. 그런 쌍은 i마다 많아야 2개(A), 3개(B)다.
- 그래서 정확한 항등식 `disc_identity`가 나온다. #mono = (n²/4)·F(g) − (오차항)이고, |오차항| ≤ 14⌈n/2⌉이다.
- 하한은 F(g) ≥ 1/154(`main_theorem`)에서 바로 나온다.
- 상한에는 두 가지를 쓴다.
  - F는 L¹에서 립시츠다(`F_lip`): |F(g) − F(h)| ≤ (3/2)‖g₀−h₀‖_{L¹[0,1]} + ‖g₁−h₁‖_{L¹[0,½]}.
  - colStar의 계단함수는 g*와 경계점 근처 폭 O(1/n)에서만 다르다. 그래서 F(colStar) ≤ 1/154 + 20/n이다.

| 파일 | 내용 |
|---|---|
| `Disc.lean` | `monoTriples` 정의, 순서쌍 개수로 바꾸기, 부호 분해 |
| `DiscStep.lean` | 칸, 계단함수 `gst`, gst가 ±1 가측 색칠이라는 증명 |
| `DiscPair.lean` | 칸 쌍의 A, B 값(완전 쌍, 빈 쌍, 경계 쌍), F(gst)를 칸 쌍 합으로 쓰기 |
| `DiscSum.lean` | 이산 합을 칸 쌍으로 재배열, 칸 쌍별 오차, 경계 쌍 개수 세기 |
| `DiscMain.lean` | 정확한 항등식 `disc_identity`와 하한 `disc_lower` |
| `DiscUpper.lean` | F의 L¹ 립시츠성, `colStar`, 상한 `disc_upper`, 최종 정리 `mono_2x2y_z` |
| `DiscUnord.lean` | 비순서 개수. 2·#{x ≤ y} = #순서 + #{x = y}이고 #{x = y} ≤ n이다. 정리 `mono_2x2y_z_unordered` |

`check_colstar.py`는 colStar의 실제 개수를 세어 두 한계 사이에 있는지 확인한다(`logs/check_colstar.txt`). 실제 값은 n²/616 − 0.05n 근처다.

## 관련 관찰 (추측): ax + ay = z 족
같은 계산을 ax + ay = z (a = 1, 2, 3, …)에 해 보면, 최적으로 보이는 블록 색칠의 값이 모두 한 식으로 나온다.

    lim M_a(n)/n² = 1 / (a³ · D(a)),   D(a) = 8a³ + 4a² − 2a + 1     (순서 해)

- 색칠: a의 배수는 [4a/D, (8a²+4a−2)/D) 구간에서만 파랑이고, 배수가 아닌 수는 (4a+2)/D 이상에서 파랑이다(위치는 n에 대한 비율).
- a = 1이면 D = 11이고 x + y = z, 즉 슈어 삼중쌍이다. 순서 해 n²/11(비순서 n²/22)과 경계 4/11, 10/11은 알려진 정리(Robertson–Zeilberger, Schoen, Datskovsky)와 정확히 같다.
- a = 2이면 D = 77이고, 이 패키지의 정리다.
- a = 3, 4, 5, …이면 D = 247, 569, 1091, …이다. 예를 들어 3x + 3y = z는 n²/6669이다(De Loera 외의 상한은 n²/162).
- 확인한 것
  - a = 2…8에서 이 색칠의 값이 정확히 1/(a³D)이고, 세 경계점을 조금씩 움직이면 값이 커진다(`family_check.py`, 정확한 유리수 연산).
  - 경계점을 수치 최적화하면 같은 값으로 수렴한다(`family_opt.py`).
  - 큰 n에서 정확히 세어 보면 #mono − n²/(a³D)가 O(n)이다(`family_count.py`, a = 1…5).
- 하한은 a = 1(알려진 정리)과 a = 2(이 패키지)에서만 증명돼 있다. a ≥ 3은 추측이다.

## 왜 SDP만으로는 안 되는가 (참고)
SDP 완화만 쓰면 1/154보다 약 10⁻⁸ 모자란다. 이 차이는 수치 오차가 아니다.

- 최적 색칠의 경계점을 δ만큼 움직이면 실제 F는 2차(δ²)로만 늘어난다.
- 그런데 셀 내부 편차를 다루는 B3 부등식은 1차(δ) 손실을 낸다.
- 그래서 완화값은 1/154보다 엄밀히 작다.

이 문제를 피하려고 Toledo의 δ₃ 증명과 같은 방식을 썼다. 최적해 근처(3번)는 해석적으로, 먼 곳(4번)은 SDP로 따로 처리한다.

## 실행 (Python 3, numpy; 인증서 생성에만 cvxpy + clarabel 필요)
```
python3 test_expansion.py              # 환원 공식과 전개 항등식 (정확)
python3 local_lemma.py                 # 국소 보조정리 상수 (정확)
python3 verifyD.py certificates/certD_2_2_1_far_r20-693.json   # 먼 영역 (정확, 몇 초)
python3 test_relaxation_validity.py certificates/certD_2_2_1_far_r20-693.json 4 12   # 완화 부등식 스트레스 테스트
python3 count_upper.py 1540 3080 6160  # 상한 색칠 정확히 세기
python3 check_colstar.py               # Lean 상한에 쓴 colStar를 세어 Lean 한계와 비교
python3 family_check.py                # ax+ay=z 족: 추측 색칠의 정확한 값과 국소 최적성 (a = 2…8)
python3 family_opt.py 2 3 4 5          # ax+ay=z 족: 경계점 수치 최적화
python3 family_count.py                # ax+ay=z 족: 추측 색칠을 정확히 세기
python3 compare_deloera.py             # De Loera 외 표와 비교
python3 ilp_small.py 34 50 75 100      # 작은 n의 정확한 최솟값 (정수계획, scipy HiGHS)
python3 sdpD.py 2 2 1 "bp:24:8/77,10/77,38/77:4/77:1/77" 20/693 "-1,1,-1;8/77,38/77|-1,1;10/77" 1   # 인증서 재생성
python3 export_lean.py certificates/certD_2_2_1_far_small.json lean/Far221/Data.lean   # Lean 데이터 생성
python3 test_validity_leanassembly.py  # Lean에 넘긴 조립에 대한 스트레스 테스트
python3 export_cells.py certificates/certD_2_2_1_far_small.json lean/Far221/CellData.lean   # 셀 부등식 데이터 생성
python3 sparse_check.py certificates/certD_2_2_1_far_small.json   # 셀 쌍별 조립이 Q, C와 같은지 Python으로 확인
cd lean && lake exe cache get && lake build   # Lean 형식 검증 (CPU 2개 기준 약 15분)
```

## 주의
- 이 증명은 컴퓨터 보조 증명이다. 이산 정리 전체(`mono_2x2y_z`)를 처음부터 끝까지 Lean이 확인했다.
- 믿어야 하는 것은 세 가지다.
  - Lean 커널
  - Mathlib (르베그 적분 등은 중간 단계에만 쓰이고, 최종 명제에는 나오지 않는다)
  - 최종 명제가 문제를 바르게 옮겼다는 것. `monoTriples`의 정의(`lean/Far221/Disc.lean`, `lean/logs/axioms.txt`)를 보면 된다.
- `Far221/Main.lean`은 1단계를 `native_decide`로 빠르게 확인하는 별도 버전이다. 최종 정리들은 이 파일에 의존하지 않는다(`#print axioms`에 `Lean.ofReduceBool`이 없다).
- 독립 검토를 권한다.
- 새 결과인지는 위 검색에 근거한다.
