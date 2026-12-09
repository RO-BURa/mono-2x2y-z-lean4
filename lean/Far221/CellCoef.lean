/-
  Far221.CellCoef — the per-cell-pair coefficients of the cell inequality (stage 3), computed on
  rationals from the grid and the exported cut data, and the kernel checks
  * every cut pair has valid data (multipliers in the simplex, W ≥ 1/2, bathtub constants verified),
  * the coefficients assemble exactly to the matrix Q and the constant C of the far-region certificate.
-/
import Far221.CellData

namespace L221

open Finset

/-! ## Geometry of cell pairs -/

/-- type 0 = xy (kernel 1[s+t ≤ 1/2]), types 1, 2 = xz, yz (kernel 1[2s < t]) -/
def cls (τ c d : ℕ) : ℕ :=
  if τ = 0 then
    (if Pq (c+1) + Pq (d+1) ≤ 1/2 then 1 else if 1/2 ≤ Pq c + Pq d then 0 else 2)
  else
    (if 2 * Pq (c+1) ≤ Pq d then 1 else if Pq (d+1) ≤ 2 * Pq c then 0 else 2)

def lenQ (c : ℕ) : ℚ := Pq (c+1) - Pq c
def fullQ (c d : ℕ) : ℚ := lenQ c * lenQ d
def posQ (z : ℚ) : ℚ := max z 0

/-- c-side fibre: φ₁(s) = max 0 (min H (α − β s)) on cell c -/
def alC (τ d : ℕ) : ℚ := if τ = 0 then 1/2 - Pq d else Pq (d+1)
def beC (τ : ℕ) : ℚ := if τ = 0 then 1 else 2
/-- d-side fibre (for types 1, 2 the complement ℓ_c − φ₂ of the increasing fibre) -/
def alD (τ c : ℕ) : ℚ := if τ = 0 then 1/2 - Pq c else Pq (c+1)
def beD (τ : ℕ) : ℚ := if τ = 0 then 1 else 1/2

def arQ (τ c d : ℕ) : ℚ :=
  (posQ (alC τ d - beC τ * Pq c) ^ 2 - posQ (alC τ d - beC τ * Pq (c+1)) ^ 2
    - (posQ (alC τ d - lenQ d - beC τ * Pq c) ^ 2 - posQ (alC τ d - lenQ d - beC τ * Pq (c+1)) ^ 2))
    / (2 * beC τ)

/-! ## Cut data -/

def defaultE : CutE := ⟨0, 0, 0, [], [], [], [], 0, 0, 0, 0, 0⟩

def cutData (τ c d : ℕ) : CutE :=
  match cutList.find? (fun e => e.1 == τ && e.2.1 == c && e.2.2.1 == d) with
  | some e => e.2.2.2
  | none => defaultE

def ths (j : ℕ) : ℚ := [1/100, 3/100, 1/10, 3/10, 1].getD j 1

def mu (l : List ℚ) (k : ℕ) : ℚ := l.getD k 0

/-- Σ_j μ_j θ_j / 2 and Σ_j μ_j / (2 θ_j) over the five thresholds -/
def Sth (l : List ℚ) : ℚ :=
  mu l 1 * ths 0 / 2 + mu l 2 * ths 1 / 2 + mu l 3 * ths 2 / 2 + mu l 4 * ths 3 / 2 + mu l 5 * ths 4 / 2
def Sinv (l : List ℚ) : ℚ :=
  mu l 1 / (2 * ths 0) + mu l 2 / (2 * ths 1) + mu l 3 / (2 * ths 2) + mu l 4 / (2 * ths 3)
    + mu l 5 / (2 * ths 4)

def muOK (l : List ℚ) : Bool :=
  decide (0 ≤ mu l 0) && decide (0 ≤ mu l 1) && decide (0 ≤ mu l 2) && decide (0 ≤ mu l 3) &&
    decide (0 ≤ mu l 4) && decide (0 ≤ mu l 5) &&
    decide (mu l 0 + mu l 1 + mu l 2 + mu l 3 + mu l 4 + mu l 5 = 1)

/-- all conditions the analytic per-pair bound needs -/
def validE (τ c d : ℕ) (e : CutE) : Bool :=
  decide (0 ≤ e.r0) && decide (0 ≤ e.r1) && decide (0 ≤ e.r3) && decide (e.r0 + e.r1 + e.r3 = 1) &&
  muOK e.ma0 && muOK e.ma1 && muOK e.mb0 && (decide (τ ≠ 0) || muOK e.mb1) &&
  decide (0 ≤ e.k0) && decide (0 ≤ e.k1) && decide (e.k0 + e.k1 = 1) &&
  decide (0 ≤ e.gc) && decide (0 ≤ e.gd) && decide (1/2 ≤ e.W) &&
  checkV (alC τ d - beC τ * Pq c) (alC τ d - lenQ d - beC τ * Pq c) (beC τ * lenQ c) e.gc &&
  checkV (alD τ c - beD τ * Pq d) (alD τ c - lenQ c - beD τ * Pq d) (beD τ * lenQ d) e.gd

/-! ## Coefficients of the per-pair lower bound
  LB = cross·(X₀+X₁)·Y_τ + const − lc₀(1−X₀²) − lc₁(1−X₁²) − ec·Y_τ² − ld₀(1−Y₀²) − ld₁(1−Y₁²)
       − ed·(X₀+X₁)²,   Y_τ = Y₀ + Y₁ (type 0) or Y₀ (types 1, 2). -/

def nrQ (τ : ℕ) : ℚ := if τ = 0 then 2 else 1
def nRQ (τ : ℕ) : ℚ := if τ = 0 then 4 else 2

def crossQ (τ c d : ℕ) : ℚ :=
  if cls τ c d = 1 then fullQ c d
  else if cls τ c d = 2 then (cutData τ c d).r1 * fullQ c d + (cutData τ c d).r3 * arQ τ c d else 0

def constQ (τ c d : ℕ) : ℚ :=
  if cls τ c d = 2 then
    -(cutData τ c d).r0 * arQ τ c d * nRQ τ - (cutData τ c d).r1 * (fullQ c d - arQ τ c d) * nRQ τ
  else 0

def lcQ (τ c d r : ℕ) : ℚ :=
  if cls τ c d = 2 then
    (cutData τ c d).r3 * (cutData τ c d).gc * lenQ c *
        (mu (if r = 0 then (cutData τ c d).ma0 else (cutData τ c d).ma1) 0 * nrQ τ
          + Sth (if r = 0 then (cutData τ c d).ma0 else (cutData τ c d).ma1))
      + (cutData τ c d).r3 * (cutData τ c d).W * fullQ c d * (cutData τ c d).k0 * nrQ τ
  else 0

def ecQ (τ c d : ℕ) : ℚ :=
  if cls τ c d = 2 then
    (cutData τ c d).r3 * (cutData τ c d).gc * lenQ c *
      (Sinv (cutData τ c d).ma0 + Sinv (cutData τ c d).ma1)
  else 0

def ldQ (τ c d q : ℕ) : ℚ :=
  if cls τ c d = 2 ∧ (τ = 0 ∨ q = 0) then
    (cutData τ c d).r3 * (cutData τ c d).gd * lenQ d *
        (mu (if q = 0 then (cutData τ c d).mb0 else (cutData τ c d).mb1) 0 * 2
          + Sth (if q = 0 then (cutData τ c d).mb0 else (cutData τ c d).mb1))
      + (cutData τ c d).r3 * (cutData τ c d).W * fullQ c d * (cutData τ c d).k1 * 2
  else 0

def edQ (τ c d : ℕ) : ℚ :=
  if cls τ c d = 2 then
    (cutData τ c d).r3 * (cutData τ c d).gd * lenQ d *
      (Sinv (cutData τ c d).mb0 + if τ = 0 then Sinv (cutData τ c d).mb1 else 0)
  else 0

def inQ (τ q : ℕ) : ℚ := if τ = 0 ∨ q = 0 then 1 else 0

/-! ## Assembly -/

def dgC (τ c d r1 r2 : ℕ) : ℚ := (if r1 = r2 then lcQ τ c d r1 else 0) - edQ τ c d
def dgD (τ c d q1 q2 : ℕ) : ℚ := (if q1 = q2 then ldQ τ c d q1 else 0) - ecQ τ c d * inQ τ q1 * inQ τ q2

/-- the assembled (non-symmetric) matrix; index k = 44·(class) + (cell) -/
def Qsp (k l : ℕ) : ℚ :=
  (∑ τ ∈ range 3, (crossQ τ (k % 44) (l % 44) * inQ τ (l / 44)
    + if k % 44 = l % 44 then
        (∑ d ∈ range 44, dgC τ (k % 44) d (k / 44) (l / 44))
          + ∑ c ∈ range 44, dgD τ c (k % 44) (k / 44) (l / 44)
      else 0)) / 4

def constPart (τ c d : ℕ) : ℚ :=
  constQ τ c d - lcQ τ c d 0 - lcQ τ c d 1 - ldQ τ c d 0 - ldQ τ c d 1

def Csp : ℚ := (∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, constPart τ c d) / 4

def QmN (k l : ℕ) : ℚ := (((Far221.Qnum.getD k []).getD l 0 : ℤ) : ℚ) / (Far221.Qden : ℚ)

end L221
