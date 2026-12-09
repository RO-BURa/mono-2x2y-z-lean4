/-
  Far221.Core — general (data-independent) lemmas for the stage-1 check of the 2x+2y=z proof.

  Main result `core`: let S = Q + diag μ + ζ w wᵀ − Σ_t ν_t T_t (T_t the symmetric matrix of a
  "triangle" form s1 x_p x_q + s2 x_q x_r + s3 x_p x_r with s1 s2 s3 = 1), and suppose
  R = sc·S − L Lᵀ is (weakly) diagonally dominant for some sc > 0.  Then for every x with |x_i| ≤ 1
  and (wᵀx)² ≤ B:
        xᵀ Q x ≥ −Σ μ_i − ζ B − Σ_t ν_t .
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace Far221

variable {n : ℕ}

/-- quadratic form x ↦ Σ_i Σ_j M i j x_i x_j -/
def qf (M : Fin n → Fin n → ℚ) (x : Fin n → ℚ) : ℚ := ∑ i, ∑ j, M i j * x i * x j

lemma qf_add (M M' : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => M i j + M' i j) x = qf M x + qf M' x := by
  unfold qf; simp only [add_mul, Finset.sum_add_distrib]

lemma qf_sub (M M' : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => M i j - M' i j) x = qf M x - qf M' x := by
  unfold qf; simp only [sub_mul, Finset.sum_sub_distrib]

lemma qf_smul (c : ℚ) (M : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => c * M i j) x = c * qf M x := by
  unfold qf; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring

lemma qf_diag (μ : Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => if i = j then μ i else 0) x = ∑ i, μ i * x i ^ 2 := by
  unfold qf; refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

lemma qf_outer (w : Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => w i * w j) x = (∑ i, w i * x i) ^ 2 := by
  unfold qf; rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring

lemma qf_gram (L : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    qf (fun i j => ∑ k, L i k * L j k) x = ∑ k, (∑ i, L i k * x i) ^ 2 := by
  unfold qf
  have h1 : ∀ i j, (∑ k, L i k * L j k) * x i * x j = ∑ k, (L i k * x i) * (L j k * x j) := by
    intro i j; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_); ring
  have h2 : ∀ k, (∑ i, L i k * x i) ^ 2 = ∑ i, ∑ j, (L i k * x i) * (L j k * x j) := by
    intro k; rw [sq, Finset.sum_mul_sum]
  simp_rw [h1, h2]
  calc ∑ i, ∑ j, ∑ k, (L i k * x i) * (L j k * x j)
      = ∑ i, ∑ k, ∑ j, (L i k * x i) * (L j k * x j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, (L i k * x i) * (L j k * x j) := Finset.sum_comm

/-- weak diagonal dominance (in the symmetrised form) implies xᵀ R x ≥ 0 -/
lemma qf_nonneg_of_dd (R : Fin n → Fin n → ℚ)
    (h : ∀ i, ∑ j, (|R i j| + |R j i|) / 2 ≤ R i i + |R i i|) (x : Fin n → ℚ) : 0 ≤ qf R x := by
  unfold qf
  -- entrywise lower bound
  have key : ∀ i j, (if i = j then (R i i + |R i i|) * x i ^ 2 else 0)
      - |R i j| * (x i ^ 2 + x j ^ 2) / 2 ≤ R i j * x i * x j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have : |R i i| * (x i ^ 2 + x i ^ 2) / 2 = |R i i| * x i ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (x i)]
    · simp only [hij, ite_false, zero_sub]
      have h1 : |R i j * x i * x j| ≤ |R i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul, abs_mul, mul_assoc]
        have h2 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        have h3 := abs_nonneg (R i j)
        calc |R i j| * (|x i| * |x j|) ≤ |R i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left h2 h3
          _ = |R i j| * (x i ^ 2 + x j ^ 2) / 2 := by ring
      have := neg_abs_le (R i j * x i * x j)
      linarith
  have hsum : ∑ i, ∑ j, ((if i = j then (R i i + |R i i|) * x i ^ 2 else 0)
      - |R i j| * (x i ^ 2 + x j ^ 2) / 2) ≤ ∑ i, ∑ j, R i j * x i * x j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
  -- rewrite the left side as Σ_i x_i² (R_ii + |R_ii| − Σ_j (|R_ij| + |R_ji|)/2)
  have hl : ∑ i, ∑ j, ((if i = j then (R i i + |R i i|) * x i ^ 2 else 0)
      - |R i j| * (x i ^ 2 + x j ^ 2) / 2)
      = ∑ i, x i ^ 2 * ((R i i + |R i i|) - ∑ j, (|R i j| + |R j i|) / 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e1 : ∑ i, ∑ j, |R i j| * (x i ^ 2 + x j ^ 2) / 2
        = ∑ i, ∑ j, |R i j| * x i ^ 2 / 2 + ∑ i, ∑ j, |R i j| * x j ^ 2 / 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    have e2 : ∑ i, ∑ j, |R i j| * x j ^ 2 / 2 = ∑ i, ∑ j, |R j i| * x i ^ 2 / 2 := by
      rw [Finset.sum_comm]
    rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [hl] at hsum
  have hnn : 0 ≤ ∑ i, x i ^ 2 * ((R i i + |R i i|) - ∑ j, (|R i j| + |R j i|) / 2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h i)))
  linarith

/-- a triangle inequality  s1 x_p x_q + s2 x_q x_r + s3 x_p x_r ≥ −1  with multiplier v -/
structure Tri (n : ℕ) where
  p : Fin n
  q : Fin n
  r : Fin n
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  v : ℚ
  deriving DecidableEq

def Tri.ok (t : Tri n) : Prop :=
  0 ≤ t.v ∧ ((t.s1 = 1 ∧ t.s2 = 1 ∧ t.s3 = 1) ∨ (t.s1 = 1 ∧ t.s2 = -1 ∧ t.s3 = -1) ∨
    (t.s1 = -1 ∧ t.s2 = 1 ∧ t.s3 = -1) ∨ (t.s1 = -1 ∧ t.s2 = -1 ∧ t.s3 = 1))

instance (t : Tri n) : Decidable t.ok := by unfold Tri.ok; infer_instance

def Tri.val (t : Tri n) (x : Fin n → ℚ) : ℚ :=
  (t.s1 : ℚ) * x t.p * x t.q + (t.s2 : ℚ) * x t.q * x t.r + (t.s3 : ℚ) * x t.p * x t.r

/-- symmetric matrix of the triangle form -/
def Tri.mat (t : Tri n) (i j : Fin n) : ℚ :=
  (if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) + (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0) +
  (if i = t.q ∧ j = t.r then (t.s2 : ℚ) / 2 else 0) + (if i = t.r ∧ j = t.q then (t.s2 : ℚ) / 2 else 0) +
  (if i = t.p ∧ j = t.r then (t.s3 : ℚ) / 2 else 0) + (if i = t.r ∧ j = t.p then (t.s3 : ℚ) / 2 else 0)

lemma qf_single (a b : Fin n) (c : ℚ) (x : Fin n → ℚ) :
    qf (fun i j => if i = a ∧ j = b then c else 0) x = c * x a * x b := by
  unfold qf
  rw [Fintype.sum_eq_single a (fun i hi => by
        apply Finset.sum_eq_zero; intro j _; simp [hi])]
  rw [Fintype.sum_eq_single b (fun j hj => by simp [hj])]
  simp

lemma qf_tri (t : Tri n) (x : Fin n → ℚ) : qf t.mat x = t.val x := by
  have : (t.mat) = fun i j =>
      ((((((if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) + (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0)) +
      (if i = t.q ∧ j = t.r then (t.s2 : ℚ) / 2 else 0)) + (if i = t.r ∧ j = t.q then (t.s2 : ℚ) / 2 else 0)) +
      (if i = t.p ∧ j = t.r then (t.s3 : ℚ) / 2 else 0)) + (if i = t.r ∧ j = t.p then (t.s3 : ℚ) / 2 else 0)) := rfl
  rw [this, qf_add (fun i j => (((((if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℚ) / 2 else 0)) +
      (if i = t.r ∧ j = t.q then (t.s2 : ℚ) / 2 else 0)) + (if i = t.p ∧ j = t.r then (t.s3 : ℚ) / 2 else 0)))]
  rw [qf_add (fun i j => ((((if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℚ) / 2 else 0)) +
      (if i = t.r ∧ j = t.q then (t.s2 : ℚ) / 2 else 0)))]
  rw [qf_add (fun i j => (((if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℚ) / 2 else 0)))]
  rw [qf_add (fun i j => ((if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℚ) / 2 else 0)))]
  rw [qf_add (fun i j => (if i = t.p ∧ j = t.q then (t.s1 : ℚ) / 2 else 0))]
  simp only [qf_single]
  unfold Tri.val; ring

lemma tri_lower (t : Tri n) (ht : t.ok) (x : Fin n → ℚ) (hx : ∀ i, |x i| ≤ 1) :
    -1 ≤ t.val x := by
  obtain ⟨-, hs⟩ := ht
  have ha := abs_le.mp (hx t.p); have hb := abs_le.mp (hx t.q); have hc := abs_le.mp (hx t.r)
  unfold Tri.val
  set a := x t.p; set b := x t.q; set c := x t.r
  have p1 : 0 ≤ 1 - a := by linarith
  have p2 : 0 ≤ 1 + a := by linarith
  have q1 : 0 ≤ 1 - b := by linarith
  have q2 : 0 ≤ 1 + b := by linarith
  have r1 : 0 ≤ 1 - c := by linarith
  have r2 : 0 ≤ 1 + c := by linarith
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> push_cast
  · nlinarith [mul_nonneg (mul_nonneg p1 q1) r1, mul_nonneg (mul_nonneg p2 q2) r2]
  · nlinarith [mul_nonneg (mul_nonneg p1 q1) r2, mul_nonneg (mul_nonneg p2 q2) r1]
  · nlinarith [mul_nonneg (mul_nonneg p2 q1) r1, mul_nonneg (mul_nonneg p1 q2) r2]
  · nlinarith [mul_nonneg (mul_nonneg p1 q2) r1, mul_nonneg (mul_nonneg p2 q1) r2]

/-- the matrix S = Q + diag μ + ζ w wᵀ − Σ_t v_t T_t -/
def Smat (Q : Fin n → Fin n → ℚ) (μ w : Fin n → ℚ) (ζ : ℚ) (ts : List (Tri n)) (i j : Fin n) : ℚ :=
  Q i j + (if i = j then μ i else 0) + ζ * (w i * w j) - (ts.map (fun t => t.v * t.mat i j)).sum

lemma qf_listsum (ts : List (Tri n)) (x : Fin n → ℚ) :
    qf (fun i j => (ts.map (fun t => t.v * t.mat i j)).sum) x = (ts.map (fun t => t.v * t.val x)).sum := by
  induction ts with
  | nil => simp [qf]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [qf_add (fun i j => t.v * t.mat i j), qf_smul, qf_tri, ih]

lemma qf_Smat (Q : Fin n → Fin n → ℚ) (μ w : Fin n → ℚ) (ζ : ℚ) (ts : List (Tri n)) (x : Fin n → ℚ) :
    qf (Smat Q μ w ζ ts) x = qf Q x + ∑ i, μ i * x i ^ 2 + ζ * (∑ i, w i * x i) ^ 2
      - (ts.map (fun t => t.v * t.val x)).sum := by
  have : Smat Q μ w ζ ts = fun i j => ((Q i j + (if i = j then μ i else 0)) + ζ * (w i * w j))
      - (ts.map (fun t => t.v * t.mat i j)).sum := rfl
  rw [this, qf_sub (fun i j => (Q i j + (if i = j then μ i else 0)) + ζ * (w i * w j)),
    qf_add (fun i j => Q i j + (if i = j then μ i else 0)), qf_add Q, qf_diag, qf_smul, qf_outer, qf_listsum]

lemma listsum_lower (ts : List (Tri n)) (hts : ∀ t ∈ ts, t.ok) (x : Fin n → ℚ) (hx : ∀ i, |x i| ≤ 1) :
    -(ts.map Tri.v).sum ≤ (ts.map (fun t => t.v * t.val x)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have ht := hts t (by simp)
    have h1 : -t.v ≤ t.v * t.val x := by
      have := tri_lower t ht x hx
      nlinarith [ht.1]
    have h2 := ih (fun s hs => hts s (by simp [hs]))
    linarith

/-- THE CORE LEMMA. -/
theorem core (Q : Fin n → Fin n → ℚ) (μ w : Fin n → ℚ) (ζ B sc : ℚ) (ts : List (Tri n))
    (L : Fin n → Fin n → ℚ)
    (hμ : ∀ i, 0 ≤ μ i) (hζ : 0 ≤ ζ) (hts : ∀ t ∈ ts, t.ok) (hsc : 0 < sc)
    (hdd : ∀ i, ∑ j, (|sc * Smat Q μ w ζ ts i j - ∑ k, L i k * L j k|
        + |sc * Smat Q μ w ζ ts j i - ∑ k, L j k * L i k|) / 2
        ≤ (sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k) + |sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k|)
    (x : Fin n → ℚ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, w i * x i) ^ 2 ≤ B) :
    -(∑ i, μ i) - ζ * B - (ts.map Tri.v).sum ≤ qf Q x := by
  -- xᵀ S x ≥ 0
  have hR := qf_nonneg_of_dd (fun i j => sc * Smat Q μ w ζ ts i j - ∑ k, L i k * L j k) hdd x
  rw [qf_sub (fun i j => sc * Smat Q μ w ζ ts i j), qf_smul, qf_gram] at hR
  have hG : 0 ≤ ∑ k, (∑ i, L i k * x i) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hS : 0 ≤ qf (Smat Q μ w ζ ts) x := by
    by_contra hneg
    have hneg' : qf (Smat Q μ w ζ ts) x < 0 := lt_of_not_ge hneg
    have : sc * qf (Smat Q μ w ζ ts) x < 0 := mul_neg_of_pos_of_neg hsc hneg'
    linarith
  rw [qf_Smat] at hS
  -- bounds on the three correction terms
  have hm : ∑ i, μ i * x i ^ 2 ≤ ∑ i, μ i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : x i ^ 2 ≤ 1 := by
      have := hx i; rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
    nlinarith [hμ i]
  have hz : ζ * (∑ i, w i * x i) ^ 2 ≤ ζ * B := mul_le_mul_of_nonneg_left hw hζ
  have ht := listsum_lower ts hts x hx
  linarith

end Far221
