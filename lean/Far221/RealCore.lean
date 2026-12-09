/-
  Far221.RealCore — the stage-1 certificate theorem for REAL cell means.
  Same argument as `Far221.core`, with the rational data cast to ℝ.
-/
import Far221.KernelFinal
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Basic

open Finset

namespace Far221

variable {n : ℕ}

/-- real quadratic form -/
noncomputable def qfX (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, M i j * x i * x j

lemma qfX_add (M M' : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => M i j + M' i j) x = qfX M x + qfX M' x := by
  unfold qfX; simp only [add_mul, Finset.sum_add_distrib]

lemma qfX_sub (M M' : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => M i j - M' i j) x = qfX M x - qfX M' x := by
  unfold qfX; simp only [sub_mul, Finset.sum_sub_distrib]

lemma qfX_smul (c : ℝ) (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => c * M i j) x = c * qfX M x := by
  unfold qfX; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring

lemma qfX_diag (μ : Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => if i = j then μ i else 0) x = ∑ i, μ i * x i ^ 2 := by
  unfold qfX; refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

lemma qfX_outer (w : Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => w i * w j) x = (∑ i, w i * x i) ^ 2 := by
  unfold qfX; rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring

lemma qfX_gram (L : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => ∑ k, L i k * L j k) x = ∑ k, (∑ i, L i k * x i) ^ 2 := by
  unfold qfX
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

lemma qfX_nonneg_of_dd (R : Fin n → Fin n → ℝ)
    (h : ∀ i, ∑ j, (|R i j| + |R j i|) / 2 ≤ R i i + |R i i|) (x : Fin n → ℝ) : 0 ≤ qfX R x := by
  unfold qfX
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
        calc |R i j| * (|x i| * |x j|) ≤ |R i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |R i j| * (x i ^ 2 + x j ^ 2) / 2 := by ring
      have := neg_abs_le (R i j * x i * x j)
      linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => key i j))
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

/-! ## Triangles over ℝ -/

noncomputable def Tri.valX (t : Tri n) (x : Fin n → ℝ) : ℝ :=
  (t.s1 : ℝ) * x t.p * x t.q + (t.s2 : ℝ) * x t.q * x t.r + (t.s3 : ℝ) * x t.p * x t.r

lemma qfX_single (a b : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    qfX (fun i j => if i = a ∧ j = b then c else 0) x = c * x a * x b := by
  unfold qfX
  rw [Fintype.sum_eq_single a (fun i hi => by
        apply Finset.sum_eq_zero; intro j _; simp [hi])]
  rw [Fintype.sum_eq_single b (fun j hj => by simp [hj])]
  simp

lemma cast_mat (t : Tri n) (i j : Fin n) : ((t.mat i j : ℚ) : ℝ) =
    ((((((if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0) + (if i = t.q ∧ j = t.p then (t.s1 : ℝ) / 2 else 0)) +
      (if i = t.q ∧ j = t.r then (t.s2 : ℝ) / 2 else 0)) + (if i = t.r ∧ j = t.q then (t.s2 : ℝ) / 2 else 0)) +
      (if i = t.p ∧ j = t.r then (t.s3 : ℝ) / 2 else 0)) + (if i = t.r ∧ j = t.p then (t.s3 : ℝ) / 2 else 0)) := by
  unfold Tri.mat; push_cast; split_ifs <;> simp

lemma qfX_tri (t : Tri n) (x : Fin n → ℝ) : qfX (fun i j => ((t.mat i j : ℚ) : ℝ)) x = t.valX x := by
  simp_rw [cast_mat]
  rw [qfX_add (fun i j => (((((if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℝ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℝ) / 2 else 0)) +
      (if i = t.r ∧ j = t.q then (t.s2 : ℝ) / 2 else 0)) + (if i = t.p ∧ j = t.r then (t.s3 : ℝ) / 2 else 0)))]
  rw [qfX_add (fun i j => ((((if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℝ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℝ) / 2 else 0)) +
      (if i = t.r ∧ j = t.q then (t.s2 : ℝ) / 2 else 0)))]
  rw [qfX_add (fun i j => (((if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℝ) / 2 else 0)) + (if i = t.q ∧ j = t.r then (t.s2 : ℝ) / 2 else 0)))]
  rw [qfX_add (fun i j => ((if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0) +
      (if i = t.q ∧ j = t.p then (t.s1 : ℝ) / 2 else 0)))]
  rw [qfX_add (fun i j => (if i = t.p ∧ j = t.q then (t.s1 : ℝ) / 2 else 0))]
  simp only [qfX_single]
  unfold Tri.valX; ring

lemma triX_lower (t : Tri n) (ht : t.ok) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    -1 ≤ t.valX x := by
  obtain ⟨-, hs⟩ := ht
  have ha := abs_le.mp (hx t.p); have hb := abs_le.mp (hx t.q); have hc := abs_le.mp (hx t.r)
  unfold Tri.valX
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

lemma cast_listsum (ts : List (Tri n)) (i j : Fin n) :
    (((ts.map (fun t => t.v * t.mat i j)).sum : ℚ) : ℝ)
      = (ts.map (fun t => (t.v : ℝ) * ((t.mat i j : ℚ) : ℝ))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons]; rw [Rat.cast_add, Rat.cast_mul, ih]

lemma qfX_listsum (ts : List (Tri n)) (x : Fin n → ℝ) :
    qfX (fun i j => (ts.map (fun t => (t.v : ℝ) * ((t.mat i j : ℚ) : ℝ))).sum) x
      = (ts.map (fun t => (t.v : ℝ) * t.valX x)).sum := by
  induction ts with
  | nil => simp [qfX]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [qfX_add (fun i j => (t.v : ℝ) * ((t.mat i j : ℚ) : ℝ)), qfX_smul, qfX_tri, ih]

lemma listsumX_lower (ts : List (Tri n)) (hts : ∀ t ∈ ts, t.ok) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    -((ts.map Tri.v).sum : ℝ) ≤ (ts.map (fun t => (t.v : ℝ) * t.valX x)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]; rw [Rat.cast_add]
    have ht := hts t (by simp)
    have h1 : -(t.v : ℝ) ≤ (t.v : ℝ) * t.valX x := by
      have := triX_lower t ht x hx
      have hv : (0 : ℝ) ≤ t.v := by exact_mod_cast ht.1
      nlinarith
    have h2 := ih (fun s hs => hts s (by simp [hs]))
    linarith

/-- THE CORE LEMMA over ℝ (rational certificate data). -/
theorem coreX (Q : Fin n → Fin n → ℚ) (μ w : Fin n → ℚ) (ζ B sc : ℚ) (ts : List (Tri n))
    (L : Fin n → Fin n → ℚ)
    (hμ : ∀ i, 0 ≤ μ i) (hζ : 0 ≤ ζ) (hts : ∀ t ∈ ts, t.ok) (hsc : 0 < sc)
    (hdd : ∀ i, ∑ j, (|sc * Smat Q μ w ζ ts i j - ∑ k, L i k * L j k|
        + |sc * Smat Q μ w ζ ts j i - ∑ k, L j k * L i k|) / 2
        ≤ (sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k) + |sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k|)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, (w i : ℝ) * x i) ^ 2 ≤ (B : ℝ)) :
    -(∑ i, (μ i : ℝ)) - (ζ : ℝ) * B - ((ts.map Tri.v).sum : ℝ) ≤ qfX (fun i j => (Q i j : ℝ)) x := by
  -- residual matrix over ℝ
  set R : Fin n → Fin n → ℝ := fun i j => ((sc * Smat Q μ w ζ ts i j - ∑ k, L i k * L j k : ℚ) : ℝ) with hR
  have hddX : ∀ i, ∑ j, (|R i j| + |R j i|) / 2 ≤ R i i + |R i i| := by
    intro i; have := hdd i
    have hc : ((∑ j, (|sc * Smat Q μ w ζ ts i j - ∑ k, L i k * L j k|
        + |sc * Smat Q μ w ζ ts j i - ∑ k, L j k * L i k|) / 2 : ℚ) : ℝ)
        ≤ (((sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k) + |sc * Smat Q μ w ζ ts i i - ∑ k, L i k * L i k| : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at hc
    simp only [hR]; push_cast; exact hc
  have hRpsd := qfX_nonneg_of_dd R hddX x
  -- R = sc S − L Lᵀ over ℝ
  have eR : R = fun i j => (sc : ℝ) * ((Smat Q μ w ζ ts i j : ℚ) : ℝ) - ∑ k, (L i k : ℝ) * (L j k : ℝ) := by
    funext i j; simp only [hR]; push_cast; ring
  rw [eR, qfX_sub (fun i j => (sc : ℝ) * ((Smat Q μ w ζ ts i j : ℚ) : ℝ)), qfX_smul,
    qfX_gram (fun i k => (L i k : ℝ))] at hRpsd
  have hG : 0 ≤ ∑ k, (∑ i, (L i k : ℝ) * x i) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc
  have hS : 0 ≤ qfX (fun i j => ((Smat Q μ w ζ ts i j : ℚ) : ℝ)) x := by
    by_contra hneg
    have hneg' : qfX (fun i j => ((Smat Q μ w ζ ts i j : ℚ) : ℝ)) x < 0 := lt_of_not_ge hneg
    have : (sc : ℝ) * qfX (fun i j => ((Smat Q μ w ζ ts i j : ℚ) : ℝ)) x < 0 :=
      mul_neg_of_pos_of_neg hscR hneg'
    linarith
  -- expand S
  have eS : (fun i j => ((Smat Q μ w ζ ts i j : ℚ) : ℝ)) = fun i j =>
      (((Q i j : ℝ) + (if i = j then (μ i : ℝ) else 0)) + (ζ : ℝ) * ((w i : ℝ) * (w j : ℝ)))
      - (ts.map (fun t => (t.v : ℝ) * ((t.mat i j : ℚ) : ℝ))).sum := by
    funext i j; unfold Smat; rw [← cast_listsum]; push_cast; split_ifs <;> simp
  rw [eS, qfX_sub (fun i j => ((Q i j : ℝ) + (if i = j then (μ i : ℝ) else 0)) + (ζ : ℝ) * ((w i : ℝ) * (w j : ℝ))),
    qfX_add (fun i j => (Q i j : ℝ) + (if i = j then (μ i : ℝ) else 0)), qfX_add (fun i j => (Q i j : ℝ)),
    qfX_diag, qfX_smul, qfX_outer, qfX_listsum] at hS
  have hm : ∑ i, (μ i : ℝ) * x i ^ 2 ≤ ∑ i, (μ i : ℝ) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : x i ^ 2 ≤ 1 := by
      have := hx i; rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
    have : (0 : ℝ) ≤ μ i := by exact_mod_cast hμ i
    nlinarith
  have hζR : (0 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hz : (ζ : ℝ) * (∑ i, (w i : ℝ) * x i) ^ 2 ≤ (ζ : ℝ) * B := mul_le_mul_of_nonneg_left hw hζR
  have ht := listsumX_lower ts hts x hx
  linarith

/-- **Stage-1 theorem for real cell means** (all numerical facts checked by the kernel). -/
theorem far_bound_real (x : Fin 88 → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hw : (∑ i, (wv i : ℝ) * x i) ^ 2 ≤ (Bnd : ℝ)) :
    (1 / 154 : ℝ) ≤ 1 / 8 + (Cc : ℝ) + qfX (fun i j => (Qm i j : ℝ)) x := by
  have h := coreX Qm muv wv zeta Bnd scale trisL Lm k_mu k_zeta k_tris k_scale k_dd x hx hw
  have hv : ((1 : ℚ) / 154 : ℚ) ≤ 1 / 8 + Cc - (∑ i, muv i) - zeta * Bnd - (trisL.map Tri.v).sum := k_val
  have hvR : ((1 / 154 : ℚ) : ℝ) ≤ ((1 / 8 + Cc - (∑ i, muv i) - zeta * Bnd - (trisL.map Tri.v).sum : ℚ) : ℝ) := by
    exact_mod_cast hv
  push_cast at h hvR ⊢
  linarith

end Far221
