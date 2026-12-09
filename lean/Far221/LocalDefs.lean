/-
  Far221.LocalDefs — the continuum functional F for 2x+2y=z and basic integral calculus for it.

  F(g0, g1) = 1/8 + 1/4 [ A(G,G) + 2 B(G, g0) ],   G = g0 + g1,
  A(U,V) = ∬_{[0,1/2]²} 1[s+t ≤ 1/2] U(s) V(t),   B(U,v) = ∬_{[0,1/2]×[0,1]} 1[2s < t] U(s) v(t).
  (g0 = colour of even numbers, g1 = colour of odd numbers, as ±1-valued functions of x/n.)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Basic objects -/

/-- indicator of the closed interval [p, q] -/
def I (p q x : ℝ) : ℝ := (Icc p q).indicator (fun _ => (1 : ℝ)) x

/-- the optimal colouring: even numbers (gs0) and odd numbers (gs1) -/
def gs0 (x : ℝ) : ℝ := -1 + 2 * I (8/77) (38/77) x
def gs1 (x : ℝ) : ℝ := -1 + 2 * I (10/77) 1 x

def kA (p : ℝ × ℝ) : ℝ := if p.1 + p.2 ≤ 1/2 then 1 else 0
def kB (p : ℝ × ℝ) : ℝ := if 2 * p.1 < p.2 then 1 else 0

def SA : Set (ℝ × ℝ) := Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2)
def SB : Set (ℝ × ℝ) := Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1

def A (U V : ℝ → ℝ) : ℝ := ∫ p in SA, kA p * (U p.1 * V p.2) ∂(volume.prod volume)
def B (U v : ℝ → ℝ) : ℝ := ∫ p in SB, kB p * (U p.1 * v p.2) ∂(volume.prod volume)

def F (g0 g1 : ℝ → ℝ) : ℝ :=
  1/8 + 1/4 * (A (fun x => g0 x + g1 x) (fun x => g0 x + g1 x) + 2 * B (fun x => g0 x + g1 x) g0)

/-! ## Bounded measurable functions -/

structure Good (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C

lemma good_const (c : ℝ) : Good (fun _ => c) :=
  ⟨measurable_const, ⟨|c|, abs_nonneg c, fun _ => le_rfl⟩⟩

lemma good_I (p q : ℝ) : Good (I p q) := by
  refine ⟨?_, ⟨1, zero_le_one, fun x => ?_⟩⟩
  · exact (measurable_const.indicator measurableSet_Icc)
  · unfold I; by_cases h : x ∈ Icc p q <;> simp [h]

lemma Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd; obtain ⟨D, hD0, hD⟩ := hg.bdd
  refine ⟨hf.meas.add hg.meas, ⟨C + D, by linarith, fun x => ?_⟩⟩
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C + D := add_le_add (hC x) (hD x)

lemma Good.mul {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd; obtain ⟨D, hD0, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, ⟨C * D, mul_nonneg hC0 hD0, fun x => ?_⟩⟩
  rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC0

lemma Good.const_mul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (fun x => c * f x) :=
  (good_const c).mul hf

lemma Good.sub {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma Good.indicator {f : ℝ → ℝ} (hf : Good f) {s : Set ℝ} (hs : MeasurableSet s) :
    Good (s.indicator f) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  refine ⟨hf.meas.indicator hs, ⟨C, hC0, fun x => ?_⟩⟩
  by_cases h : x ∈ s <;> simp [h, hC x, hC0]

lemma good_gs0 : Good gs0 := (good_const (-1)).add ((good_I _ _).const_mul 2)
lemma good_gs1 : Good gs1 := (good_const (-1)).add ((good_I _ _).const_mul 2)

/-! ## Integrability on rectangles -/

lemma measurable_kA : Measurable kA :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const

lemma measurable_kB : Measurable kB :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const

lemma abs_kA_le (p : ℝ × ℝ) : |kA p| ≤ 1 := by unfold kA; split_ifs <;> simp
lemma abs_kB_le (p : ℝ × ℝ) : |kB p| ≤ 1 := by unfold kB; split_ifs <;> simp

lemma integrableOn_rect {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C)
    (a b c d : ℝ) : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  apply Measure.integrableOn_of_bounded (M := C)
  · exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  · exact hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hC p)

lemma integrand_bdd {k : ℝ × ℝ → ℝ} (hk : ∀ p, |k p| ≤ 1) {U V : ℝ → ℝ} (hU : Good U)
    (hV : Good V) : ∃ C, ∀ p : ℝ × ℝ, |k p * (U p.1 * V p.2)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hU.bdd; obtain ⟨D, hD0, hD⟩ := hV.bdd
  refine ⟨C * D, fun p => ?_⟩
  rw [abs_mul, abs_mul]
  calc |k p| * (|U p.1| * |V p.2|) ≤ 1 * (C * D) :=
        mul_le_mul (hk p) (mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = C * D := one_mul _

lemma integrableOn_A {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    IntegrableOn (fun p : ℝ × ℝ => kA p * (U p.1 * V p.2)) SA (volume.prod volume) := by
  obtain ⟨C, hC⟩ := integrand_bdd abs_kA_le hU hV
  exact integrableOn_rect (measurable_kA.mul ((hU.meas.comp measurable_fst).mul
    (hV.meas.comp measurable_snd))) hC _ _ _ _

lemma integrableOn_B {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    IntegrableOn (fun p : ℝ × ℝ => kB p * (U p.1 * V p.2)) SB (volume.prod volume) := by
  obtain ⟨C, hC⟩ := integrand_bdd abs_kB_le hU hV
  exact integrableOn_rect (measurable_kB.mul ((hU.meas.comp measurable_fst).mul
    (hV.meas.comp measurable_snd))) hC _ _ _ _

/-! ## Bilinearity -/

lemma A_lin_left {U1 U2 V : ℝ → ℝ} (h1 : Good U1) (h2 : Good U2) (hV : Good V) (a b : ℝ) :
    A (fun x => a * U1 x + b * U2 x) V = a * A U1 V + b * A U2 V := by
  unfold A
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_A h1 hV).const_mul a) ((integrableOn_A h2 hV).const_mul b)]
  congr 1; ext p; ring

lemma A_lin_right {U V1 V2 : ℝ → ℝ} (hU : Good U) (h1 : Good V1) (h2 : Good V2) (a b : ℝ) :
    A U (fun x => a * V1 x + b * V2 x) = a * A U V1 + b * A U V2 := by
  unfold A
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_A hU h1).const_mul a) ((integrableOn_A hU h2).const_mul b)]
  congr 1; ext p; ring

lemma B_lin_left {U1 U2 V : ℝ → ℝ} (h1 : Good U1) (h2 : Good U2) (hV : Good V) (a b : ℝ) :
    B (fun x => a * U1 x + b * U2 x) V = a * B U1 V + b * B U2 V := by
  unfold B
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_B h1 hV).const_mul a) ((integrableOn_B h2 hV).const_mul b)]
  congr 1; ext p; ring

lemma B_lin_right {U V1 V2 : ℝ → ℝ} (hU : Good U) (h1 : Good V1) (h2 : Good V2) (a b : ℝ) :
    B U (fun x => a * V1 x + b * V2 x) = a * B U V1 + b * B U V2 := by
  unfold B
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_B hU h1).const_mul a) ((integrableOn_B hU h2).const_mul b)]
  congr 1; ext p; ring

/-! ## Symmetry of A and iterated forms (Fubini) -/

lemma A_symm (U V : ℝ → ℝ) : A U V = A V U := by
  unfold A SA
  rw [← setIntegral_prod_swap]
  congr 1; ext p
  simp only [Prod.fst_swap, Prod.snd_swap, kA]
  have e : p.2 + p.1 = p.1 + p.2 := add_comm _ _
  simp only [e]; ring

lemma A_iter {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    A U V = ∫ s in Icc (0:ℝ) (1/2), U s * ∫ t in Icc (0:ℝ) (1/2), kA (s, t) * V t := by
  unfold A
  rw [SA, setIntegral_prod _ (by simpa [SA] using integrableOn_A hU hV)]
  refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
  rw [← integral_const_mul]; congr 1; ext t; ring

lemma B_iter_left {U v : ℝ → ℝ} (hU : Good U) (hv : Good v) :
    B U v = ∫ s in Icc (0:ℝ) (1/2), U s * ∫ t in Icc (0:ℝ) 1, kB (s, t) * v t := by
  unfold B
  rw [SB, setIntegral_prod _ (by simpa [SB] using integrableOn_B hU hv)]
  refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
  rw [← integral_const_mul]; congr 1; ext t; ring

lemma B_iter_right {U v : ℝ → ℝ} (hU : Good U) (hv : Good v) :
    B U v = ∫ t in Icc (0:ℝ) 1, v t * ∫ s in Icc (0:ℝ) (1/2), kB (s, t) * U s := by
  unfold B SB
  rw [← setIntegral_prod_swap]
  have hint : IntegrableOn (fun z : ℝ × ℝ => kB z.swap * (U z.swap.1 * v z.swap.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/2)) (volume.prod volume) := by
    obtain ⟨C, hC⟩ := integrand_bdd abs_kB_le hU hv
    exact integrableOn_rect ((measurable_kB.comp measurable_swap).mul
      ((hU.meas.comp (measurable_fst.comp measurable_swap)).mul
        (hv.meas.comp (measurable_snd.comp measurable_swap)))) (fun p => hC p.swap) _ _ _ _
  rw [setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  rw [← integral_const_mul]; congr 1; ext s
  simp only [Prod.swap_prod_mk]; ring

end L221
