/-
  Far221.LocalCalc — explicit formulas for the first variation of F at the optimal colouring.
-/
import Far221.LocalDefs

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## 1D integrals of step functions -/

lemma Good.integrableOn {f : ℝ → ℝ} (hf : Good f) {s : Set ℝ} (hs : volume s ≠ ⊤) :
    IntegrableOn f s := by
  obtain ⟨C, _, hC⟩ := hf.bdd
  apply Measure.integrableOn_of_bounded (M := C) hs hf.meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma vol_Icc_ne_top (a b : ℝ) : volume (Icc a b) ≠ ⊤ := by simp

lemma integral_I (a b p q : ℝ) :
    ∫ x in Icc a b, I p q x = max 0 (min b q - max a p) := by
  unfold I
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Set.Icc_inter_Icc, Real.volume_real_Icc, max_comm]

lemma integral_const_Icc (a b c : ℝ) (hab : a ≤ b) : ∫ _ in Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]

lemma integral_step (a b c0 c1 c2 p1 q1 p2 q2 : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, (c0 + c1 * I p1 q1 x + c2 * I p2 q2 x)
      = (b - a) * c0 + c1 * max 0 (min b q1 - max a p1) + c2 * max 0 (min b q2 - max a p2) := by
  have i0 : IntegrableOn (fun _ : ℝ => c0) (Icc a b) := (good_const c0).integrableOn (vol_Icc_ne_top a b)
  have i1 : IntegrableOn (fun x => c1 * I p1 q1 x) (Icc a b) :=
    ((good_I p1 q1).const_mul c1).integrableOn (vol_Icc_ne_top a b)
  have i2 : IntegrableOn (fun x => c2 * I p2 q2 x) (Icc a b) :=
    ((good_I p2 q2).const_mul c2).integrableOn (vol_Icc_ne_top a b)
  have i01 : IntegrableOn (fun x => c0 + c1 * I p1 q1 x) (Icc a b) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_Icc a b c0 hab,
    integral_const_mul, integral_const_mul, integral_I, integral_I]

/-- G* = gs0 + gs1 -/
def Gs (x : ℝ) : ℝ := gs0 x + gs1 x

lemma good_Gs : Good Gs := good_gs0.add good_gs1

/-- ∫_0^y G*  (for y ≥ 0) -/
def PhiE (y : ℝ) : ℝ := -2 * y + 2 * max 0 (min y (38/77) - 8/77) + 2 * max 0 (min y 1 - 10/77)

lemma integral_Gs (y : ℝ) (hy : 0 ≤ y) : ∫ x in Icc 0 y, Gs x = PhiE y := by
  have e : ∀ x, Gs x = -2 + 2 * I (8/77) (38/77) x + 2 * I (10/77) 1 x := by
    intro x; unfold Gs gs0 gs1; ring
  simp_rw [e]
  rw [integral_step 0 y (-2) 2 2 _ _ _ _ hy]
  unfold PhiE
  rw [max_eq_right (by norm_num : (0:ℝ) ≤ 8/77), max_eq_right (by norm_num : (0:ℝ) ≤ 10/77)]
  ring

/-- ∫_{2s}^1 g*_0  (for 0 ≤ 2s ≤ 1) -/
def phiE (s : ℝ) : ℝ := -(1 - 2 * s) + 2 * max 0 (38/77 - max (2 * s) (8/77))

lemma integral_gs0_tail (s : ℝ) (hs : 2 * s ≤ 1) : ∫ x in Icc (2 * s) 1, gs0 x = phiE s := by
  have e : ∀ x, gs0 x = -1 + 2 * I (8/77) (38/77) x + 0 * I 0 0 x := by
    intro x; unfold gs0; ring
  simp_rw [e]
  rw [integral_step (2 * s) 1 (-1) 2 0 _ _ _ _ hs]
  unfold phiE
  rw [min_eq_right (by norm_num : (38/77:ℝ) ≤ 1)]
  ring

def psiE (t : ℝ) : ℝ := PhiE (min (1/2) (t/2))

/-! ## The three profile integrals -/

lemma profile_a (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    ∫ t in Icc (0:ℝ) (1/2), kA (s, t) * Gs t = PhiE (1/2 - s) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hcongr : ∫ t in Icc (0:ℝ) (1/2), kA (s, t) * Gs t
      = ∫ t in Icc (0:ℝ) (1/2), (Icc (0:ℝ) (1/2 - s)).indicator Gs t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    obtain ⟨ht0, ht1⟩ := ht
    simp only [kA]
    by_cases h : s + t ≤ 1/2
    · have hm : t ∈ Icc (0:ℝ) (1/2 - s) := ⟨ht0, by linarith⟩
      rw [if_pos h, one_mul, indicator_of_mem hm]
    · have hm : t ∉ Icc (0:ℝ) (1/2 - s) := fun hm => h (by linarith [hm.2])
      rw [if_neg h, zero_mul, indicator_of_notMem hm]
  rw [hcongr, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc, max_self,
    min_eq_right (by linarith), integral_Gs _ (by linarith)]

lemma profile_phi (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2)) :
    ∫ t in Icc (0:ℝ) 1, kB (s, t) * gs0 t = phiE s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hcongr : ∫ t in Icc (0:ℝ) 1, kB (s, t) * gs0 t
      = ∫ t in Icc (0:ℝ) 1, (Ioc (2 * s) 1).indicator gs0 t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    obtain ⟨ht0, ht1⟩ := ht
    simp only [kB]
    by_cases h : 2 * s < t
    · have hm : t ∈ Ioc (2 * s) 1 := ⟨h, ht1⟩
      rw [if_pos h, one_mul, indicator_of_mem hm]
    · have hm : t ∉ Ioc (2 * s) 1 := fun hm => h hm.1
      rw [if_neg h, zero_mul, indicator_of_notMem hm]
  have hset : Icc (0:ℝ) 1 ∩ Ioc (2 * s) 1 = Ioc (2 * s) 1 := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, h2⟩
  rw [hcongr, setIntegral_indicator measurableSet_Ioc, hset, ← integral_Icc_eq_integral_Ioc,
    integral_gs0_tail s (by linarith)]

lemma profile_psi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ s in Icc (0:ℝ) (1/2), kB (s, t) * Gs s = psiE t := by
  obtain ⟨ht0, ht1⟩ := ht
  set m := min (1/2 : ℝ) (t/2) with hm
  have hm0 : 0 ≤ m := le_min (by norm_num) (by linarith)
  have hcongr : ∫ s in Icc (0:ℝ) (1/2), kB (s, t) * Gs s
      = ∫ s in Icc (0:ℝ) (1/2), (Ico (0:ℝ) m).indicator Gs s := by
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    obtain ⟨hs0, hs1⟩ := hs
    simp only [kB]
    by_cases h : 2 * s < t
    · have hmem : s ∈ Ico (0:ℝ) m := ⟨hs0, lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
      rw [if_pos h, one_mul, indicator_of_mem hmem]
    · have hmem : s ∉ Ico (0:ℝ) m := fun hmem => h (by
        have h2 := hmem.2; rw [hm, lt_min_iff] at h2; linarith [h2.2])
      rw [if_neg h, zero_mul, indicator_of_notMem hmem]
  have hset : Icc (0:ℝ) (1/2) ∩ Ico (0:ℝ) m = Ico (0:ℝ) m := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩
      have : m ≤ 1/2 := min_le_left _ _
      exact ⟨⟨h1, by linarith⟩, h1, h2⟩
  rw [hcongr, setIntegral_indicator measurableSet_Ico, hset, ← integral_Icc_eq_integral_Ico,
    integral_Gs m hm0]
  rfl

end L221
