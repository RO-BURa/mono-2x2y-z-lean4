/-
  Far221.LocalTools — generic tools for the local lemma: bathtub inequalities, block evaluation of
  the bilinear forms, and L¹ bounds for them.
-/
import Far221.LocalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Bathtub -/

/-- generic comparison: if `d ≥ m` on `S \ J`, `d ≤ m` on `J \ S` and `|S| = |J|`, then
`∫_J d ≤ ∫_S d`. -/
lemma bathtub_cmp {S J : Set ℝ} (hS : MeasurableSet S) (hJ : MeasurableSet J)
    (hSf : volume S ≠ ⊤) (hJf : volume J ≠ ⊤) (hvol : volume.real S = volume.real J)
    {d : ℝ → ℝ} (m : ℝ) (hSJ : ∀ x ∈ S \ J, m ≤ d x) (hJS : ∀ x ∈ J \ S, d x ≤ m)
    (hiS : IntegrableOn d S) (hiJ : IntegrableOn d J) :
    ∫ x in J, d x ≤ ∫ x in S, d x := by
  have e1 := integral_inter_add_sdiff hJ hiS
  have e2 := integral_inter_add_sdiff hS hiJ
  have v1 := measureReal_inter_add_sdiff (μ := volume) hJ hSf
  have v2 := measureReal_inter_add_sdiff (μ := volume) hS hJf
  have l1 : m * volume.real (S \ J) ≤ ∫ x in S \ J, d x := by
    have := setIntegral_mono_on (μ := volume) (integrableOn_const (C := m)
      (measure_ne_top_of_subset sdiff_subset hSf)) (hiS.mono_set sdiff_subset)
      (hS.diff hJ) hSJ
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have l2 : ∫ x in J \ S, d x ≤ m * volume.real (J \ S) := by
    have := setIntegral_mono_on (μ := volume) (hiJ.mono_set sdiff_subset) (integrableOn_const (C := m)
      (measure_ne_top_of_subset sdiff_subset hJf)) (hJ.diff hS) hJS
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  rw [Set.inter_comm] at e2 v2
  have hEq : volume.real (S \ J) = volume.real (J \ S) := by linarith [v1, v2, hvol]
  rw [hEq] at l1
  linarith [e1, e2, l1, l2]

lemma integral_lin_right (β m : ℝ) (hm : 0 ≤ m) : ∫ x in Icc β (β + m), (x - β) = m ^ 2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x => x) β, integral_id]
  ring

lemma integral_lin_left (β m : ℝ) (hm : 0 ≤ m) : ∫ x in Icc (β - m) β, (β - x) = m ^ 2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have : (fun x => β - x) = fun x => -(x - β) := by ext x; ring
  rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right (fun x => x) β,
    integral_id]
  ring

lemma bathtub_right {S : Set ℝ} (hS : MeasurableSet S) {β ρ : ℝ} (hsub : S ⊆ Icc β (β + ρ)) :
    (volume.real S) ^ 2 / 2 ≤ ∫ x in S, (x - β) := by
  set m := volume.real S with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hSf : volume S ≠ ⊤ := measure_ne_top_of_subset hsub (by simp)
  have hJv : volume.real (Icc β (β + m)) = m := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have cont : Continuous (fun x : ℝ => x - β) := by fun_prop
  have hiJ : IntegrableOn (fun x : ℝ => x - β) (Icc β (β + m)) := cont.integrableOn_Icc
  have hiS : IntegrableOn (fun x : ℝ => x - β) S :=
    (cont.integrableOn_Icc (a := β) (b := β + ρ)).mono_set hsub
  have key := bathtub_cmp hS measurableSet_Icc hSf (by simp) hJv.symm m
    (fun x hx => by
      have h1 := hsub hx.1
      have h2 : x ∉ Icc β (β + m) := hx.2
      simp only [mem_Icc, not_and, not_le] at h2
      linarith [h2 h1.1])
    (fun x hx => by have := hx.1; simp only [mem_Icc] at this; linarith [this.2]) hiS hiJ
  rw [integral_lin_right β m hm0] at key
  exact key

lemma bathtub_left {S : Set ℝ} (hS : MeasurableSet S) {β ρ : ℝ} (hsub : S ⊆ Icc (β - ρ) β) :
    (volume.real S) ^ 2 / 2 ≤ ∫ x in S, (β - x) := by
  set m := volume.real S with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hSf : volume S ≠ ⊤ := measure_ne_top_of_subset hsub (by simp)
  have hJv : volume.real (Icc (β - m) β) = m := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have cont : Continuous (fun x : ℝ => β - x) := by fun_prop
  have hiJ : IntegrableOn (fun x : ℝ => β - x) (Icc (β - m) β) := cont.integrableOn_Icc
  have hiS : IntegrableOn (fun x : ℝ => β - x) S :=
    (cont.integrableOn_Icc (a := β - ρ) (b := β)).mono_set hsub
  have key := bathtub_cmp hS measurableSet_Icc hSf (by simp) hJv.symm m
    (fun x hx => by
      have h1 := hsub hx.1
      have h2 : x ∉ Icc (β - m) β := hx.2
      simp only [mem_Icc, not_and, not_le] at h2
      by_contra hcon
      have : β - m ≤ x := by linarith
      linarith [h2 this, h1.2])
    (fun x hx => by have := hx.1; simp only [mem_Icc] at this; linarith [this.1]) hiS hiJ
  rw [integral_lin_left β m hm0] at key
  exact key

/-- zone version: a lower bound `κ (x − β)` on the right half gives `∫_S h ≥ κ |S|² / 2` -/
lemma zone_right {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) {β ρ κ : ℝ} (hκ : 0 ≤ κ)
    (hsub : S ⊆ Icc β (β + ρ)) (hint : IntegrableOn h S) (hb : ∀ x ∈ S, κ * (x - β) ≤ h x) :
    κ * (volume.real S) ^ 2 / 2 ≤ ∫ x in S, h x := by
  have cont : Continuous (fun x : ℝ => κ * (x - β)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => κ * (x - β)) S :=
    (cont.integrableOn_Icc (a := β) (b := β + ρ)).mono_set hsub
  have h1 := setIntegral_mono_on hi hint hS hb
  rw [integral_const_mul] at h1
  have h2 := bathtub_right hS hsub
  nlinarith

lemma zone_left {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) {β ρ κ : ℝ} (hκ : 0 ≤ κ)
    (hsub : S ⊆ Icc (β - ρ) β) (hint : IntegrableOn h S) (hb : ∀ x ∈ S, κ * (β - x) ≤ h x) :
    κ * (volume.real S) ^ 2 / 2 ≤ ∫ x in S, h x := by
  have cont : Continuous (fun x : ℝ => κ * (β - x)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => κ * (β - x)) S :=
    (cont.integrableOn_Icc (a := β - ρ) (b := β)).mono_set hsub
  have h1 := setIntegral_mono_on hi hint hS hb
  rw [integral_const_mul] at h1
  have h2 := bathtub_left hS hsub
  nlinarith

/-! ## Block evaluation and L¹ bounds for A and B -/

lemma A_block {f g : ℝ → ℝ} {P Q : Set ℝ} (hf : ∀ x, x ∉ P → f x = 0) (hg : ∀ x, x ∉ Q → g x = 0)
    (c : ℝ) (hk : ∀ s ∈ P, ∀ t ∈ Q, kA (s, t) = c) :
    A f g = c * ((∫ s in Icc (0:ℝ) (1/2), f s) * ∫ t in Icc (0:ℝ) (1/2), g t) := by
  unfold A SA
  have : ∀ p ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), kA p * (f p.1 * g p.2) = c * (f p.1 * g p.2) := by
    intro p _
    by_cases h1 : p.1 ∈ P
    · by_cases h2 : p.2 ∈ Q
      · rw [show p = (p.1, p.2) from rfl, hk _ h1 _ h2]
      · rw [hg _ h2]; ring
    · rw [hf _ h1]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) this, integral_const_mul,
    setIntegral_prod_mul]

lemma B_block {f g : ℝ → ℝ} {P Q : Set ℝ} (hf : ∀ x, x ∉ P → f x = 0) (hg : ∀ x, x ∉ Q → g x = 0)
    (c : ℝ) (hk : ∀ s ∈ P, ∀ t ∈ Q, kB (s, t) = c) :
    B f g = c * ((∫ s in Icc (0:ℝ) (1/2), f s) * ∫ t in Icc (0:ℝ) 1, g t) := by
  unfold B SB
  have : ∀ p ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1, kB p * (f p.1 * g p.2) = c * (f p.1 * g p.2) := by
    intro p _
    by_cases h1 : p.1 ∈ P
    · by_cases h2 : p.2 ∈ Q
      · rw [show p = (p.1, p.2) from rfl, hk _ h1 _ h2]
      · rw [hg _ h2]; ring
    · rw [hf _ h1]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) this, integral_const_mul,
    setIntegral_prod_mul]

lemma A_abs_le {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    |A f g| ≤ (∫ s in Icc (0:ℝ) (1/2), |f s|) * ∫ t in Icc (0:ℝ) (1/2), |g t| := by
  unfold A SA
  rw [← setIntegral_prod_mul]
  have hi := integrableOn_A hf hg
  calc |∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), kA p * (f p.1 * g p.2) ∂(volume.prod volume)|
      ≤ ∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), |kA p * (f p.1 * g p.2)| ∂(volume.prod volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2), |f p.1| * |g p.2| ∂(volume.prod volume) := by
        apply setIntegral_mono_on hi.abs
        · obtain ⟨C, hC⟩ := integrand_bdd (k := fun _ => 1) (fun _ => by simp) hf hg
          exact integrableOn_rect ((hf.meas.comp measurable_fst).abs.mul (hg.meas.comp measurable_snd).abs)
            (fun p => by simpa [abs_mul] using hC p) _ _ _ _
        · exact measurableSet_Icc.prod measurableSet_Icc
        · intro p _
          rw [abs_mul, abs_mul]
          have := abs_kA_le p
          nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2), mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2))]

lemma B_abs_le {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    |B f g| ≤ (∫ s in Icc (0:ℝ) (1/2), |f s|) * ∫ t in Icc (0:ℝ) 1, |g t| := by
  unfold B SB
  rw [← setIntegral_prod_mul]
  have hi := integrableOn_B hf hg
  calc |∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1, kB p * (f p.1 * g p.2) ∂(volume.prod volume)|
      ≤ ∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1, |kB p * (f p.1 * g p.2)| ∂(volume.prod volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1, |f p.1| * |g p.2| ∂(volume.prod volume) := by
        apply setIntegral_mono_on hi.abs
        · obtain ⟨C, hC⟩ := integrand_bdd (k := fun _ => 1) (fun _ => by simp) hf hg
          exact integrableOn_rect ((hf.meas.comp measurable_fst).abs.mul (hg.meas.comp measurable_snd).abs)
            (fun p => by simpa [abs_mul] using hC p) _ _ _ _
        · exact measurableSet_Icc.prod measurableSet_Icc
        · intro p _
          rw [abs_mul, abs_mul]
          have := abs_kB_le p
          nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2), mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2))]

lemma Good.abs' {f : ℝ → ℝ} (hf : Good f) : Good (fun x => |f x|) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  exact ⟨hf.meas.abs, ⟨C, hC0, fun x => by rw [abs_abs]; exact hC x⟩⟩

/-- L¹ norm of a flip indicator: ∫_D |1_S g| ≤ |S| when |g| ≤ 1 -/
lemma l1_indicator_le {g : ℝ → ℝ} (hg : Good g) (hg1 : ∀ x, |g x| ≤ 1) {S D : Set ℝ}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (hD : MeasurableSet D) :
    ∫ x in D, |S.indicator g x| ≤ volume.real S := by
  have e : (fun x => |S.indicator g x|) = S.indicator (fun x => |g x|) := by
    ext x; by_cases h : x ∈ S <;> simp [h]
  rw [e, setIntegral_indicator hS]
  have hDSf : volume (D ∩ S) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hSf
  calc ∫ x in D ∩ S, |g x| ≤ ∫ x in D ∩ S, (1:ℝ) :=
        setIntegral_mono_on (hg.abs'.integrableOn hDSf) (integrableOn_const hDSf) (hD.inter hS)
          (fun x _ => hg1 x)
    _ = volume.real (D ∩ S) := by simp
    _ ≤ volume.real S := measureReal_mono inter_subset_right hSf

end L221
