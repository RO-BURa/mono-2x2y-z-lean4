/-
  Far221.LocalExp — the exact expansion of F around the optimal colouring:
     F(g) = F(g*) + ∫_{σ0} h0 + ∫_{σ1} h1 + Q(u),
  where σ0, σ1 are the sets where g differs from g* (even / odd numbers), u = g*·1_σ.
-/
import Far221.LocalCalc

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Perturbations of the optimal colouring -/

def u0 (σ0 : Set ℝ) (x : ℝ) : ℝ := σ0.indicator gs0 x
def u1 (σ1 : Set ℝ) (x : ℝ) : ℝ := σ1.indicator gs1 x
/-- the colouring obtained from g* by flipping on σ0 (even) and σ1 (odd) -/
def g0f (σ0 : Set ℝ) (x : ℝ) : ℝ := gs0 x - 2 * u0 σ0 x
def g1f (σ1 : Set ℝ) (x : ℝ) : ℝ := gs1 x - 2 * u1 σ1 x
def Uf (σ0 σ1 : Set ℝ) (x : ℝ) : ℝ := u0 σ0 x + u1 σ1 x
def Qf (σ0 σ1 : Set ℝ) : ℝ := A (Uf σ0 σ1) (Uf σ0 σ1) + 2 * B (Uf σ0 σ1) (u0 σ0)

def hA (x : ℝ) : ℝ := PhiE (1/2 - x) + phiE x
/-- first variation, even numbers -/
def h0 (x : ℝ) : ℝ := -gs0 x * ((Icc (0:ℝ) (1/2)).indicator hA x + psiE x)
/-- first variation, odd numbers -/
def h1 (x : ℝ) : ℝ := -gs1 x * hA x

lemma good_u0 {σ0 : Set ℝ} (h : MeasurableSet σ0) : Good (u0 σ0) := good_gs0.indicator h
lemma good_u1 {σ1 : Set ℝ} (h : MeasurableSet σ1) : Good (u1 σ1) := good_gs1.indicator h
lemma good_Uf {σ0 σ1 : Set ℝ} (h0 : MeasurableSet σ0) (h1 : MeasurableSet σ1) : Good (Uf σ0 σ1) :=
  (good_u0 h0).add (good_u1 h1)

lemma continuous_PhiE : Continuous PhiE := by unfold PhiE; fun_prop
lemma continuous_phiE : Continuous phiE := by unfold phiE; fun_prop
lemma continuous_psiE : Continuous psiE := by unfold psiE; exact continuous_PhiE.comp (by fun_prop)
lemma continuous_hA : Continuous hA := by
  unfold hA; exact (continuous_PhiE.comp (by fun_prop)).add continuous_phiE

/-! ## The linear terms as 1D integrals -/

lemma A_Uf_Gs {σ0 σ1 : Set ℝ} (h0 : MeasurableSet σ0) (h1 : MeasurableSet σ1) :
    A (Uf σ0 σ1) Gs = ∫ s in Icc (0:ℝ) (1/2), Uf σ0 σ1 s * PhiE (1/2 - s) := by
  rw [A_iter (good_Uf h0 h1) good_Gs]
  exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_a s hs])

lemma B_Uf_gs0 {σ0 σ1 : Set ℝ} (h0 : MeasurableSet σ0) (h1 : MeasurableSet σ1) :
    B (Uf σ0 σ1) gs0 = ∫ s in Icc (0:ℝ) (1/2), Uf σ0 σ1 s * phiE s := by
  rw [B_iter_left (good_Uf h0 h1) good_gs0]
  exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_phi s hs])

lemma B_Gs_u0 {σ0 : Set ℝ} (h0 : MeasurableSet σ0) :
    B Gs (u0 σ0) = ∫ t in Icc (0:ℝ) 1, u0 σ0 t * psiE t := by
  rw [B_iter_right good_Gs (good_u0 h0)]
  exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [profile_psi t ht])

lemma linear_part {σ0 σ1 : Set ℝ} (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1)
    (hs0 : σ0 ⊆ Icc 0 1) (hs1 : σ1 ⊆ Icc 0 (1/2)) :
    -A (Uf σ0 σ1) Gs - B (Uf σ0 σ1) gs0 - B Gs (u0 σ0)
      = (∫ x in σ0, h0 x) + ∫ x in σ1, h1 x := by
  rw [A_Uf_Gs h0m h1m, B_Uf_gs0 h0m h1m, B_Gs_u0 h0m]
  have cI : IsCompact (Icc (0:ℝ) (1/2)) := isCompact_Icc
  have cI1 : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have iU : IntegrableOn (Uf σ0 σ1) (Icc (0:ℝ) (1/2)) := (good_Uf h0m h1m).integrableOn (by simp)
  have iu0 : IntegrableOn (u0 σ0) (Icc (0:ℝ) (1/2)) := (good_u0 h0m).integrableOn (by simp)
  have iu1 : IntegrableOn (u1 σ1) (Icc (0:ℝ) (1/2)) := (good_u1 h1m).integrableOn (by simp)
  have iu0' : IntegrableOn (u0 σ0) (Icc (0:ℝ) 1) := (good_u0 h0m).integrableOn (by simp)
  have j1 : IntegrableOn (fun s => Uf σ0 σ1 s * PhiE (1/2 - s)) (Icc (0:ℝ) (1/2)) :=
    iU.mul_continuousOn ((continuous_PhiE.comp (by fun_prop)).continuousOn) cI
  have j2 : IntegrableOn (fun s => Uf σ0 σ1 s * phiE s) (Icc (0:ℝ) (1/2)) :=
    iU.mul_continuousOn continuous_phiE.continuousOn cI
  -- combine the two integrals over [0,1/2]
  have e1 : (∫ s in Icc (0:ℝ) (1/2), Uf σ0 σ1 s * PhiE (1/2 - s))
      + (∫ s in Icc (0:ℝ) (1/2), Uf σ0 σ1 s * phiE s)
      = (∫ s in Icc (0:ℝ) (1/2), u0 σ0 s * hA s) + ∫ s in Icc (0:ℝ) (1/2), u1 σ1 s * hA s := by
    rw [← integral_add j1 j2]
    have k0 : IntegrableOn (fun s => u0 σ0 s * hA s) (Icc (0:ℝ) (1/2)) :=
      iu0.mul_continuousOn continuous_hA.continuousOn cI
    have k1 : IntegrableOn (fun s => u1 σ1 s * hA s) (Icc (0:ℝ) (1/2)) :=
      iu1.mul_continuousOn continuous_hA.continuousOn cI
    rw [← integral_add k0 k1]
    congr 1; ext s; unfold Uf hA; ring
  -- the odd part
  have e2 : ∫ s in Icc (0:ℝ) (1/2), u1 σ1 s * hA s = ∫ s in σ1, gs1 s * hA s := by
    have : (fun s => u1 σ1 s * hA s) = σ1.indicator (fun s => gs1 s * hA s) := by
      ext s; unfold u1; by_cases h : s ∈ σ1 <;> simp [h]
    rw [this, setIntegral_indicator h1m, Set.inter_eq_right.mpr hs1]
  -- the even part
  have e3 : (∫ s in Icc (0:ℝ) (1/2), u0 σ0 s * hA s) + ∫ t in Icc (0:ℝ) 1, u0 σ0 t * psiE t
      = ∫ x in σ0, gs0 x * ((Icc (0:ℝ) (1/2)).indicator hA x + psiE x) := by
    have f1 : (fun s => u0 σ0 s * hA s) = σ0.indicator (fun s => gs0 s * hA s) := by
      ext s; unfold u0; by_cases h : s ∈ σ0 <;> simp [h]
    have f2 : (fun s => u0 σ0 s * psiE s) = σ0.indicator (fun s => gs0 s * psiE s) := by
      ext s; unfold u0; by_cases h : s ∈ σ0 <;> simp [h]
    rw [f1, f2, setIntegral_indicator h0m, setIntegral_indicator h0m,
      Set.inter_eq_right.mpr hs0]
    -- ∫_{[0,1/2] ∩ σ0} gs0 hA = ∫_{σ0} gs0 · 1_{[0,1/2]} hA
    have f3 : ∫ s in Icc (0:ℝ) (1/2) ∩ σ0, gs0 s * hA s
        = ∫ s in σ0, (Icc (0:ℝ) (1/2)).indicator (fun s => gs0 s * hA s) s := by
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_comm]
    rw [f3]
    have iσ0 : volume σ0 ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hs0)
    have m1 : IntegrableOn (fun s => gs0 s * hA s) (Icc (0:ℝ) 1) :=
      (good_gs0.integrableOn (by simp)).mul_continuousOn continuous_hA.continuousOn cI1
    have m2 : IntegrableOn (fun s => gs0 s * psiE s) (Icc (0:ℝ) 1) :=
      (good_gs0.integrableOn (by simp)).mul_continuousOn continuous_psiE.continuousOn cI1
    have m1' : IntegrableOn ((Icc (0:ℝ) (1/2)).indicator (fun s => gs0 s * hA s)) σ0 :=
      (m1.indicator measurableSet_Icc).mono_set hs0
    rw [← integral_add m1' (m2.mono_set hs0)]
    refine setIntegral_congr_fun h0m (fun x _ => ?_)
    by_cases hx : x ∈ Icc (0:ℝ) (1/2)
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx]; ring
  -- assemble
  have iσ0 : volume σ0 ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hs0)
  have e4 : ∫ x in σ0, h0 x = -∫ x in σ0, gs0 x * ((Icc (0:ℝ) (1/2)).indicator hA x + psiE x) := by
    rw [← integral_neg]; congr 1; ext x; unfold h0; ring
  have e5 : ∫ x in σ1, h1 x = -∫ x in σ1, gs1 x * hA x := by
    rw [← integral_neg]; congr 1; ext x; unfold h1; ring
  rw [e4, e5, ← e3, ← e2]
  linarith [e1]

/-! ## The expansion identity -/

theorem expansion {σ0 σ1 : Set ℝ} (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1)
    (hs0 : σ0 ⊆ Icc 0 1) (hs1 : σ1 ⊆ Icc 0 (1/2)) :
    F (g0f σ0) (g1f σ1) = F gs0 gs1 + (∫ x in σ0, h0 x) + (∫ x in σ1, h1 x) + Qf σ0 σ1 := by
  have gU := good_Uf h0m h1m
  have gu0 := good_u0 h0m
  have eG : (fun x => g0f σ0 x + g1f σ1 x) = fun x => 1 * Gs x + (-2) * Uf σ0 σ1 x := by
    ext x; unfold g0f g1f Gs Uf; ring
  have eG0 : (fun x => gs0 x + gs1 x) = Gs := rfl
  have eg0 : g0f σ0 = fun x => 1 * gs0 x + (-2) * u0 σ0 x := by ext x; unfold g0f; ring
  have gG : Good (fun x => 1 * Gs x + (-2) * Uf σ0 σ1 x) :=
    (good_Gs.const_mul 1).add (gU.const_mul (-2))
  unfold F
  rw [eG, eG0, eg0]
  rw [A_lin_left good_Gs gU gG, A_lin_right good_Gs good_Gs gU, A_lin_right gU good_Gs gU,
    B_lin_left good_Gs gU ((good_gs0.const_mul 1).add (gu0.const_mul (-2))),
    B_lin_right good_Gs good_gs0 gu0, B_lin_right gU good_gs0 gu0, A_symm Gs (Uf σ0 σ1)]
  have hlin := linear_part h0m h1m hs0 hs1
  unfold Qf
  linarith [hlin]

end L221
