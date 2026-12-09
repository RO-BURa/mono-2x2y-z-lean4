/-
  Far221.CellMain — the cell inequality (stage 3) and the main theorem.
  F is decomposed into cell pairs, each pair is bounded below (Far221.CellBound), and the lower
  bounds are summed; the sum is exactly 1/8 + C + xᵀQx with the certificate's Q and C
  (kernel-checked in Far221.CellCheck).
-/
import Far221.CellBound

open MeasureTheory Set Finset

noncomputable section

namespace L221

variable {g0 g1 : ℝ → ℝ}

/-! ## Uncut pairs and the unified per-pair bound -/

lemma LBval_empty {τ c d : ℕ} (h : cls τ c d = 0) (X0 X1 Y0 Y1 : ℝ) :
    LBval τ c d X0 X1 Y0 Y1 = 0 := by
  simp [LBval, crossQ, constQ, lcQ, ecQ, ldQ, edQ, h]

lemma LBval_full {τ c d : ℕ} (h : cls τ c d = 1) (X0 X1 Y0 Y1 : ℝ) :
    LBval τ c d X0 X1 Y0 Y1 = (fullQ c d : ℝ) * ((X0 + X1) * (if τ = 0 then Y0 + Y1 else Y0)) := by
  simp [LBval, crossQ, constQ, lcQ, ecQ, ldQ, edQ, h]

def SAf (g0 g1 : ℝ → ℝ) (c d : ℕ) : ℝ :=
  A (ucell g0 g1 0 c) (ucell g0 g1 0 d) + A (ucell g0 g1 0 c) (ucell g0 g1 1 d)
    + A (ucell g0 g1 1 c) (ucell g0 g1 0 d) + A (ucell g0 g1 1 c) (ucell g0 g1 1 d)

def SBf (g0 g1 : ℝ → ℝ) (c d : ℕ) : ℝ :=
  B (ucell g0 g1 0 c) (ucell g0 g1 0 d) + B (ucell g0 g1 1 c) (ucell g0 g1 0 d)

theorem SA_ge (hg : Col g0 g1) {c d : ℕ} (hc : c < 44) (hd : d < 44) :
    LBval 0 c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d) ≤ SAf g0 g1 c d := by
  unfold SAf
  rcases cls_cases 0 c d with h | h | h
  · rw [LBval_empty h, A_empty 0 0 h, A_empty 0 1 h, A_empty 1 0 h, A_empty 1 1 h]; norm_num
  · rw [LBval_full h, A_full 0 0 hc hd h, A_full 0 1 hc hd h, A_full 1 0 hc hd h,
      A_full 1 1 hc hd h]
    apply le_of_eq
    simp only [fullQ, ite_true]; push_cast; ring
  · exact pair_xy hg hc hd h

theorem SB_ge (hg : Col g0 g1) {τ : ℕ} (hτ : τ ≠ 0) (hτ3 : τ < 3) {c d : ℕ} (hc : c < 44)
    (hd : d < 44) :
    LBval τ c d (mN g0 g1 0 c) (mN g0 g1 1 c) (mN g0 g1 0 d) (mN g0 g1 1 d) ≤ SBf g0 g1 c d := by
  unfold SBf
  rcases cls_cases τ c d with h | h | h
  · rw [LBval_empty h, B_empty hτ 0 0 hd h, B_empty hτ 1 0 hd h]; norm_num
  · rw [LBval_full h, B_full hτ 0 0 hc hd h, B_full hτ 1 0 hc hd h]
    apply le_of_eq
    simp only [fullQ, hτ, ite_false]; push_cast; ring
  · exact pair_xz hg hτ hτ3 hc hd h

/-! ## Decomposition of F into cell pairs -/

lemma Good.fsum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) :
    Good (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const 0
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [e]; exact (hf a).add ih

lemma A_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) {V : ℝ → ℝ}
    (hV : Good V) : A (fun x => ∑ i ∈ s, f i x) V = ∑ i ∈ s, A (f i) V := by
  unfold A
  rw [← integral_finsetSum s (fun i _ => integrableOn_A (hf i) hV)]
  congr 1; ext p
  rw [Finset.sum_mul, Finset.mul_sum]

lemma A_sum_right {ι : Type*} (s : Finset ι) {U : ℝ → ℝ} (hU : Good U) {f : ι → ℝ → ℝ}
    (hf : ∀ i, Good (f i)) : A U (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, A U (f i) := by
  unfold A
  rw [← integral_finsetSum s (fun i _ => integrableOn_A hU (hf i))]
  congr 1; ext p
  rw [Finset.mul_sum, Finset.mul_sum]

lemma B_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Good (f i)) {V : ℝ → ℝ}
    (hV : Good V) : B (fun x => ∑ i ∈ s, f i x) V = ∑ i ∈ s, B (f i) V := by
  unfold B
  rw [← integral_finsetSum s (fun i _ => integrableOn_B (hf i) hV)]
  congr 1; ext p
  rw [Finset.sum_mul, Finset.mul_sum]

lemma B_sum_right {ι : Type*} (s : Finset ι) {U : ℝ → ℝ} (hU : Good U) {f : ι → ℝ → ℝ}
    (hf : ∀ i, Good (f i)) : B U (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, B U (f i) := by
  unfold B
  rw [← integral_finsetSum s (fun i _ => integrableOn_B hU (hf i))]
  congr 1; ext p
  rw [Finset.mul_sum, Finset.mul_sum]

lemma F_gcol (hg : Col g0 g1) : F g0 g1 = F (gcol g0 g1 0) (gcol g0 g1 1) := by
  apply F_congr
  · intro x hx; simp [gcol, indicator_of_mem hx]
  · intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    simp [gcol, indicator_of_mem hx']

theorem F_decomp (hg : Col g0 g1) :
    F g0 g1 = 1/8 + 1/4 * ∑ c ∈ range 44, ∑ d ∈ range 44, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
  rw [F_gcol hg]
  unfold F
  set hcf : ℕ → ℝ → ℝ := fun c x => ucell g0 g1 0 c x + ucell g0 g1 1 c x with hhcf
  have ghc : ∀ c, Good (hcf c) := fun c => (good_ucell hg 0 c).add (good_ucell hg 1 c)
  have hG : (fun x => gcol g0 g1 0 x + gcol g0 g1 1 x) = fun x => ∑ c ∈ range 44, hcf c x := by
    ext x; rw [gcol_eq_sum 0 x, gcol_eq_sum 1 x, ← Finset.sum_add_distrib]
  have h0 : gcol g0 g1 0 = fun x => ∑ d ∈ range 44, ucell g0 g1 0 d x := funext (gcol_eq_sum 0)
  have gS : Good (fun x => ∑ c ∈ range 44, hcf c x) := Good.fsum _ ghc
  rw [hG, h0, A_sum_left _ ghc gS, B_sum_left _ ghc (Good.fsum _ (fun d => good_ucell hg 0 d))]
  have eA : ∀ c, A (hcf c) (fun x => ∑ c ∈ range 44, hcf c x) = ∑ d ∈ range 44, SAf g0 g1 c d := by
    intro c
    rw [A_sum_right _ (ghc c) ghc]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hhcf]
    simp only []
    rw [A_add_left (good_ucell hg 0 c) (good_ucell hg 1 c) ((good_ucell hg 0 d).add (good_ucell hg 1 d)),
      A_add_right (good_ucell hg 0 c) (good_ucell hg 0 d) (good_ucell hg 1 d),
      A_add_right (good_ucell hg 1 c) (good_ucell hg 0 d) (good_ucell hg 1 d)]
    unfold SAf; ring
  have eB : ∀ c, B (hcf c) (fun x => ∑ d ∈ range 44, ucell g0 g1 0 d x)
      = ∑ d ∈ range 44, SBf g0 g1 c d := by
    intro c
    rw [B_sum_right _ (ghc c) (fun d => good_ucell hg 0 d)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hhcf]
    simp only []
    rw [B_add_left (good_ucell hg 0 c) (good_ucell hg 1 c) (good_ucell hg 0 d)]
    rfl
  rw [Finset.sum_congr rfl (fun c _ => eA c), Finset.sum_congr rfl (fun c _ => eB c)]
  have hs : ∑ c ∈ range 44, ∑ d ∈ range 44, SAf g0 g1 c d
      + 2 * ∑ c ∈ range 44, ∑ d ∈ range 44, SBf g0 g1 c d
      = ∑ c ∈ range 44, ∑ d ∈ range 44, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hs]

end L221
