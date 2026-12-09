/-
  Far221.CellFinal — the cell inequality (stage 3) and the main theorem.
-/
import Far221.CellSum

open MeasureTheory Set Finset

noncomputable section

namespace L221

/-! ## Reordering finite sums -/

lemma sum3_comm {A B T : Finset ℕ} (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ c ∈ A, ∑ d ∈ B, ∑ τ ∈ T, f c d τ = ∑ τ ∈ T, ∑ c ∈ A, ∑ d ∈ B, f c d τ := by
  calc ∑ c ∈ A, ∑ d ∈ B, ∑ τ ∈ T, f c d τ = ∑ c ∈ A, ∑ τ ∈ T, ∑ d ∈ B, f c d τ :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma swap_out {A K L : Finset ℕ} (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ k ∈ K, ∑ l ∈ L, g a k l = ∑ k ∈ K, ∑ l ∈ L, ∑ a ∈ A, g a k l := by
  calc ∑ a ∈ A, ∑ k ∈ K, ∑ l ∈ L, g a k l = ∑ k ∈ K, ∑ a ∈ A, ∑ l ∈ L, g a k l := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

lemma sum_range3 (f : ℕ → ℝ) : ∑ τ ∈ range 3, f τ = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

/-! ## The sum of all per-pair lower bounds -/

theorem LB_total (x : ℕ → ℝ) :
    ∑ c ∈ range 44, ∑ d ∈ range 44,
        (LBval 0 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 1 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 2 c d (x c) (x (44 + c)) (x d) (x (44 + d)))
      = 4 * (Csp : ℝ) + 4 * ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp k l : ℝ) * x k * x l := by
  have h1 : ∀ c ∈ range 44, ∀ d ∈ range 44,
      LBval 0 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 1 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 2 c d (x c) (x (44 + c)) (x d) (x (44 + d))
        = ∑ τ ∈ range 3, ((constPart τ c d : ℝ)
            + ∑ k ∈ range 88, ∑ l ∈ range 88, (Mpair τ c d k l : ℝ) * x k * x l) := by
    intro c hc d hd
    rw [sum_range3]
    rw [LB_matrix 0 (mem_range.mp hc) (mem_range.mp hd), LB_matrix 1 (mem_range.mp hc) (mem_range.mp hd),
      LB_matrix 2 (mem_range.mp hc) (mem_range.mp hd)]
  rw [Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun d hd => h1 c hc d hd))]
  simp only [Finset.sum_add_distrib]
  rw [sum3_comm (fun c d τ => (constPart τ c d : ℝ)),
    sum3_comm (fun c d τ => ∑ k ∈ range 88, ∑ l ∈ range 88, (Mpair τ c d k l : ℝ) * x k * x l)]
  -- constant part
  have hC : ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, (constPart τ c d : ℝ) = 4 * (Csp : ℝ) := by
    unfold Csp; push_cast; ring
  -- quadratic part: move the (k, l) sums outward
  have hQ : ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44,
        ∑ k ∈ range 88, ∑ l ∈ range 88, (Mpair τ c d k l : ℝ) * x k * x l
      = ∑ k ∈ range 88, ∑ l ∈ range 88, ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44,
          (Mpair τ c d k l : ℝ) * x k * x l := by
    rw [Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun c _ =>
      swap_out (A := range 44) (K := range 88) (L := range 88)
        (fun d k l => (Mpair τ c d k l : ℝ) * x k * x l)))]
    rw [Finset.sum_congr rfl (fun τ _ =>
      swap_out (A := range 44) (K := range 88) (L := range 88)
        (fun c k l => ∑ d ∈ range 44, (Mpair τ c d k l : ℝ) * x k * x l))]
    exact swap_out (A := range 3) (K := range 88) (L := range 88)
      (fun τ k l => ∑ c ∈ range 44, ∑ d ∈ range 44, (Mpair τ c d k l : ℝ) * x k * x l)
  have hM : ∀ k l, ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, (Mpair τ c d k l : ℝ) * x k * x l
      = 4 * ((Qsp k l : ℝ) * x k * x l) := by
    intro k l
    have : ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, (Mpair τ c d k l : ℝ) * x k * x l
        = ((∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, Mpair τ c d k l : ℚ) : ℝ) * x k * x l := by
      push_cast
      simp only [Finset.sum_mul]
    rw [this, Mpair_total]; push_cast; ring
  rw [hC, hQ]
  simp only [hM, ← Finset.mul_sum]

/-! ## Symmetrisation and the certificate's quadratic form -/

theorem Qsp_qf (x : ℕ → ℝ) :
    ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp k l : ℝ) * x k * x l
      = ∑ k ∈ range 88, ∑ l ∈ range 88, (QmN k l : ℝ) * x k * x l := by
  have hswap : ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp k l : ℝ) * x k * x l
      = ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp l k : ℝ) * x k * x l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
  have hsum : ∑ k ∈ range 88, ∑ l ∈ range 88, ((Qsp k l : ℝ) + (Qsp l k : ℝ)) * x k * x l
      = ∑ k ∈ range 88, ∑ l ∈ range 88, 2 * ((QmN k l : ℝ) * x k * x l) := by
    refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => ?_))
    have := Qsp_sym (mem_range.mp hk) (mem_range.mp hl)
    have h' : (Qsp k l : ℝ) + (Qsp l k : ℝ) = 2 * (QmN k l : ℝ) := by exact_mod_cast this
    rw [h']; ring
  have hsplit : ∑ k ∈ range 88, ∑ l ∈ range 88, ((Qsp k l : ℝ) + (Qsp l k : ℝ)) * x k * x l
      = ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp k l : ℝ) * x k * x l
        + ∑ k ∈ range 88, ∑ l ∈ range 88, (Qsp l k : ℝ) * x k * x l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp only [← Finset.mul_sum] at hsum
  linarith

theorem qfX_eq (x : ℕ → ℝ) :
    Far221.qfX (fun i j => (Far221.Qm i j : ℝ)) (fun i : Fin 88 => x i.val)
      = ∑ k ∈ range 88, ∑ l ∈ range 88, (QmN k l : ℝ) * x k * x l := by
  unfold Far221.qfX
  show ∑ i : Fin 88, ∑ j : Fin 88, (QmN i.val j.val : ℝ) * x i.val * x j.val = _
  calc ∑ i : Fin 88, ∑ j : Fin 88, (QmN i.val j.val : ℝ) * x i.val * x j.val
      = ∑ i : Fin 88, ∑ l ∈ range 88, (QmN i.val l : ℝ) * x i.val * x l := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Fin.sum_univ_eq_sum_range (fun l => (QmN i.val l : ℝ) * x i.val * x l) 88
    _ = ∑ k ∈ range 88, ∑ l ∈ range 88, (QmN k l : ℝ) * x k * x l :=
        Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ range 88, (QmN k l : ℝ) * x k * x l) 88

/-! ## Means -/

variable {g0 g1 : ℝ → ℝ}

lemma int_gcol_Icc (hg : Col g0 g1) (r : ℕ) {c : ℕ} (hc : c < 44) :
    ∫ x in PR c..PR (c+1), gcol g0 g1 r x
      = ∫ x in Icc (PR c) (PR (c+1)), (if r = 0 then g0 else g1) x := by
  rw [intervalIntegral.integral_of_le (PR_lt hc).le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨(PR_range (k := c) (by omega)).1.trans hx.1,
    hx.2.trans (PR_range (k := c + 1) (by omega)).2⟩
  simp only [gcol, indicator_of_mem hx']

lemma mN_xN0 (hg : Col g0 g1) {c : ℕ} (hc : c < 44) : mN g0 g1 0 c = xN g0 g1 c := by
  unfold mN xN cm
  rw [if_pos hc, int_gcol_Icc hg 0 hc]
  simp

lemma mN_xN1 (hg : Col g0 g1) {c : ℕ} (hc : c < 44) : mN g0 g1 1 c = xN g0 g1 (44 + c) := by
  unfold mN xN cm
  rw [if_neg (by omega), int_gcol_Icc hg 1 hc, Nat.add_sub_cancel_left]
  simp

/-! ## The cell inequality -/

theorem cell_ineq : CellIneq := by
  intro g0 g1 hg
  rw [F_decomp hg]
  set x : ℕ → ℝ := xN g0 g1 with hx
  have hlow : ∑ c ∈ range 44, ∑ d ∈ range 44,
        (LBval 0 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 1 c d (x c) (x (44 + c)) (x d) (x (44 + d))
          + LBval 2 c d (x c) (x (44 + c)) (x d) (x (44 + d)))
      ≤ ∑ c ∈ range 44, ∑ d ∈ range 44, (SAf g0 g1 c d + 2 * SBf g0 g1 c d) := by
    refine Finset.sum_le_sum (fun c hc => Finset.sum_le_sum (fun d hd => ?_))
    have hc' := mem_range.mp hc
    have hd' := mem_range.mp hd
    rw [hx, ← mN_xN0 hg hc', ← mN_xN1 hg hc', ← mN_xN0 hg hd', ← mN_xN1 hg hd']
    have a := SA_ge hg hc' hd'
    have b1 := SB_ge hg (τ := 1) (by norm_num) (by norm_num) hc' hd'
    have b2 := SB_ge hg (τ := 2) (by norm_num) (by norm_num) hc' hd'
    linarith
  rw [LB_total x] at hlow
  have hq := Qsp_qf x
  have hqf := qfX_eq x
  have hxm : xm g0 g1 = fun i : Fin 88 => x i.val := rfl
  rw [hxm, hqf, ← hq, Csp_eq.symm]
  linarith

/-! ## The main theorem -/

/-- MAIN THEOREM: every measurable ±1 colouring of [0,1] (even and odd classes) has F ≥ 1/154,
i.e. at least n²/616 + O(n) monochromatic ordered solutions of 2x + 2y = z. -/
theorem main_theorem {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) : 1/154 ≤ F g0 g1 :=
  main_conditional cell_ineq hg

/-- the bound is attained by the colouring g* -/
theorem main_sharp : F gs0 gs1 = 1/154 := F_opt

end L221
