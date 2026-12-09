/-
  Far221.CellSum — bookkeeping for the cell inequality (stage 3): the sum over all cell pairs of the
  per-pair lower bounds equals 4·(C + Σ Qsp x x), and Σ Qsp x x is the certificate's xᵀQx.
-/
import Far221.CellMain

open MeasureTheory Set Finset

noncomputable section

namespace L221

/-! ## Sparse per-pair matrices -/

def δn (a b : ℕ) : ℚ := if a = b then 1 else 0

def Mpair (τ c d k l : ℕ) : ℚ :=
  δn (k % 44) c * δn (l % 44) d * (crossQ τ c d * inQ τ (l / 44))
    + δn (k % 44) c * δn (l % 44) c * dgC τ c d (k / 44) (l / 44)
    + δn (k % 44) d * δn (l % 44) d * dgD τ c d (k / 44) (l / 44)

/-! ### Collapsing sums over the 44 cells (over ℚ) -/

lemma sum44_delta {a : ℕ} (ha : a < 44) (f : ℕ → ℚ) :
    ∑ c ∈ range 44, δn a c * f c = f a := by
  simp only [δn, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [mem_range.mpr ha]

lemma sum44_delta' {a : ℕ} (ha : a < 44) (f : ℕ → ℚ) :
    ∑ c ∈ range 44, f c * δn a c = f a := by
  rw [← sum44_delta ha f]
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

lemma Mpair_sum (τ k l : ℕ) :
    ∑ c ∈ range 44, ∑ d ∈ range 44, Mpair τ c d k l
      = crossQ τ (k % 44) (l % 44) * inQ τ (l / 44)
        + if k % 44 = l % 44 then
            (∑ d ∈ range 44, dgC τ (k % 44) d (k / 44) (l / 44))
              + ∑ c ∈ range 44, dgD τ c (k % 44) (k / 44) (l / 44)
          else 0 := by
  have hk := Nat.mod_lt k (by norm_num : 44 > 0)
  have hl := Nat.mod_lt l (by norm_num : 44 > 0)
  unfold Mpair
  simp only [Finset.sum_add_distrib]
  -- part 1
  have p1 : ∑ c ∈ range 44, ∑ d ∈ range 44,
      δn (k % 44) c * δn (l % 44) d * (crossQ τ c d * inQ τ (l / 44))
      = crossQ τ (k % 44) (l % 44) * inQ τ (l / 44) := by
    have : ∀ c ∈ range 44, ∑ d ∈ range 44,
        δn (k % 44) c * δn (l % 44) d * (crossQ τ c d * inQ τ (l / 44))
        = δn (k % 44) c * (crossQ τ c (l % 44) * inQ τ (l / 44)) := by
      intro c _
      rw [← sum44_delta hl (fun d => δn (k % 44) c * (crossQ τ c d * inQ τ (l / 44)))]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sum44_delta hk]
  -- part 2
  have p2 : ∑ c ∈ range 44, ∑ d ∈ range 44,
      δn (k % 44) c * δn (l % 44) c * dgC τ c d (k / 44) (l / 44)
      = if k % 44 = l % 44 then ∑ d ∈ range 44, dgC τ (k % 44) d (k / 44) (l / 44) else 0 := by
    have : ∀ c ∈ range 44, ∑ d ∈ range 44,
        δn (k % 44) c * δn (l % 44) c * dgC τ c d (k / 44) (l / 44)
        = δn (k % 44) c * (δn (l % 44) c * ∑ d ∈ range 44, dgC τ c d (k / 44) (l / 44)) := by
      intro c _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sum44_delta hk]
    by_cases h : k % 44 = l % 44
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  -- part 3
  have p3 : ∑ c ∈ range 44, ∑ d ∈ range 44,
      δn (k % 44) d * δn (l % 44) d * dgD τ c d (k / 44) (l / 44)
      = if k % 44 = l % 44 then ∑ c ∈ range 44, dgD τ c (k % 44) (k / 44) (l / 44) else 0 := by
    rw [Finset.sum_comm]
    have : ∀ d ∈ range 44, ∑ c ∈ range 44,
        δn (k % 44) d * δn (l % 44) d * dgD τ c d (k / 44) (l / 44)
        = δn (k % 44) d * (δn (l % 44) d * ∑ c ∈ range 44, dgD τ c d (k / 44) (l / 44)) := by
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [Finset.sum_congr rfl this, sum44_delta hk]
    by_cases h : k % 44 = l % 44
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  rw [p1, p2, p3]
  split_ifs <;> ring

theorem Mpair_total {k l : ℕ} :
    ∑ τ ∈ range 3, ∑ c ∈ range 44, ∑ d ∈ range 44, Mpair τ c d k l = 4 * Qsp k l := by
  simp only [Mpair_sum]
  unfold Qsp
  ring

/-! ### Collapsing sums over the 88 cell means (over ℝ) -/

lemma sum88_delta {e : ℕ} (he : e < 44) (F : ℕ → ℝ) :
    ∑ k ∈ range 88, ((δn (k % 44) e : ℚ) : ℝ) * F k = F e + F (44 + e) := by
  rw [show range 88 = range (44 + 44) from rfl, Finset.sum_range_add]
  have h1 : ∀ k ∈ range 44, ((δn (k % 44) e : ℚ) : ℝ) * F k = if k = e then F k else 0 := by
    intro k hk
    rw [Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  have h2 : ∀ k ∈ range 44, ((δn ((44 + k) % 44) e : ℚ) : ℝ) * F (44 + k)
      = if k = e then F (44 + k) else 0 := by
    intro k hk
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [mem_range.mpr he]

lemma dsum_delta {e1 e2 : ℕ} (h1 : e1 < 44) (h2 : e2 < 44) (K : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ k ∈ range 88, ∑ l ∈ range 88,
        ((δn (k % 44) e1 : ℚ) : ℝ) * ((δn (l % 44) e2 : ℚ) : ℝ) * K (k / 44) (l / 44) * x k * x l
      = K 0 0 * x e1 * x e2 + K 0 1 * x e1 * x (44 + e2) + K 1 0 * x (44 + e1) * x e2
        + K 1 1 * x (44 + e1) * x (44 + e2) := by
  have d1 : e1 / 44 = 0 := Nat.div_eq_of_lt h1
  have d1' : (44 + e1) / 44 = 1 := by omega
  have d2 : e2 / 44 = 0 := Nat.div_eq_of_lt h2
  have d2' : (44 + e2) / 44 = 1 := by omega
  calc ∑ k ∈ range 88, ∑ l ∈ range 88,
        ((δn (k % 44) e1 : ℚ) : ℝ) * ((δn (l % 44) e2 : ℚ) : ℝ) * K (k / 44) (l / 44) * x k * x l
      = ∑ k ∈ range 88, ((δn (k % 44) e1 : ℚ) : ℝ) *
          ∑ l ∈ range 88, ((δn (l % 44) e2 : ℚ) : ℝ) * (K (k / 44) (l / 44) * x k * x l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
    _ = ∑ k ∈ range 88, ((δn (k % 44) e1 : ℚ) : ℝ) *
          (K (k / 44) 0 * x k * x e2 + K (k / 44) 1 * x k * x (44 + e2)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [sum88_delta h2, d2, d2']
    _ = _ := by
        rw [sum88_delta h1, d1, d1']
        ring

/-- the per-pair lower bound as a constant plus a quadratic form in the 88 cell means -/
theorem LB_matrix (τ : ℕ) {c d : ℕ} (hc : c < 44) (hd : d < 44) (x : ℕ → ℝ) :
    LBval τ c d (x c) (x (44 + c)) (x d) (x (44 + d))
      = (constPart τ c d : ℝ)
        + ∑ k ∈ range 88, ∑ l ∈ range 88, (Mpair τ c d k l : ℝ) * x k * x l := by
  have s1 := dsum_delta hc hd (fun _ q => ((crossQ τ c d : ℚ) : ℝ) * ((inQ τ q : ℚ) : ℝ)) x
  have s2 := dsum_delta hc hc (fun r1 r2 => ((dgC τ c d r1 r2 : ℚ) : ℝ)) x
  have s3 := dsum_delta hd hd (fun q1 q2 => ((dgD τ c d q1 q2 : ℚ) : ℝ)) x
  beta_reduce at s1 s2 s3
  have e : ∀ k l, (Mpair τ c d k l : ℝ) * x k * x l
      = ((δn (k % 44) c : ℚ) : ℝ) * ((δn (l % 44) d : ℚ) : ℝ)
          * (((crossQ τ c d : ℚ) : ℝ) * ((inQ τ (l / 44) : ℚ) : ℝ)) * x k * x l
        + ((δn (k % 44) c : ℚ) : ℝ) * ((δn (l % 44) c : ℚ) : ℝ)
          * ((dgC τ c d (k / 44) (l / 44) : ℚ) : ℝ) * x k * x l
        + ((δn (k % 44) d : ℚ) : ℝ) * ((δn (l % 44) d : ℚ) : ℝ)
          * ((dgD τ c d (k / 44) (l / 44) : ℚ) : ℝ) * x k * x l := by
    intro k l
    unfold Mpair; push_cast; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [s1, s2, s3]
  unfold LBval constPart dgC dgD inQ
  by_cases hτ : τ = 0
  · subst hτ; simp; ring
  · simp [hτ]; ring

end L221
