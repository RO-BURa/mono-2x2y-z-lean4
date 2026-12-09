/-
  Far221.Disc — the discrete problem (stage 4, part 1):
  counting monochromatic ordered solutions of 2x + 2y = z in [1, n]³ and rewriting the count through
  the ±1 identity [a = b = c] = (1 + ab + ac + bc)/4.
-/
import Far221.CellFinal

open Finset

noncomputable section

namespace L221

/-- ordered monochromatic solutions (x, y, z) ∈ [1, n]³ of 2x + 2y = z -/
def monoTriples (n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => 2 * t.1 + 2 * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

/-- solutions as pairs (z = 2x + 2y is determined) -/
def solS (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter (fun p => 2 * p.1 + 2 * p.2 ≤ n)

def monoPairs (n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((solS n).filter (fun p => col p.1 = col p.2 ∧ col p.2 = col (2 * p.1 + 2 * p.2))).card

lemma monoTriples_eq (n : ℕ) (col : ℕ → Bool) : monoTriples n col = monoPairs n col := by
  unfold monoTriples monoPairs solS
  symm
  apply Finset.card_bij (fun p _ => (p.1, p.2, 2 * p.1 + 2 * p.2))
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h⟩, c1, c2⟩ := hp
    exact ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨by omega, h⟩⟩, trivial, c1, c2⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · intro t ht
    simp only [mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, hz, d1, d2⟩ := ht
    refine ⟨(t.1, t.2.1), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, by omega⟩, d1, by rw [hz]; exact d2⟩
    · ext
      · rfl
      · rfl
      · exact hz

/-- ±1 value of a colour -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]
lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]

lemma mono_ind (a b c : Bool) :
    (if a = b ∧ b = c then (1:ℝ) else 0) = (1 + sg a * sg b + sg a * sg c + sg b * sg c) / 4 := by
  cases a <;> cases b <;> cases c <;> norm_num [sg]

lemma monoPairs_sum (n : ℕ) (col : ℕ → Bool) :
    (monoPairs n col : ℝ) = ∑ p ∈ solS n, (1 + sg (col p.1) * sg (col p.2)
      + sg (col p.1) * sg (col (2 * p.1 + 2 * p.2)) + sg (col p.2) * sg (col (2 * p.1 + 2 * p.2))) / 4 := by
  unfold monoPairs
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl (fun p _ => mono_ind _ _ _)

lemma sum_swap_yz (n : ℕ) (col : ℕ → Bool) :
    ∑ p ∈ solS n, sg (col p.2) * sg (col (2 * p.1 + 2 * p.2))
      = ∑ p ∈ solS n, sg (col p.1) * sg (col (2 * p.1 + 2 * p.2)) := by
  apply Finset.sum_nbij' Prod.swap Prod.swap
  · intro p hp
    simp only [solS, mem_filter, mem_product, mem_Icc] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · intro p hp
    simp only [solS, mem_filter, mem_product, mem_Icc] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · intro p _; simp
  · intro p _; simp
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show 2 * p.2 + 2 * p.1 = 2 * p.1 + 2 * p.2 by ring]

/-- the count through the three basic sums -/
theorem monoPairs_split (n : ℕ) (col : ℕ → Bool) :
    (monoPairs n col : ℝ) = (∑ p ∈ solS n, (1:ℝ)) / 4
      + (∑ p ∈ solS n, sg (col p.1) * sg (col p.2)) / 4
      + (∑ p ∈ solS n, sg (col p.1) * sg (col (2 * p.1 + 2 * p.2))) / 2 := by
  rw [monoPairs_sum, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib]
  rw [sum_swap_yz]
  ring

end L221
