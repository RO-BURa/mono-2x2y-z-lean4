/-
  Far221.DiscUnord — the unordered count {x ≤ y}, the convention of De Loera et al.:
  every 2-colouring of [1, n] has at least n²/1232 − 4(n+1) such solutions, and `colStar` has at most
  n²/1232 + 7(n+1).
-/
import Far221.DiscUpper

namespace L221

/-- unordered monochromatic solutions: (x, y, z) ∈ [1, n]³ with x ≤ y, 2x + 2y = z, one colour -/
def monoUnord (n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ 2 * t.1 + 2 * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

/-- the set of all monochromatic ordered solutions -/
def monoSet (n : ℕ) (col : ℕ → Bool) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => 2 * t.1 + 2 * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)

lemma monoTriples_card (n : ℕ) (col : ℕ → Bool) : monoTriples n col = (monoSet n col).card := rfl

lemma monoUnord_card (n : ℕ) (col : ℕ → Bool) :
    monoUnord n col = ((monoSet n col).filter (fun t => t.1 ≤ t.2.1)).card := by
  unfold monoUnord monoSet
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro t _
  tauto

lemma swap_card (n : ℕ) (col : ℕ → Bool) :
    ((monoSet n col).filter (fun t => ¬ t.1 ≤ t.2.1)).card
      = ((monoSet n col).filter (fun t => t.1 < t.2.1)).card := by
  apply Finset.card_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, monoSet, Finset.mem_product, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨⟨hx, hy, hz⟩, he, hc1, hc2⟩, hlt⟩ := ht
    exact ⟨⟨⟨hy, hx, hz⟩, by omega, hc1.symm, hc1.trans hc2⟩, by omega⟩
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, monoSet, Finset.mem_product, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨⟨hx, hy, hz⟩, he, hc1, hc2⟩, hlt⟩ := ht
    exact ⟨⟨⟨hy, hx, hz⟩, by omega, hc1.symm, hc1.trans hc2⟩, by omega⟩
  · intro t _; rfl
  · intro t _; rfl

lemma le_split (n : ℕ) (col : ℕ → Bool) :
    ((monoSet n col).filter (fun t => t.1 ≤ t.2.1)).card
      = ((monoSet n col).filter (fun t => t.1 < t.2.1)).card
        + ((monoSet n col).filter (fun t => t.1 = t.2.1)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (monoSet n col).filter (fun t => t.1 ≤ t.2.1))
    (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : (monoSet n col).filter (fun t => t.1 ≤ t.2.1 ∧ t.1 < t.2.1)
      = (monoSet n col).filter (fun t => t.1 < t.2.1) :=
    Finset.filter_congr (fun t _ => by omega)
  have e2 : (monoSet n col).filter (fun t => t.1 ≤ t.2.1 ∧ ¬ t.1 < t.2.1)
      = (monoSet n col).filter (fun t => t.1 = t.2.1) :=
    Finset.filter_congr (fun t _ => by omega)
  rw [e1, e2] at h
  omega

/-- 2 · #unordered = #ordered + #diagonal -/
theorem unord_identity (n : ℕ) (col : ℕ → Bool) :
    2 * monoUnord n col = monoTriples n col + ((monoSet n col).filter (fun t => t.1 = t.2.1)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := monoSet n col) (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1)
  have h2 := swap_card n col
  have h3 := le_split n col
  rw [monoUnord_card, monoTriples_card]
  omega

lemma diag_le (n : ℕ) (col : ℕ → Bool) : ((monoSet n col).filter (fun t => t.1 = t.2.1)).card ≤ n := by
  calc _ ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card_of_injOn (fun t => t.1)
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, monoSet, Finset.mem_product,
            Finset.mem_Icc] at ht ⊢
          omega
        · intro t ht t' ht' he
          simp only [Finset.mem_coe, Finset.mem_filter, monoSet, Finset.mem_product,
            Finset.mem_Icc] at ht ht'
          simp only at he
          obtain ⟨a, b, c⟩ := t
          obtain ⟨a', b', c'⟩ := t'
          simp only at ht ht' he
          simp only [Prod.mk.injEq]
          omega
    _ = n := by simp

/-- the unordered version (convention of De Loera, Ventura, Wang, Wesley): n²/1232 + O(n) -/
theorem mono_2x2y_z_unordered (n : ℕ) :
    (∀ col : ℕ → Bool, (n : ℝ) ^ 2 / 1232 - 4 * (n + 1) ≤ (monoUnord n col : ℝ)) ∧
    (∃ col : ℕ → Bool, (monoUnord n col : ℝ) ≤ (n : ℝ) ^ 2 / 1232 + 7 * (n + 1)) := by
  constructor
  · intro col
    have h := disc_lower n col
    have e : (2 * monoUnord n col : ℝ)
        = monoTriples n col + ((monoSet n col).filter (fun t => t.1 = t.2.1)).card := by
      exact_mod_cast unord_identity n col
    have hd : (0:ℝ) ≤ ((monoSet n col).filter (fun t => t.1 = t.2.1)).card := Nat.cast_nonneg _
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · refine ⟨colStar n, ?_⟩
    have h := disc_upper n
    have e : (2 * monoUnord n (colStar n) : ℝ)
        = monoTriples n (colStar n) + ((monoSet n (colStar n)).filter (fun t => t.1 = t.2.1)).card := by
      exact_mod_cast unord_identity n (colStar n)
    have hd : (((monoSet n (colStar n)).filter (fun t => t.1 = t.2.1)).card : ℝ) ≤ n := by
      exact_mod_cast diag_le n (colStar n)
    linarith

end L221
