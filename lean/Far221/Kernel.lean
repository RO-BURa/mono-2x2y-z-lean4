/-
  Far221.Kernel — the same stage-1 theorem as Far221.Main, but every numerical check is done by
  `decide +kernel`, i.e. by Lean's trusted kernel alone (no `native_decide`, no compiler in the
  trusted base).  To make kernel evaluation fast, the big positive-semidefiniteness check uses
  (i) symmetry of R, (ii) per-row lists of the triangle multipliers, (iii) integer arithmetic for L Lᵀ.
  Each of these reformulations is proved equal to the original definitions.
-/
import Far221.Data
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace Far221

variable {n : ℕ}

/-! ### Fast evaluation of the triangle part -/

def Tri.hasIdx (t : Tri n) (i : Fin n) : Bool := (i == t.p) || (i == t.q) || (i == t.r)

def Tri.touches (t : Tri n) (i j : Fin n) : Bool := t.hasIdx i && t.hasIdx j

lemma Tri.mat_eq_zero (t : Tri n) (i j : Fin n) (h : t.touches i j = false) : t.mat i j = 0 := by
  unfold Tri.touches Tri.hasIdx at h
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold Tri.mat
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> simp [h1, h2, h3]

lemma Tri.mat_symm (t : Tri n) (i j : Fin n) : t.mat i j = t.mat j i := by
  unfold Tri.mat
  have e1 : ∀ a b c d : Fin n, ((a = c ∧ b = d) ↔ (b = d ∧ a = c)) := fun _ _ _ _ => and_comm
  simp only [e1 j i]
  ring

lemma sum_map_filter_of_zero {α : Type*} (l : List α) (P : α → Bool) (f : α → ℚ)
    (hf : ∀ a, P a = false → f a = 0) : (l.map f).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : P a = true
    · simp [List.filter_cons, ha, ih]
    · have hb : P a = false := by simpa using ha
      simp [List.filter_cons, hb, hf a hb, ih]

lemma filter_filter_of_imp {α : Type*} (l : List α) (P Q : α → Bool)
    (h : ∀ a, Q a = true → P a = true) : (l.filter P).filter Q = l.filter Q := by
  rw [List.filter_filter]
  congr 1; funext a
  by_cases hq : Q a = true
  · simp [hq, h a hq]
  · simp at hq; simp [hq]

def TSrow (rows : Fin n → List (Tri n)) (i j : Fin n) : ℚ :=
  (((rows i).filter (fun t => t.touches i j)).map (fun t => t.v * t.mat i j)).sum

lemma TS_eq_TSrow (ts : List (Tri n)) (rows : Fin n → List (Tri n))
    (hrows : ∀ i, rows i = ts.filter (fun t => t.hasIdx i)) (i j : Fin n) :
    (ts.map (fun t => t.v * t.mat i j)).sum = TSrow rows i j := by
  unfold TSrow
  rw [hrows i, filter_filter_of_imp ts (fun t => t.hasIdx i) (fun t => t.touches i j)
    (fun t h => by unfold Tri.touches at h; simp only [Bool.and_eq_true] at h; exact h.1)]
  exact sum_map_filter_of_zero ts _ _ (fun t ht => by rw [Tri.mat_eq_zero t i j ht, mul_zero])

/-! ### Integer form of L Lᵀ (one pass over two rows) -/

def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

lemma sum_getD_mul_eq_dotL : ∀ (m : ℕ) (a b : List ℤ), a.length = m → b.length = m →
    ∑ k : Fin m, a.getD k.val 0 * b.getD k.val 0 = dotL a b
  | 0, a, b, ha, hb => by
    rw [List.length_eq_zero_iff] at ha hb; subst ha; subst hb; simp [dotL]
  | m + 1, a, b, ha, hb => by
    match a, b, ha, hb with
    | x :: a', y :: b', ha, hb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [sum_getD_mul_eq_dotL m a' b' ha hb, dotL]

theorem k_Llen : ∀ i : Fin 88, (Lnum.getD i.val []).length = 88 := by decide +kernel

lemma LL_eq (i j : Fin 88) :
    ∑ k, Lm i k * Lm j k = (dotL (Lnum.getD i.val []) (Lnum.getD j.val []) : ℚ) / 2 ^ 80 := by
  rw [← sum_getD_mul_eq_dotL 88 _ _ (k_Llen i) (k_Llen j)]
  push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold Lm Lz; ring

/-! ### The fast residual matrix -/

def Rfast (i j : Fin 88) : ℚ :=
  scale * (Qm i j + (if i = j then muv i else 0) + zeta * (wv i * wv j) - TSrow rowTris i j)
    - (dotL (Lnum.getD i.val []) (Lnum.getD j.val []) : ℚ) / 2 ^ 80

end Far221
