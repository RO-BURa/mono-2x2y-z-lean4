/-
  Far221.LocalQuad — zones around the zeros of h, and the quadratic term Q(u) split into its
  near-zone part (evaluated exactly) and the rest (bounded in L¹).
-/
import Far221.LocalTools

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Zones -/

def Za : Set ℝ := Icc (16/231) (32/231)
def Zc : Set ℝ := Icc (104/231) (148/231)
def Zb : Set ℝ := Icc (18/231) (42/231)
def Zd : Set ℝ := Icc (207/462) (1/2)

lemma mZa : MeasurableSet Za := measurableSet_Icc
lemma mZb : MeasurableSet Zb := measurableSet_Icc
lemma mZc : MeasurableSet Zc := measurableSet_Icc
lemma mZd : MeasurableSet Zd := measurableSet_Icc

/-! ## Pieces of the flip functions -/

def ua (σ0 : Set ℝ) : ℝ → ℝ := (σ0 ∩ Za).indicator gs0
def uc (σ0 : Set ℝ) : ℝ → ℝ := (σ0 ∩ Zc).indicator gs0
def ub (σ1 : Set ℝ) : ℝ → ℝ := (σ1 ∩ Zb).indicator gs1
def ud (σ1 : Set ℝ) : ℝ → ℝ := (σ1 ∩ Zd).indicator gs1
def u0F (σ0 : Set ℝ) : ℝ → ℝ := (σ0 \ (Za ∪ Zc)).indicator gs0
def u1F (σ1 : Set ℝ) : ℝ → ℝ := (σ1 \ (Zb ∪ Zd)).indicator gs1
def UN (σ0 σ1 : Set ℝ) (x : ℝ) : ℝ := ua σ0 x + uc σ0 x + ub σ1 x + ud σ1 x
def UF (σ0 σ1 : Set ℝ) (x : ℝ) : ℝ := u0F σ0 x + u1F σ1 x
def u0N (σ0 : Set ℝ) (x : ℝ) : ℝ := ua σ0 x + uc σ0 x

variable {σ0 σ1 : Set ℝ}

lemma u0_split (x : ℝ) : u0 σ0 x = u0N σ0 x + u0F σ0 x := by
  unfold u0 u0N ua uc u0F
  by_cases h : x ∈ σ0
  · by_cases ha : x ∈ Za
    · have hc : x ∉ Zc := fun hc => by
        have h1 := (show x ∈ Icc (16/231:ℝ) (32/231) from ha).2
        have h2 := (show x ∈ Icc (104/231:ℝ) (148/231) from hc).1
        linarith
      rw [indicator_of_mem h, indicator_of_mem (show x ∈ σ0 ∩ Za from ⟨h, ha⟩),
        indicator_of_notMem (show x ∉ σ0 ∩ Zc from fun hh => hc hh.2),
        indicator_of_notMem (show x ∉ σ0 \ (Za ∪ Zc) from fun hh => hh.2 (Or.inl ha))]; ring
    · by_cases hc : x ∈ Zc
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ σ0 ∩ Za from fun hh => ha hh.2),
          indicator_of_mem (show x ∈ σ0 ∩ Zc from ⟨h, hc⟩),
          indicator_of_notMem (show x ∉ σ0 \ (Za ∪ Zc) from fun hh => hh.2 (Or.inr hc))]; ring
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ σ0 ∩ Za from fun hh => ha hh.2),
          indicator_of_notMem (show x ∉ σ0 ∩ Zc from fun hh => hc hh.2),
          indicator_of_mem (show x ∈ σ0 \ (Za ∪ Zc) from ⟨h, fun hh => hh.elim ha hc⟩)]; ring
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ σ0 ∩ Za from fun hh => h hh.1),
      indicator_of_notMem (show x ∉ σ0 ∩ Zc from fun hh => h hh.1),
      indicator_of_notMem (show x ∉ σ0 \ (Za ∪ Zc) from fun hh => h hh.1)]; ring

lemma u1_split (x : ℝ) : u1 σ1 x = ub σ1 x + ud σ1 x + u1F σ1 x := by
  unfold u1 ub ud u1F
  by_cases h : x ∈ σ1
  · by_cases hb : x ∈ Zb
    · have hd : x ∉ Zd := fun hd => by
        have h1 := (show x ∈ Icc (18/231:ℝ) (42/231) from hb).2
        have h2 := (show x ∈ Icc (207/462:ℝ) (1/2) from hd).1
        linarith
      rw [indicator_of_mem h, indicator_of_mem (show x ∈ σ1 ∩ Zb from ⟨h, hb⟩),
        indicator_of_notMem (show x ∉ σ1 ∩ Zd from fun hh => hd hh.2),
        indicator_of_notMem (show x ∉ σ1 \ (Zb ∪ Zd) from fun hh => hh.2 (Or.inl hb))]; ring
    · by_cases hd : x ∈ Zd
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ σ1 ∩ Zb from fun hh => hb hh.2),
          indicator_of_mem (show x ∈ σ1 ∩ Zd from ⟨h, hd⟩),
          indicator_of_notMem (show x ∉ σ1 \ (Zb ∪ Zd) from fun hh => hh.2 (Or.inr hd))]; ring
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ σ1 ∩ Zb from fun hh => hb hh.2),
          indicator_of_notMem (show x ∉ σ1 ∩ Zd from fun hh => hd hh.2),
          indicator_of_mem (show x ∈ σ1 \ (Zb ∪ Zd) from ⟨h, fun hh => hh.elim hb hd⟩)]; ring
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ σ1 ∩ Zb from fun hh => h hh.1),
      indicator_of_notMem (show x ∉ σ1 ∩ Zd from fun hh => h hh.1),
      indicator_of_notMem (show x ∉ σ1 \ (Zb ∪ Zd) from fun hh => h hh.1)]; ring

lemma Uf_split (x : ℝ) : Uf σ0 σ1 x = UN σ0 σ1 x + UF σ0 σ1 x := by
  unfold Uf UN UF; rw [u0_split, u1_split]; unfold u0N; ring

/-! ## Goodness -/

section good
variable (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1)
include h0m h1m

lemma good_ua : Good (ua σ0) := good_gs0.indicator (h0m.inter mZa)
lemma good_uc : Good (uc σ0) := good_gs0.indicator (h0m.inter mZc)
lemma good_ub : Good (ub σ1) := good_gs1.indicator (h1m.inter mZb)
lemma good_ud : Good (ud σ1) := good_gs1.indicator (h1m.inter mZd)
lemma good_u0F : Good (u0F σ0) := good_gs0.indicator (h0m.diff (mZa.union mZc))
lemma good_u1F : Good (u1F σ1) := good_gs1.indicator (h1m.diff (mZb.union mZd))
lemma good_UN : Good (UN σ0 σ1) :=
  (((good_ua h0m h1m).add (good_uc h0m h1m)).add (good_ub h0m h1m)).add (good_ud h0m h1m)
lemma good_UF : Good (UF σ0 σ1) := (good_u0F h0m h1m).add (good_u1F h0m h1m)
lemma good_u0N : Good (u0N σ0) := (good_ua h0m h1m).add (good_uc h0m h1m)
end good

/-! ## Additivity in each slot -/

lemma A_add_left {f g V : ℝ → ℝ} (hf : Good f) (hg : Good g) (hV : Good V) :
    A (fun x => f x + g x) V = A f V + A g V := by
  have := A_lin_left hf hg hV 1 1; simp only [one_mul] at this; exact this
lemma A_add_right {U f g : ℝ → ℝ} (hU : Good U) (hf : Good f) (hg : Good g) :
    A U (fun x => f x + g x) = A U f + A U g := by
  have := A_lin_right hU hf hg 1 1; simp only [one_mul] at this; exact this
lemma B_add_left {f g V : ℝ → ℝ} (hf : Good f) (hg : Good g) (hV : Good V) :
    B (fun x => f x + g x) V = B f V + B g V := by
  have := B_lin_left hf hg hV 1 1; simp only [one_mul] at this; exact this
lemma B_add_right {U f g : ℝ → ℝ} (hU : Good U) (hf : Good f) (hg : Good g) :
    B U (fun x => f x + g x) = B U f + B U g := by
  have := B_lin_right hU hf hg 1 1; simp only [one_mul] at this; exact this

/-! ## Splitting Q -/

lemma Q_split (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1) :
    Qf σ0 σ1 = (A (UN σ0 σ1) (UN σ0 σ1) + 2 * B (UN σ0 σ1) (u0N σ0))
      + (A (UN σ0 σ1) (UF σ0 σ1) + A (UF σ0 σ1) (UN σ0 σ1)
          + 2 * B (UN σ0 σ1) (u0F σ0) + 2 * B (UF σ0 σ1) (u0N σ0))
      + (A (UF σ0 σ1) (UF σ0 σ1) + 2 * B (UF σ0 σ1) (u0F σ0)) := by
  have eU : Uf σ0 σ1 = fun x => UN σ0 σ1 x + UF σ0 σ1 x := funext Uf_split
  have e0 : u0 σ0 = fun x => u0N σ0 x + u0F σ0 x := funext u0_split
  have gN := good_UN h0m h1m; have gF := good_UF h0m h1m
  have g0N := good_u0N h0m h1m; have g0F := good_u0F h0m h1m
  unfold Qf
  rw [eU, e0, A_add_left gN gF (gN.add gF), A_add_right gN gN gF, A_add_right gF gN gF,
    B_add_left gN gF (g0N.add g0F), B_add_right gN g0N g0F, B_add_right gF g0N g0F]
  ring

/-! ## Exact value of the near-zone part -/

lemma kA_one {s t : ℝ} (h : s + t ≤ 1/2) : kA (s, t) = 1 := by
  show (if s + t ≤ 1/2 then (1:ℝ) else 0) = 1; rw [if_pos h]
lemma kA_zero {s t : ℝ} (h : 1/2 < s + t) : kA (s, t) = 0 := by
  simp only [kA]; rw [if_neg (by linarith)]
lemma kB_one {s t : ℝ} (h : 2 * s < t) : kB (s, t) = 1 := by
  show (if 2 * s < t then (1:ℝ) else 0) = 1; rw [if_pos h]
lemma kB_zero {s t : ℝ} (h : t ≤ 2 * s) : kB (s, t) = 0 := by
  simp only [kB]; rw [if_neg (by linarith)]

lemma supp_ind {S : Set ℝ} {g : ℝ → ℝ} {Z : Set ℝ} (hSZ : S ⊆ Z) : ∀ x, x ∉ Z → S.indicator g x = 0 :=
  fun x hx => indicator_of_notMem (fun h => hx (hSZ h)) _

lemma A_UN_UN (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1) :
    A (UN σ0 σ1) (UN σ0 σ1)
      = ((∫ s in Icc (0:ℝ) (1/2), ua σ0 s) + ∫ s in Icc (0:ℝ) (1/2), ub σ1 s) ^ 2 := by
  have ga := good_ua h0m h1m; have gc := good_uc h0m h1m
  have gb := good_ub h0m h1m; have gd := good_ud h0m h1m
  have sa : ∀ x, x ∉ Icc (16/231:ℝ) (32/231) → ua σ0 x = 0 := supp_ind inter_subset_right
  have sc : ∀ x, x ∉ Icc (104/231:ℝ) (148/231) → uc σ0 x = 0 := supp_ind inter_subset_right
  have sb : ∀ x, x ∉ Icc (18/231:ℝ) (42/231) → ub σ1 x = 0 := supp_ind inter_subset_right
  have sd : ∀ x, x ∉ Icc (207/462:ℝ) (1/2) → ud σ1 x = 0 := supp_ind inter_subset_right
  have eN : UN σ0 σ1 = fun x => ((ua σ0 x + uc σ0 x) + ub σ1 x) + ud σ1 x := rfl
  rw [eN]
  have gac := ga.add gc; have gacb := gac.add gb; have gN := gacb.add gd
  rw [A_add_left gacb gd gN, A_add_left gac gb gN, A_add_left ga gc gN]
  simp only [A_add_right ga gacb gd, A_add_right ga gac gb, A_add_right ga ga gc,
    A_add_right gc gacb gd, A_add_right gc gac gb, A_add_right gc ga gc,
    A_add_right gb gacb gd, A_add_right gb gac gb, A_add_right gb ga gc,
    A_add_right gd gacb gd, A_add_right gd gac gb, A_add_right gd ga gc]
  -- evaluate the 16 blocks
  rw [A_block sa sa 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
    A_block sa sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sa sb 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
    A_block sa sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sc sa 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sc sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sc sb 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sc sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sb sa 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
    A_block sb sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sb sb 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
    A_block sb sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sd sa 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sd sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sd sb 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
    A_block sd sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1]))]
  ring

lemma B_UN_u0N (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1) :
    B (UN σ0 σ1) (u0N σ0)
      = ((∫ s in Icc (0:ℝ) (1/2), ua σ0 s) + ∫ s in Icc (0:ℝ) (1/2), ub σ1 s)
          * ∫ t in Icc (0:ℝ) 1, uc σ0 t := by
  have ga := good_ua h0m h1m; have gc := good_uc h0m h1m
  have gb := good_ub h0m h1m; have gd := good_ud h0m h1m
  have sa : ∀ x, x ∉ Icc (16/231:ℝ) (32/231) → ua σ0 x = 0 := supp_ind inter_subset_right
  have sc : ∀ x, x ∉ Icc (104/231:ℝ) (148/231) → uc σ0 x = 0 := supp_ind inter_subset_right
  have sb : ∀ x, x ∉ Icc (18/231:ℝ) (42/231) → ub σ1 x = 0 := supp_ind inter_subset_right
  have sd : ∀ x, x ∉ Icc (207/462:ℝ) (1/2) → ud σ1 x = 0 := supp_ind inter_subset_right
  have eN : UN σ0 σ1 = fun x => ((ua σ0 x + uc σ0 x) + ub σ1 x) + ud σ1 x := rfl
  have e0 : u0N σ0 = fun x => ua σ0 x + uc σ0 x := rfl
  rw [eN, e0]
  have gac := ga.add gc; have gacb := gac.add gb
  rw [B_add_left gacb gd gac, B_add_left gac gb gac, B_add_left ga gc gac,
    B_add_right ga ga gc, B_add_right gc ga gc, B_add_right gb ga gc, B_add_right gd ga gc]
  rw [B_block sa sa 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2])),
    B_block sa sc 1 (fun s hs t ht => kB_one (by linarith [hs.2, ht.1])),
    B_block sc sa 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2])),
    B_block sc sc 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2])),
    B_block sb sa 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2])),
    B_block sb sc 1 (fun s hs t ht => kB_one (by linarith [hs.2, ht.1])),
    B_block sd sa 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2])),
    B_block sd sc 0 (fun s hs t ht => kB_zero (by linarith [hs.1, ht.2]))]
  ring

end L221
