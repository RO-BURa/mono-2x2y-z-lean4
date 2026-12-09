/-
  Far221.Main — stage 1 of the formal verification of  M(n) = n²/616 + O(n)  for 2x+2y=z.

  WHAT IS PROVED HERE (checked by Lean):
    for every x ∈ ℚ⁸⁸ with |x_i| ≤ 1 and (wᵀx)² ≤ B,
          1/8 + C + xᵀ Q x  ≥  1/154,
  where Q, C, w, B are the explicit data in `Far221.Data` (the far-region relaxation of the paper
  proof: x = cell means of a colouring, (wᵀx)² ≤ B ⇔ the colouring is at L¹-distance ≥ 20/693 from
  both the optimal colouring and its negation).

  NOT PROVED HERE (still informal, see README): that F(g) ≥ 1/8 + C + xᵀQx for every colouring
  (validity of the B1/B3 cell inequalities), the reduction to F, and the local lemma.

  The numerical checks use `native_decide` (Lean's compiler is trusted in addition to the kernel).
-/
import Far221.Data

open Finset

namespace Far221

theorem h_mu : ∀ i, 0 ≤ muv i := by native_decide
theorem h_zeta : 0 ≤ zeta := by native_decide
theorem h_scale : 0 < scale := by native_decide
theorem h_tris : ∀ t ∈ trisL, t.ok := by native_decide
theorem h_val : (1 : ℚ) / 154 ≤ 1 / 8 + Cc - (∑ i, muv i) - zeta * Bnd - (trisL.map Tri.v).sum := by
  native_decide
/-- R = scale·S − L Lᵀ is diagonally dominant (this is the 88×88 positive semidefiniteness check) -/
theorem h_dd : ∀ i, ∑ j, (|scale * Smat Qm muv wv zeta trisL i j - ∑ k, Lm i k * Lm j k|
        + |scale * Smat Qm muv wv zeta trisL j i - ∑ k, Lm j k * Lm i k|) / 2
        ≤ (scale * Smat Qm muv wv zeta trisL i i - ∑ k, Lm i k * Lm i k)
          + |scale * Smat Qm muv wv zeta trisL i i - ∑ k, Lm i k * Lm i k| := by
  native_decide

/-- **Stage-1 theorem (far region, computational core).** -/
theorem far_bound (x : Fin 88 → ℚ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, wv i * x i) ^ 2 ≤ Bnd) :
    (1 : ℚ) / 154 ≤ 1 / 8 + Cc + qf Qm x := by
  have h := core Qm muv wv zeta Bnd scale trisL Lm h_mu h_zeta h_tris h_scale h_dd x hx hw
  linarith [h_val]

end Far221
