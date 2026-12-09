/-
  Far221.KernelFinal — stage-1 theorem with every check done by Lean's kernel (`decide +kernel`).
-/
import Far221.KernelRows

open Finset

namespace Far221

set_option maxRecDepth 1000000

theorem k_rows : ∀ i, rowTris i = trisL.filter (fun t => t.hasIdx i) := by decide +kernel
theorem k_mu : ∀ i, 0 ≤ muv i := by decide +kernel
theorem k_zeta : 0 ≤ zeta := by decide +kernel
theorem k_scale : 0 < scale := by decide +kernel
theorem k_tris : ∀ t ∈ trisL, t.ok := by decide +kernel
theorem k_val : (1 : ℚ) / 154 ≤ 1 / 8 + Cc - (∑ i, muv i) - zeta * Bnd - (trisL.map Tri.v).sum := by
  decide +kernel

lemma R_eq (i j : Fin 88) :
    scale * Smat Qm muv wv zeta trisL i j - ∑ k, Lm i k * Lm j k = Rfast i j := by
  unfold Rfast Smat
  rw [LL_eq, TS_eq_TSrow trisL rowTris k_rows]

theorem k_dd : ∀ i, ∑ j, (|scale * Smat Qm muv wv zeta trisL i j - ∑ k, Lm i k * Lm j k|
        + |scale * Smat Qm muv wv zeta trisL j i - ∑ k, Lm j k * Lm i k|) / 2
        ≤ (scale * Smat Qm muv wv zeta trisL i i - ∑ k, Lm i k * Lm i k)
          + |scale * Smat Qm muv wv zeta trisL i i - ∑ k, Lm i k * Lm i k| := by
  intro i
  simp only [R_eq]
  exact k_rowall i

/-- **Stage-1 theorem, checked by the Lean kernel alone.** -/
theorem far_bound_kernel (x : Fin 88 → ℚ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, wv i * x i) ^ 2 ≤ Bnd) :
    (1 : ℚ) / 154 ≤ 1 / 8 + Cc + qf Qm x := by
  have h := core Qm muv wv zeta Bnd scale trisL Lm k_mu k_zeta k_tris k_scale k_dd x hx hw
  linarith [k_val]

end Far221
