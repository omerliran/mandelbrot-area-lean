module

public import MandelbrotArea.EdgePoissonHalf
import Mathlib.Tactic.Linarith

/-!
# Real translations and the two sides of the reflected interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {x z : ℂ} {R ε : ℝ} {u g : ℂ → ℂ}

private theorem real_fixed (i : x.im = 0) : conj x = x := by
  exact Complex.ext (by simp) (by simp [i])

public theorem Across.translate (i : x.im = 0) (a : Across 0 R (fun z => u (x+z)) g) :
    Across x R u (fun z => g (z-x)) := by
  have shift (z : ℂ) (h : z ∈ ball x R) : z-x ∈ ball (0:ℂ) R :=
    mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp h)
  refine ⟨a.pos,?_,?_,?_⟩
  · intro z h
    exact (a.analytic _ (shift z h)).comp (f := fun w => w-x) (analyticAt_id.sub analyticAt_const)
  · intro z h p
    have k : 0 < (z-x).im := by simpa [i] using p
    simpa only [add_comm x (z-x),sub_add_cancel] using a.agree _ (shift z h) k
  · intro z h
    simpa only [map_sub,real_fixed i] using a.reflect _ (shift z h)

public theorem Across.edge (a : Across x R u g) (i : z ∈ ball x R)
    (e : z.im = 0) : ‖g z‖ = 1 := by
  have h := congrArg norm (a.reflect z i)
  rw [norm_mul,Complex.norm_conj,real_fixed e,norm_one] at h
  nlinarith [norm_nonneg (g z)]

public theorem Across.outside (a : Across x R u g) (j : x.im = 0)
    (p : R < ε) (d : MapsTo u (band ε) disk) (i : z ∈ ball x R) (e : z.im < 0) :
    1 < ‖g z‖ := by
  have inside : conj z ∈ ball x R := by
    have k := Complex.dist_conj_conj z x
    rw [real_fixed j] at k
    exact mem_ball.mpr (k.trans_lt (mem_ball.mp i))
  have pos : 0 < (conj z).im := by simpa using e
  have small : ‖g (conj z)‖ < 1 := by
    rw [a.agree _ inside pos]
    refine mem_ball_zero_iff.mp (d ⟨pos,?_⟩)
    have b := (Complex.im_le_norm (conj z-x)).trans_lt ((mem_ball_iff_norm.mp inside).trans p)
    simpa only [Complex.sub_im,j,sub_zero] using b
  have h := congrArg norm (a.reflect z i)
  rw [norm_mul,Complex.norm_conj,norm_one] at h
  exact lt_of_not_ge fun b =>
    ((mul_le_of_le_one_left (norm_nonneg (g (conj z))) b).trans_lt small).ne h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
