module

public import MandelbrotArea.OpenSeamBasic

/-!
# An odd boundary map forces a zero in the closed disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ}

public theorem seam_odd_zero (c : ContinuousOn f (closedBall 0 1))
    (o : ∀ z ∈ sphere (0 : ℂ) 1, f (-z) = - f z)
    (a : ∀ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) →
      ∃ z ∈ sphere (0 : ℂ) 1, (g z).im = (g (-z)).im) :
    ∃ z ∈ closedBall (0 : ℂ) 1, f z = 0 := by
  by_contra none
  have nz : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := fun z h e => none ⟨z, h, e⟩
  obtain ⟨g, cont, lift⟩ := DiskIndex.convex_log (convex_closedBall _ _)
    (mem_closedBall_self zero_le_one) c nz
  obtain ⟨z, hz, eq⟩ := a g cont
  have pos := sphere_subset_closedBall hz
  have neg : -z ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall_zero_iff, norm_neg] using pos
  have ratio : Complex.exp (g (-z) - g z) = -1 := by
    rw [Complex.exp_sub, lift _ neg, lift _ pos, o z hz, neg_div, div_self (nz z pos)]
  have re := congrArg Complex.re ratio
  rw [Complex.exp_re, Complex.sub_im, eq, sub_self, Real.cos_zero, mul_one,
    Complex.neg_re, Complex.one_re] at re
  exact (Real.exp_pos _).not_ge (re.trans_le (by norm_num))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
