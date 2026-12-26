module

public import MandelbrotArea.EdgePoissonHalf

/-!
# The corrected modulus on the closed upper half disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {R : ℝ} {u g : ℂ → ℂ} {h₁ V₁ : ℂ → ℝ}

public theorem HalfData.adjust_cont (a : HalfData R u h₁) (d : RealTrace R h₁ g V₁) :
    ContinuousOn (adjusted h₁ V₁) (upperClosed R) := by
  have sub : upperClosed R ⊆ closedBall (0:ℂ) R := inter_subset_left
  have ref : MapsTo (conj : ℂ → ℂ) (upperClosed R) (closedBall 0 R) := by
    intro z i
    simpa only [mem_closedBall_zero_iff,RCLike.norm_conj] using sub i
  have h := d.continuous.comp Complex.continuous_conj.continuousOn ref
  exact Real.continuous_exp.comp_continuousOn
    (((a.scalar.mono sub).add h).sub (d.continuous.mono sub))

public theorem HalfData.adjust_norm (a : HalfData R u h₁) (d : RealTrace R h₁ g V₁)
    (z : ℂ) (j : z ∈ upperPart R) : adjusted h₁ V₁ z = ‖corrected u g z‖ := by
  have ref : conj z ∈ ball 0 R := by
    simpa only [mem_ball_zero_iff,RCLike.norm_conj] using j.1
  rw [adjusted,corrected,norm_mul,Complex.norm_exp,
    ← a.upper z (ball_subset_closedBall j.1) j.2,← Real.exp_add]
  apply congrArg Real.exp
  simp only [d.inner ref,d.inner j.1,oddReal,Complex.sub_re,
    Complex.conj_re,neg_sub,add_sub_assoc]

/-- On the diameter the two trace values coincide. On the semicircle
the original and reflected trace values are both prescribed. -/
public theorem HalfData.adjust_one (a : HalfData R u h₁) (d : RealTrace R h₁ g V₁)
    (z : ℂ) (j : z ∈ upperClosed R) (k : z ∉ upperPart R) : adjusted h₁ V₁ z = 1 := by
  rcases (show 0 ≤ z.im from j.2).eq_or_lt with zero|pos
  · have eq : conj z = z := Complex.ext (Complex.conj_re z)
      (by rw [Complex.conj_im,← zero,neg_zero])
    rw [adjusted,eq,a.lower z j.1 zero.ge,zero_add,sub_self,Real.exp_zero]
  have edge : z ∈ sphere 0 R :=
    mem_sphere.mpr ((mem_closedBall.mp j.1).eq_of_not_lt fun e ↦ k ⟨mem_ball.mpr e,pos⟩)
  have ref : conj z ∈ sphere 0 R := by
    simpa only [mem_sphere_zero_iff_norm,RCLike.norm_conj] using edge
  have lo : (conj z).im ≤ 0 := by rw [Complex.conj_im]; exact neg_nonpos.mpr pos.le
  rw [adjusted,d.outer edge,d.outer ref,a.lower _ (sphere_subset_closedBall ref) lo,
    add_zero,sub_self,Real.exp_zero]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
