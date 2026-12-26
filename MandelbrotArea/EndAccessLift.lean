module

public import MandelbrotArea.EndAccessBasic

/-!
# Nonvanishing of the strip lift derivative up to both boundary lines
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {z : ℂ}

public theorem Side.lift_simple (X : Side S) (m : z ∈ fullBand) : deriv X.lift z ≠ 0 := by
  have u := unfold_nonneg m
  have p : unfoldLevel z + flatten X.right X.left + Complex.I ≠ 0 := by
    intro e
    have h := congrArg Complex.im e
    rw [Complex.add_im,Complex.add_im,X.orient.zero_im,add_zero,Complex.I_im,Complex.zero_im] at h
    exact (add_pos_of_nonneg_of_pos u one_pos).ne' h
  have c := ((unfold_regular z).continuousAt.add_const (flatten X.right X.left)).add_const Complex.I
  have e : X.coord ∘ X.lift =ᶠ[𝓝 z] unfoldLevel := by
    filter_upwards [c.eventually_ne p] with w j
    rw [comp_apply,coord,lift,unchannel,target,source,flatten_bend X.orient.right j,
      add_sub_cancel_right]
  have a : DifferentiableAt ℂ X.coord (X.lift z) :=
    (X.orient.target_reg (X.orient.source_avoids u)).differentiableAt
  have d := ((hasDerivAt_id' z).const_mul (π:ℂ)).cexp
  have b := e.deriv_eq
  intro h
  unfold unfoldLevel at b
  rw [deriv_comp z a (X.lift_reg m).differentiableAt,h,mul_zero,d.deriv,mul_one] at b
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) b.symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
