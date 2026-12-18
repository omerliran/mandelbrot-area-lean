module

public import MandelbrotArea.CubicLabels
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Ray.Koebe.DiskArea

/-!
# Period-three area by binomial sums

The parameter of the full inverse multiplier branch has an explicit
coefficient at every positive order. This gives an input for a
hypergeometric evaluation with no unevaluated curve integral.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace Label

variable (a : Label)

public lemma mult_normal (z : ℂ) :
    mult (a.val + z/a.s) = z * kernel a.x a.y z := by
  have m := a.zero_mult
  have e : mult (a.val + z/a.s) =
      mult a.val + z/a.s * (-8) * (a.p + a.q*(z/a.s) + (z/a.s)^2) := by
    unfold mult param p q
    ring
  rw [e,m,zero_add,x,y,kernel]
  have h := a.p_ne
  have k := a.s_ne
  field_simp
  unfold s
  ring

public lemma param_normal (z : ℂ) : param (a.val + z/a.s) =
    param a.val + a.u*z + (a.v/2)*z^2 := by
  unfold u v param
  ring

public lemma branch_germ : (fun z ↦ a.branch.g (z*kernel a.x a.y z)) =ᶠ[𝓝 0]
    fun z ↦ param a.val + a.u*z + (a.v/2)*z^2 := by
  have cp : Continuous (fun z ↦ param (a.val + z/a.s)) := by unfold param; fun_prop
  have cm : Continuous (fun z ↦ mult (a.val + z/a.s)) := by unfold mult param; fun_prop
  have e := (component_open a.comp.property).eventually_mem
    (show param (a.val + 0/a.s) ∈ a.comp.val by simpa using a.mem)
  have t := (isOpen_ball (x := (0:ℂ)) (ε := (1:ℝ))).eventually_mem
    (show mult (a.val + 0/a.s) ∈ ball (0:ℂ) 1 by simp [a.zero_mult])
  filter_upwards [(cp.tendsto 0).eventually e,(cm.tendsto 0).eventually t] with z p m
  rw [← a.mult_normal,← a.param_normal]
  exact a.identity (mem_ball_zero_iff.mp m) p

public theorem branch_coeff (n : ℕ) :
    coeff a.branch.g (n+1) = cubicCoeff a.x a.y a.u a.v n :=
  cubic (a.branch.analytic _ (mem_ball_self one_pos)) a.branch_germ n

@[expose] public def mass (n : ℕ) : ℝ :=
  π*(n+1:ℝ)*‖cubicCoeff a.x a.y a.u a.v n‖^2

public theorem mass_sum : HasSum a.mass (volume.real a.comp.val) := by
  have fin := measure_ne_top_of_subset (component_sub a.comp) Interior.finite_M
  have sm := hasSum_volume_image_ball_one a.branch.analytic a.branch.injective (a.onto.symm ▸ fin)
  rw [a.onto] at sm
  have e := (hasSum_nat_add_iff' 1).mpr sm
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.cast_add,
    Nat.cast_one] at e
  unfold mass
  simp_rw [← a.branch_coeff]
  exact e

public theorem series_three : Periods.area 3 = ∑ a : Label, ∑' n, a.mass n := by
  simp_rw [area_three,fun a : Label ↦ a.mass_sum.tsum_eq]

end Label

end
end MandelbrotArea.Three
