module

public import MandelbrotArea.DiskLiftBasic
import Mathlib.Analysis.Complex.Schwarz

/-!
# Rigidity at the center of the disk

Schwarz bounds the derivatives of a centered disk automorphism and
its inverse. Their product is one, so the equality case applies.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {g : ℂ → ℂ}

public theorem rotation (d : DiskMap g disk) (v : g 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ disk, g z = u*z := by
  let h := invFunOn g disk
  have back : h ∘ g =ᶠ[𝓝 0] id := by
    filter_upwards [open_disk.mem_nhds center_disk] with z i
    exact d.bij.invOn_invFunOn.1 i
  have zero : h 0 = 0 := by
    simpa only [comp_apply,v,id_eq] using back.self_of_nhds
  have fwd : MapsTo g disk (closedBall (g 0) 1) := by
    rw [v]
    exact d.bij.mapsTo.mono_right ball_subset_closedBall
  have inv : MapsTo h disk (closedBall (h 0) 1) := by
    rw [zero]
    exact fun _ i => ball_subset_closedBall (invFunOn_pos (d.bij.surjOn i)).1
  have b := Complex.norm_deriv_le_one_of_mapsTo_ball d.inverse.differentiableOn inv one_pos
  have e := back.deriv_eq
  rw [deriv_comp _ (d.inverse _ (d.bij.mapsTo center_disk)).differentiableAt
    (d.analytic _ center_disk).differentiableAt,v,deriv_id] at e
  have unit : ‖deriv g 0‖ = 1 := by
    refine le_antisymm (Complex.norm_deriv_le_one_of_mapsTo_ball d.analytic.differentiableOn
      fwd one_pos) ?_
    calc
      (1:ℝ) = ‖deriv h 0‖ * ‖deriv g 0‖ := by rw [← norm_mul,e,norm_one]
      _ ≤ ‖deriv g 0‖ := mul_le_of_le_one_left (norm_nonneg _) b
  have a := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div d.analytic.differentiableOn
    fwd center_disk (by rw [dslope_same,unit,div_one])
  refine ⟨deriv g 0,unit,fun z i => ?_⟩
  simpa only [v,sub_zero,dslope_same,zero_add,smul_eq_mul,mul_comm z] using a i

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
