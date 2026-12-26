module

public import MandelbrotArea.SingleCutBasic
import MandelbrotArea.RayStripSign
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniqueness of exact lifts with two distinct prescribed ends

The open part has constant relative sign. A negative sign would force
both common endpoints to vanish by continuity.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {γ η : C(I,ℂ)}

public theorem projectPath.inject (e : projectPath x P γ = projectPath x P η)
    (i : γ 0 = η 0) (l : γ 1 = η 1) (d : γ 0 ≠ γ 1)
    (q : ∀ t, t ≠ 0 → t ≠ 1 → γ t ≠ 0) : γ = η := by
  have cl (t : I) : t ∈ closure (Ioo (0:I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨bot_le,le_top⟩
  rcases pushed_sign (P := P) (x := x) (D := Ioo (0:I) 1) isPreconnected_Ioo
    η.continuous.continuousOn γ.continuous.continuousOn
    (fun t _ => (DFunLike.congr_fun e t).symm) (fun t ht => q t ht.1.ne' ht.2.ne) with u|u
  · exact ContinuousMap.ext fun t => (u.closure η.continuous γ.continuous (cl t)).symm
  have opp (t : I) : η t = -γ t := u.closure η.continuous γ.continuous.neg (cl t)
  have a : γ 0 = 0 := neg_eq_self.mp (i.trans (opp 0)).symm
  have b : γ 1 = 0 := neg_eq_self.mp (l.trans (opp 1)).symm
  exact (d (a.trans b.symm)).elim

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
