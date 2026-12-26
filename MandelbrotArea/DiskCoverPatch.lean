module

public import MandelbrotArea.DiskCoverBasic
import MandelbrotArea.SourceSymmetry
import Ray.Dynamics.Multiple
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Transfer of open simply connected patches through a holomorphic coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {φ : ℂ → ℂ}

public theorem chart_open (o : IsOpen U) (d : AnalyticOnNhd ℂ φ U) (k : InjOn φ U) :
    IsOpen (φ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  rw [← (d x hx).hasStrictDerivAt.map_nhds_eq (k.deriv_ne_zero o hx (d x hx))]
  exact Filter.image_mem_map (o.mem_nhds hx)

public theorem chart_inverse (o : IsOpen U) (d : AnalyticOnNhd ℂ φ U) (k : InjOn φ U) :
    AnalyticOnNhd ℂ (invFunOn φ U) (φ '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  exact inverse_analytic o k hx (d x hx)

public theorem chart_simple (o : IsOpen U) (d : AnalyticOnNhd ℂ φ U) (k : InjOn φ U)
    (s : IsSimplyConnected U) : IsSimplyConnected (φ '' U) := by
  have b := k.bijOn_image
  have m := b.surjOn.mapsTo_invFunOn
  let e : ↥U ≃ₜ ↥(φ '' U) :=
    { toFun := fun z => ⟨φ z,b.mapsTo z.property⟩
      invFun := fun z => ⟨invFunOn φ U z,m z.property⟩
      left_inv := fun z => Subtype.ext (b.invOn_invFunOn.1 z.property)
      right_inv := fun z => Subtype.ext (b.invOn_invFunOn.2 z.property)
      continuous_toFun := d.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := (chart_inverse o d k).continuousOn.domRestrict.subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp s

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
