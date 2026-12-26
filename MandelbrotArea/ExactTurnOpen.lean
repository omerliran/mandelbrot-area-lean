module

public import MandelbrotArea.ExactTurnBasic

/-!
# Openness of the lifted end on a low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {f g : ℂ → ℂ} {p r : ℝ} {n : ℤ}

public theorem EndMap.image_open (d : EndMap S i f g p n) (h₀ : r < 1/2) :
    IsOpen (g '' band r) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h : z ∈ band 1 := band_thin (h₀.le.trans (half_le_self zero_le_one)) hz
  have reg := d.shift.reg z h
  have nz : deriv g z ≠ 0 := by
    have eq : f =ᶠ[𝓝 z] S.strip i ∘ g :=
      ((band_open 1).eventually_mem h).mono fun _ a ↦ (d.over _ a).symm
    intro e
    apply d.source.nz z h
    rw [eq.deriv_eq, deriv_comp z (S.strip_reg i _ (d.into h)).differentiableAt
      reg.differentiableAt, e, mul_zero]
  rw [← reg.hasStrictDerivAt.map_nhds_eq nz]
  exact Filter.image_mem_map ((band_open r).mem_nhds hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
