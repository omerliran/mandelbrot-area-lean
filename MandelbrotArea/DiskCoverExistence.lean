module

public import MandelbrotArea.DiskCoverCompact
public import MandelbrotArea.DiskCoverImprove
public import MandelbrotArea.DiskCoverUndo
public import MandelbrotArea.DiskCoverNormal
public import MandelbrotArea.DiskCoverDerivative
public import MandelbrotArea.DiskCoverOnto

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

/-!
# A holomorphic disk projection of any domain omitting a ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- The extremal disk projection on a normalized domain. -/
public theorem bounded_projection (o : IsOpen U) (s : IsPreconnected U)
    (b : U ⊆ disk) (u : (0:ℂ) ∈ U) :
    ∃ P, Projection U P ∧ P 0 = 0 := by
  obtain ⟨P,h,k⟩ := minimum b
  have a : P 0 ∈ U := by rwa [h.fix]
  have p := h.sections.nonzero o center_disk (h.analytic _ center_disk) a
  have m : MapsTo P disk U := by
    intro x j
    by_contra e
    obtain ⟨c,d⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    have l : c ∈ disk := by
      rw [← d,show disk = ball (0:ℂ) 1 from rfl,mem_ball_zero_iff,norm_pow] at j
      exact mem_ball_zero_iff.mpr (by nlinarith)
    have f := k (h.improve l (by rwa [d]))
    obtain ⟨g,v,w⟩ := twin.basic l
    rw [deriv_comp 0 (h.analytic _ (v center_disk)).differentiableAt
      (g _ center_disk).differentiableAt,w,norm_mul] at f
    exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr p) (twin.contract l)).not_ge f
  exact ⟨P,⟨h.analytic,h.sections.onto o s m,h.sections⟩,h.fix⟩

/-- A connected open planar domain omitting a ball admits a
holomorphic disk projection. The point over the center is prescribed.
The domain can be unbounded and need not be simply connected. -/
public theorem disk_projection (o : IsOpen U) (s : IsPreconnected U)
    (b : (interior Uᶜ).Nonempty) (x₀ : x ∈ U) :
    ∃ P, Projection U P ∧ P 0 = x := by
  obtain ⟨φ,d,k,m,z⟩ := bounded_coordinate x₀ b
  obtain ⟨P,h,q⟩ := bounded_projection (chart_open o d k)
    (s.image _ d.continuousOn) m.image_subset ⟨x,x₀,z⟩
  exact ⟨_,h.undo o d k,by rw [comp_apply,q,← z,k.leftInvOn_invFunOn x₀]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
