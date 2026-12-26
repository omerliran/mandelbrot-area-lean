module

public import MandelbrotArea.HoleLayoutRemoval
public import MandelbrotArea.HoleLayoutOpen
public import MandelbrotArea.HoleLayoutShell
public import MandelbrotArea.HoleLayoutRoom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening
public import MandelbrotArea.DiskCoverExistence

/-!
# Connectivity of the whole finite exterior by filling collars
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W : Set ℂ} {P C f g : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}
  {D : Holes Idx}

namespace Holes

public theorem Room.remaining (h : D.Room r) (T : Finset Idx) :
    IsPreconnected {z | ∀ i ∈ T, z ∉ D.hole i} := by
  induction T using Finset.induction_on with
  | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
  | @insert i T n ih =>
    have b : D.enlarged i r ⊆ {z | ∀ j ∈ T, z ∉ D.hole j} := by
      intro z m j a e
      have d : i ≠ j := fun k => n (k.symm ▸ a)
      exact disjoint_left.mp (h.separate d) m (D.contained j h.large e)
    have l := remove_closed ih (D.enlarged_open i (h.small i).le) (D.compact i).isClosed
      (D.contained i h.large) b (h.shell i).isPreconnected
    have e : {z | ∀ j ∈ insert i T, z ∉ D.hole j} =
        {z | ∀ j ∈ T, z ∉ D.hole j} \ D.hole i := by
      ext z
      simp [and_comm]
    exact e.symm ▸ l

public theorem connected [Fintype Idx] (D : Holes Idx) : IsPreconnected D.exterior := by
  obtain ⟨r,h⟩ := D.room
  have e : D.exterior = {z | ∀ i ∈ (Finset.univ : Finset Idx), z ∉ D.hole i} := by
    ext z
    simp [exterior]
  rw [e]
  exact h.remaining _

end Holes

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
