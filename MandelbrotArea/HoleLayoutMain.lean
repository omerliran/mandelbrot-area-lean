module

public import MandelbrotArea.HoleLayoutOutside
public import MandelbrotArea.HoleLayoutExtra
public import MandelbrotArea.HoleLayoutCircuit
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
# Uniform passage estimates from a finite family of analytic disks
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

/-- Realize the input charts themselves with a uniform choice of collar
inside their respective larger domains. -/
public theorem layout [Fintype Idx] (D : Holes Idx) (n : 3 ≤ Fintype.card Idx) :
    ∃ (S : Layout Idx) (r : ℝ), S.region = D.exterior ∧ S.chart = D.chart ∧
      D.Room r ∧ S.radius = (fun _ => r) ∧ S.height = (fun _ => Real.log r / (2 * π)) := by
  obtain ⟨r,d⟩ := D.room
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Idx from lt_of_lt_of_le (by decide) n)
  obtain ⟨x₀,k⟩ := d.nonempty i
  obtain ⟨P,p,-⟩ := disk_projection D.open_exterior D.connected (D.missing i) k
  obtain ⟨S,a,b,-,c,e⟩ := D.circuits _ _ (d.collars n) p D.open_exterior
  exact ⟨S,r,a,b,d,c,e⟩

/-- Both width estimates and the disjoint closed rectangles follow
from ordinary analytic disks alone. -/
public theorem rectangles [Fintype Idx] (D : Holes Idx) (n : 3 ≤ Fintype.card Idx) :
    ∃ S : Layout Idx, S.region = D.exterior ∧ S.chart = D.chart ∧
      ∃ _ : Fintype (Lane S),
      (Fintype.card (Lane S) : ℝ) ≤ 16/5 * Fintype.card Idx ∧
      (∑ i, S.width i) / 2 - 2 * Real.exp π * Fintype.card Idx ≤
        ∑ j : Lane S, volume.real j.rep.rectangle ∧
      (∀ j : Lane S, ContinuousOn j.rep.start.chart j.rep.box ∧
        InjOn j.rep.start.chart j.rep.box) ∧
      Pairwise (fun a b : Lane S =>
        Disjoint (a.rep.start.chart '' a.rep.box) (b.rep.start.chart '' b.rep.box)) := by
  obtain ⟨S,_,a,b,-⟩ := D.layout n
  have := Lane.finite S
  let _ := Fintype.ofFinite (Lane S)
  exact ⟨S,a,b,inferInstance,Lane.card S,(Lane.rectangles S).2.2,
    fun j => ⟨j.rep.box_cont,j.rep.box_inj⟩,Lane.boxes S⟩

end Holes

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
