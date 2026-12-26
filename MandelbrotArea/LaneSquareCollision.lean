module

public import MandelbrotArea.LaneSquareJoint
public import MandelbrotArea.LaneSquareCap
public import MandelbrotArea.LaneSquareUnit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A cap collision identifies the rim and the radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {l k : Lane S} {u t r v : I}
  {i j : Idx} {x y z : ℂ} {C : ℂ → ℂ} {K : Set ℂ} {a b : Bool}

public theorem Layout.island_label
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (h : x ∈ S.island i) (m : x ∈ S.island j) : i = j := by
  by_contra n
  exact disjoint_left.mp (d n) h m

/-- If two positive-radius caps meet, their portals agree. The physical
rectangle then determines even which rim each one came from. -/
public theorem Gate.collision (p : Gate l a) (q : Gate k b)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (s : 0 < t) (e : p.cap u t = q.cap v r) :
    l = k ∧ u = v ∧ a = b ∧ t = r := by
  have h := (p.cap_ok u d).inside t
  rw [e] at h
  have f := Layout.island_label d h ((q.cap_ok v d).inside r)
  change S.chart p.label ((t.val : ℂ) * p.dir u) =
    S.chart q.label ((r.val : ℂ) * q.dir v) at e
  rw [f] at e
  obtain ⟨m,n⟩ := unit_ray_eq (p.unit u) (q.unit v) s
    ((S.closedChart q.label).inj (p.input u t) (q.input v r) e)
  have z := p.tip u
  rw [f,n,q.tip] at z
  obtain ⟨e₁,e₂,e₃⟩ := core_joint z.symm
  exact ⟨e₁,e₂,rimTime_inj e₃,m⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
