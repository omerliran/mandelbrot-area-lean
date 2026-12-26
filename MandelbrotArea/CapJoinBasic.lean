module

public import MandelbrotArea.OpenCapMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Capping a compact unmarked middle at both ends
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y z : ℂ} {f g : ℂ → ℂ}
  {γ η ρ τ α β ξ : C(I,ℂ)} {s t : I}

/-- A compact middle disjoint from all marks, with tips in two given
open neighborhoods. -/
public structure CapMiddle (M U V : Set ℂ) (η : C(I,ℂ)) : Prop where
  left : η 0 ∈ U
  right : η 1 ∈ V
  miss : ∀ t, η t ∉ M

/-- The two caps run outwards from their marks. -/
public structure CapJoin (M U V : Set ℂ) (x y : ℂ) (γ η ρ : C(I,ℂ)) : Prop where
  first : OpenCap M U x γ
  last : OpenCap M V y ρ
  start : γ 1 = η 0
  finish : ρ 1 = η 1
  miss : ∀ t, η t ∉ M

public theorem CapJoin.middle (h : CapJoin M U V x y γ η ρ) : CapMiddle M U V η :=
  ⟨h.start ▸ h.first.inside 1,h.finish ▸ h.last.inside 1,h.miss⟩

public theorem CapJoin.meet (h : CapJoin M U V x y γ η ρ) :
    splice γ η h.start 1 = backPath ρ 0 :=
  (splice_one h.start).trans (h.finish.symm.trans (backPath_zero ρ).symm)

/-- The seams are at one quarter and one half. -/
@[expose] public def CapJoin.path (h : CapJoin M U V x y γ η ρ) : C(I,ℂ) :=
  splice (splice γ η h.start) (backPath ρ) h.meet

/-- Radial caps for a fixed choice of charts. -/
public theorem CapMiddle.radial (h : CapMiddle M U V η)
    (d : CapChart M U x f) (e : CapChart M V y g) :
    CapJoin M U V x y (d.ray h.left) η (e.ray h.right) :=
  ⟨d.ray_cap h.left (h.miss 0),e.ray_cap h.right (h.miss 1),
    d.ray_tip h.left,e.ray_tip h.right,h.miss⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
