module

public import MandelbrotArea.CapJoinMain
public import MandelbrotArea.CapJoinTimes
public import MandelbrotArea.CapJoinReparam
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
# Compact middles with two low tips in the covering disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y z : ℂ} {f g : ℂ → ℂ}
  {γ η ρ τ α β ξ : C(I,ℂ)} {Idx : Type} {S : Layout Idx} {X Y X' Y' : Side S} {r s : ℝ}
  {G H : ℂ → ℂ} {v w : C(I,ℂ)}

/-- Ends of a lifted, compact middle. Both tips are interior to the
covering disk. The two sides are allowed to coincide. -/
public structure LowTips (X Y : Side S) (r : ℝ) (v : C(I,ℂ)) : Prop where
  left : v 0 ∈ X.lowBand r
  right : v 1 ∈ Y.lowBand r
  inside : ∀ t, v t ∈ disk

/-- The projection of the cover into a physical plane with marks.
It need only be continuous on the open disk. -/
public structure CapProjection (M U V : Set ℂ) (x y : ℂ) (G : ℂ → ℂ)
    (X Y : Side S) (r : ℝ) : Prop where
  left : ∃ f, CapChart M U x f
  right : ∃ g, CapChart M V y g
  cont : ContinuousOn G disk
  miss : ∀ z ∈ disk, G z ∉ M
  first : MapsTo G (X.lowBand r) U
  last : MapsTo G (Y.lowBand r) V

/-- A class represented by a capped path with a lifted compact middle.
An arbitrary member of the class need not itself have such a middle. -/
@[expose] public def CapWitness (M U V : Set ℂ) (x y : ℂ) (G : ℂ → ℂ)
    (X Y : Side S) (r : ℝ) (τ : C(I,ℂ)) : Prop :=
  ∃ γ η ρ v, ∃ h : CapJoin M U V x y γ η ρ, LowTips X Y r v ∧
    (∀ t, η t = G (v t)) ∧ Same M τ h.path

/-- Straight interpolation in the disk. -/
@[expose] public def tipLine (x y : ℂ) (t : I) : ℂ :=
  (1 - t.val) • x + t.val • y

public theorem LowTips.mono (h : LowTips X Y r v) (p : r ≤ s) : LowTips X Y s v :=
  ⟨X.lowBand_mono p h.left,Y.lowBand_mono p h.right,h.inside⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
