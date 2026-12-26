module

public import MandelbrotArea.RailRootGlue
public import MandelbrotArea.RailRootArc
public import MandelbrotArea.RailRootChart
public import MandelbrotArea.RailRootMeet
public import MandelbrotArea.RailRootSign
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
# One continuous square root on both paths and the two connectors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M K D U V : Set ℂ} {a b x y z w v p q : ℂ}
  {f g : ℂ → ℂ} {γ η ρ ξ τ : C(I,ℂ)} {s t : I}
  {A B E H : Set ℂ} {j l : ℂ → ℂ}

/-- Agreeing choices on the two connectors extend over both arms. -/
public theorem RailPair.compatible (h : RailPair A B γ η)
    (u : BranchOn a A f) (v : BranchOn a B g)
    (s : positiveStep a f g γ) (t : positiveStep a f g η) :
    RootOn a (railSet A B γ η) := by
  obtain ⟨F,r,x₁,x₂⟩ := u.glue v h.bottom.isClosed h.top.isClosed
    (fun _ e => (disjoint_left.mp h.apart e.1 e.2).elim)
  obtain ⟨U,d,b,c⟩ := RootStep.on_range s h.left.inj
  obtain ⟨V,e,l,m⟩ := RootStep.on_range t h.right.inj
  have i := (isCompact_range γ.continuous).isClosed
  have j := (isCompact_range η.continuous).isClosed
  obtain ⟨G,q,g₁,g₂⟩ := d.glue e i j
    (fun _ z => (disjoint_left.mp h.separate z.1 z.2).elim)
  have eq : EqOn F G ((A ∪ B) ∩ (range γ ∪ range η)) := by
    rintro z ⟨w,hz|hz⟩
    · exact h.left.meet x₁ x₂ g₁ b c ⟨w,hz⟩
    · exact h.right.meet x₁ x₂ g₂ l m ⟨w,hz⟩
  obtain ⟨_,w,_,_⟩ := r.glue q (h.bottom.isClosed.union h.top.isClosed) (i.union j) eq
  exact ⟨_,w.cont,w.sq⟩

/-- Only the comparison of the two signs matters. If both are negative,
reverse the top branch once, before gluing. -/
public theorem RailPair.root (h : RailPair A B γ η) (n : a ∉ railSet A B γ η)
    (u : BranchOn a A f) (v : BranchOn a B g)
    (s : positiveStep a f g γ ↔ positiveStep a f g η) :
    RootOn a (railSet A B γ η) := by
  by_cases d : positiveStep a f g γ
  · exact h.compatible u v d (s.mp d)
  have t := RailPair.off n
  exact h.compatible u v.neg (h.left.switch u v t.1 d)
    (h.right.switch u v t.2 (mt s.mpr d))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
