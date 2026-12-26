module

public import MandelbrotArea.CapJoinEdges
public import MandelbrotArea.CapJoinFixed
public import MandelbrotArea.CapJoinTravel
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
# Homotopy of capped paths with moving middle endpoints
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

/-- It suffices to move the compact middle, allowing its endpoints to
travel inside the indicated chart disks. The two outer marks stay fixed. -/
public theorem CapJoin.moving (h : CapJoin M U V x y γ η ρ)
    (k : CapJoin M U V x y α ξ β) (d : CapChart M U x f) (e : CapChart M V y g)
    (F : I × I → ℂ) (c : Continuous F)
    (a : ∀ t, F (0,t) = η t) (b : ∀ t, F (1,t) = ξ t)
    (l : ∀ u, F (u,0) ∈ U) (r : ∀ u, F (u,1) ∈ V) (m : ∀ q, F q ∉ M) :
    Same M h.path k.path := by
  let B (u : I) : C(I,ℂ) := ⟨fun t => F (u,t),c.comp (continuous_const.prodMk continuous_id)⟩
  have v (u : I) : CapMiddle M U V (B u) := ⟨l u,r u,fun t => m (u,t)⟩
  have q := (v 0).radial d e
  have p := (v 1).radial d e
  have h₀ : Same M h.path q.path := by
    have a' : η = B 0 := ContinuousMap.ext fun t => (a t).symm
    subst η
    exact h.fixed q d e
  have k₁ : Same M p.path k.path := by
    have b' : ξ = B 1 := ContinuousMap.ext fun t => (b t).symm
    subst ξ
    exact p.fixed k d e
  refine h₀.trans (Same.trans ?_ k₁)
  refine same_square (fun z => ((v z.1).radial d e).path z.2)
    (CapMiddle.travel v d e c) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
  · exact fun u => ((v u).radial d e).zero.trans q.zero.symm
  · exact fun u => ((v u).radial d e).one.trans q.one.symm
  exact fun z => ((v z.1).radial d e).avoids z.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
