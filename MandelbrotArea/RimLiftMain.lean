module

public import MandelbrotArea.RimLiftAlign
public import MandelbrotArea.RimLiftStart
public import MandelbrotArea.RimLiftCut
public import MandelbrotArea.RimLiftBase
public import MandelbrotArea.RimLiftLimit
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
# The two ends of an open lift are uniquely determined at every height
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}

/-- The initial side is independent of the chosen depth of the collar. -/
public theorem RimLift.start (h : RimLift S Q G η v) (c : Continuous Q)
    (u : Q (η 0) ∈ S.island i) :
    ∃ X : Side S, X.atLabel i ∧ LowStart X v := by
  obtain ⟨X,l,t,p,a⟩ := h.start_below c u (half_pos one_pos) le_rfl
  refine ⟨X,l,fun r q => ?_⟩
  obtain ⟨Y,_,s,m,b⟩ := h.start_below c u (lt_min q (half_pos one_pos)) (min_le_right _ _)
  have z := same_low_start p m a b le_rfl (min_le_right _ _)
  subst Y
  exact ⟨s,m,fun _ e => X.lowBand_mono (min_le_left _ _) (b e)⟩

public theorem RimLift.finish (h : RimLift S Q G η v) (c : Continuous Q)
    (u : Q (η 1) ∈ S.island k) :
    ∃ Y : Side S, Y.atLabel k ∧ LowFinish Y v := by
  obtain ⟨Y,l,p⟩ := h.reverse.start c (i := k) (by rwa [backPath_zero])
  exact ⟨Y,l,p.reverse⟩

/-- The actual segment determines its own two ends. No extension
of the disk lift to the boundary is needed. -/
public theorem RimLift.ends (h : RimLift S Q G η v) (c : Continuous Q)
    (l : Q (η 0) ∈ S.island i) (u : Q (η 1) ∈ S.island k) :
    ∃ X Y : Side S, X.atLabel i ∧ Y.atLabel k ∧ LowStart X v ∧ LowFinish Y v ∧
      ∀ X' Y' : Side S, LowStart X' v → LowFinish Y' v → X = X' ∧ Y = Y' := by
  obtain ⟨X,a,p⟩ := h.start c l
  obtain ⟨Y,b,q⟩ := h.finish c u
  exact ⟨X,Y,a,b,p,q,fun _ _ f g => ⟨p.unique f,q.unique g⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
