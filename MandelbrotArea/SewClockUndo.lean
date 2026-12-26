module

public import MandelbrotArea.SewClockAssoc
public import MandelbrotArea.SewClockReturn
public import MandelbrotArea.SewClockPause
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
# Removing a cap through a forgotten center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b y z w : ℂ} {K M U V W D : Set ℂ} {C : ℂ → ℂ}
  {γ η ρ ξ ν ι γ₁ η₁ : C(I,ℂ)} {L : ℝ → ℂ} {α β τ : ℝ}

/-- A trip along a cap and immediately back can be removed exactly
when its center has been forgotten. -/
public theorem ClearArc.undo (g : ClearArc M γ) (h : ∀ t, η t ∉ M)
    (p : γ 1 = backPath η 0) :
    Same M (splice (splice γ (backPath η) p) η
      ((splice_one p).trans (backPath_one η))) γ := by
  have s : ClearArc M η := fun t _ _ => h t
  have e := p.trans (backPath_zero η)
  have a : γ 1 ∉ M := e.symm ▸ h 1
  have b : backPath η 1 ∉ M := (backPath_one η).symm ▸ h 0
  have u := g.assoc s.back s p (backPath_one η) a b
  have w := back_cancel h
  rw [show ContinuousMap.const I (η 1) = ContinuousMap.const I (γ 1) from
    congrArg (ContinuousMap.const I) e.symm] at w
  exact u.trans ((g.refl.splice w _ rfl a).trans (g.pause a))

/-- Consecutive segments may be joined through their common cap
when its whole image misses the retained marks. -/
public theorem ClearArc.remove_cap (g : ClearArc M γ) (k : ClearArc M ρ)
    (h : ∀ t, η t ∉ M) (p : γ 1 = backPath η 0) (q : η 1 = ρ 0)
    (u : splice γ (backPath η) p 1 = splice η ρ q 0) (v : γ 1 = ρ 0) :
    Same M (splice (splice γ (backPath η) p) (splice η ρ q) u)
      (splice γ ρ v) := by
  have s : ClearArc M η := fun t _ _ => h t
  have a : γ 1 ∉ M := (p.trans (backPath_zero η)).symm ▸ h 1
  have l := (splice_one p).trans (backPath_one η)
  have b : splice γ (backPath η) p 1 ∉ M := l.symm ▸ h 0
  have r := (g.join s.back p a).assoc s k l q b (h 1)
  exact r.symm.trans ((g.undo h p).splice k.refl _ v (by rw [splice_one]; exact h 1))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
