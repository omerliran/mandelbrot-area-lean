module

public import MandelbrotArea.SheetMatchMain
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
# Moving caps in full inverse neighborhoods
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
  {a' b' : ℂ} {α β : C(I,ℂ)} {F : I × I → ℂ} {s t : I}

/-- In this neighborhood, the unmarked tip determines the class of
a cap starting at a mark. There may be several marks in total. -/
@[expose] public def OnlyTips (M U : Set ℂ) : Prop :=
  ∀ {a b : ℂ} {γ η : C(I,ℂ)}, a ∈ M → b ∈ M → OpenCap M U a γ →
    OpenCap M U b η → γ 1 = η 1 → Same M γ η

/-- Extend an outward cap by the initial part of a tip track. -/
@[expose] public def followTip (γ η : C(I,ℂ)) (e : γ 1 = η 0) (s : I) : C(I,ℂ) :=
  splice γ (pathPart η 0 s) (e.trans (pathPart_zero η 0 s).symm)

public theorem followTip_one (e : γ 1 = η 0) (s : I) : followTip γ η e s 1 = η s :=
  (splice_one _).trans (pathPart_one η 0 s)

/-- Track of the terminal tip. -/
@[expose] public def TipSquare.lastTrack (h : TipSquare M U V η ξ F) : C(I,ℂ) :=
  ⟨fun t => F (t,1),h.cont.comp (continuous_id.prodMk continuous_const)⟩

/-- Compact middle at time s of the motion. -/
@[expose] public def TipSquare.row (h : TipSquare M U V η ξ F) (s : I) : C(I,ℂ) :=
  ⟨fun t => F (s,t),h.cont.comp (continuous_const.prodMk continuous_id)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
