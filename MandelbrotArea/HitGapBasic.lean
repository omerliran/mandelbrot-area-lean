module

public import MandelbrotArea.FirstVisitMain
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
# A physical gap leading into a new component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {ρ : ℂ → ℝ} {a₀ a₁ b₀ b₁ : ℂ} {η : C(I,ℂ)} {ζ : I → ℂ}

/-- The physical gap at a first hit with bounded prefix count.
The lifted path runs from another component to the chosen target. -/
public structure HitGap (E : Passage A) (B : Layout Idx) (P G : ℂ → ℂ)
    (J : Set ℝ) (h : ℕ) (T M : Set ℂ) (D : ℂ → Set ℂ)
    (s r t : ℝ) (a b : ℂ) : Prop where
  hit : EarlyHit E B P G J h T s t
  gap : DiskGap M D (E.leaf s) r t a b
  start : E.rise G s r ∈ B.others P T

public theorem EarlyHit.hit_gap [Finite Idx] (a₀ : EarlyHit E B P G J h T s t)
    (l : LiftedLane E B x n U P G F J i Y) (p₀ : DiskMatch B x n M D) :
    ∃ r a b, HitGap E B P G J h T M D s r t a b := by
  obtain ⟨r,a,b,g,e,_⟩ := a₀.gap l p₀
  exact ⟨r,a,b,a₀,g,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
