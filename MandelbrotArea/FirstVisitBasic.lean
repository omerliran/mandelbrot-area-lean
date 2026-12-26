module

public import MandelbrotArea.VisitPoolMain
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
# Order by first contact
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

/-- First visit to a component other than the initial one, with a
bound on all components of the closed prefix including these two. -/
public structure EarlyHit (E : Passage A) (B : Layout Idx) (P G : ℂ → ℂ)
    (J : Set ℝ) (h : ℕ) (T : Set ℂ) (s t : ℝ) : Prop where
  target : T ∈ B.lifted P
  first : FirstOn E G J T s t
  finite : (E.met B P G s t).Finite
  small : (E.met B P G s t).ncard ≤ h+1

/-- First contact times on the whole set visited by a given prefix,
including time zero at its initial component. -/
public structure HitTimes (E : Passage A) (B : Layout Idx) (P G : ℂ → ℂ)
    (s t : ℝ) (θ₁ : Set ℂ → ℝ) : Prop where
  time : ∀ T ∈ E.met B P G s t, θ₁ T ∈ Icc 0 t
  hits : ∀ T ∈ E.met B P G s t, E.rise G s (θ₁ T) ∈ T
  before : ∀ T ∈ E.met B P G s t, ∀ u ∈ Ico 0 (θ₁ T), E.rise G s u ∉ T

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
