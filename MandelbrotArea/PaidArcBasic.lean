module

public import MandelbrotArea.MoveHitMain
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
# Shifting a physical sheet without changing the crossing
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
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}
  {a₀ b₀ : ℂ} {η : C(I,ℂ)} {ρ : ℂ → ℝ} {t₀ : I} {k : ℤ}

/-- Translate the physical inverse oppositely to the horizontal
coordinate, keeping its value at the same physical point. -/
@[expose] public def shiftedInverse (F : ℂ → ℂ) (k : ℤ) (r : ℝ) (z : ℂ) :=
  F (z + ((-k:ℤ):ℂ)*(r:ℂ))

public theorem shiftedInverse_cancel (F : ℂ → ℂ) (k : ℤ) (r : ℝ) (z : ℂ) :
    shiftedInverse F k r (z + (k:ℂ)*(r:ℂ)) = F z := by
  simp [shiftedInverse,add_assoc]

public theorem StripArc.ball_at (f : StripArc B i (quad x)^[n] η ζ)
    (b : ∀ u, (quad x)^[n] (η u) ∈ ball 0 R) (w₀ : t₀ ∈ Ioo 0 1) :
    B.strip i (ζ t₀) ∈ ball 0 R := by
  rw [show B.strip i (ζ t₀) = (quad x)^[n] (η t₀) from f.projects w₀]
  exact b _

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
