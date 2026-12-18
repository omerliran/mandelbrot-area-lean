module

public import MandelbrotArea.RescaleColor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A crossing between the two ends of a logarithmic cylinder
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Growth.Grid Growth.Grid.Paint
variable {M η : ℝ} {P : ℂ → Prop}

/-- An invariant with no local change on the safe part of the
square cannot separate the two ends. -/
public theorem traverse (s : Coherent S M ε) (u : 3*r ≤ ε)
    (h : ∀ z, ¬OpenLane S r z → Above S r z ∨ Below S r z)
    (l : M+1 ≤ R) (p : 0 < η) (b : η ≤ r)
    (a : ∀ z : ℂ, z.re = -R → OpenLane S r z ∧ P z)
    (d : ∀ z : ℂ, z.re = R → OpenLane S r z ∧ ¬P z)
    (j : ∀ z ∈ closedBall (0:ℂ) (2*R), ∀ w ∈ closedBall (0:ℂ) (2*R),
      dist (exp z) (exp w) ≤ η → OpenLane S r z → OpenLane S r w → (P z ↔ P w)) :
    False := by
  obtain ⟨X,h'⟩ := color h P
  have v : 0 < R := by linarith only [l,(norm_nonneg _).trans (s.bound 0 s.zero)]
  let D := min 1 (η/(2*Real.exp (2*R)))
  have k : 0 < D := by unfold D; positivity
  have e : D ≤ 1 := min_le_left _ _
  have q := (le_div_iff₀ (by positivity : 0 < 2*Real.exp (2*R))).mp
    (show D ≤ _ from min_le_right _ _)
  refine Growth.Grid.rectangle (X:=X) v k ?_
    (fun z _ t ↦ (h'.start _).mpr (a z t))
    (fun z _ t ↦ (h'.stop _).mpr (d z t))
    (fun _ _ ↦ h'.bottom s l) (fun _ _ ↦ h'.top s l)
  intro z m w n t
  have g : dist (exp z) (exp w) ≤ η :=
    (variation e t.le (mem_closedBall_zero_iff.mp n)).trans (by linarith only [q])
  exact h'.compatible s u (t.le.trans e) (g.trans b) (j z m w n g)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
