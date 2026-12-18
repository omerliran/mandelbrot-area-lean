module

public import MandelbrotArea.RescaleCylinder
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
# Uniform clearance and short steps in the original plane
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

@[expose] public def accessible (U : Set ℂ) (A b : ℝ) :=
  {z : ℂ | ‖z‖ ≤ A ∧ ∀ x ∈ U, b ≤ dist z x}

@[expose] public def Crossing (V : Set ℂ) (δ : ℝ) (a z : ℂ) :=
  ∀ P : ℂ → Prop, P a → (∀ x ∈ V, ∀ y ∈ V, dist x y ≤ δ → P x → P y) → P z

public lemma between (s : Coherent S M ε) (v : Represents S U) (k : M+1 ≤ R)
    (t : z ∈ closedBall (0:ℂ) (2*R)) (p : 0 < r) (e : OpenLane S r z)
    (h : 1/r ≤ A) (w : b ≤ r/(1+Real.exp (2*R))^2) :
    bridgeAt z ∈ accessible U A b := by
  have d := project s e
  have a := p.trans_le d
  constructor
  · rw [bridgeAt,norm_inv,← one_div]
    exact (one_div_le_one_div_of_le p d).trans h
  intro y u
  obtain ⟨x,i,m⟩ := v y u
  have q : M ≤ 2*R := by linarith only [k,(norm_nonneg _).trans (s.bound _ i)]
  have g := (pole_bounds (mem_closedBall_zero_iff.mp t)).2.2
  have j := (pole_bounds ((s.bound _ i).trans q)).2.2
  apply w.trans
  rw [div_le_iff₀ (by positivity),sq,mul_comm]
  have y' := e _ i
  rw [quotient a m] at y'
  exact y'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul g j (norm_nonneg _) (by positivity)) dist_nonneg)

public lemma same_lane (s : Coherent S M ε) (v : OpenLane S r z) (w : OpenLane S r x)
    (p : 0 < r) (h : dist (exp z) (exp x) ≤ δ*r^2) :
    dist (bridgeAt z) (bridgeAt x) ≤ δ := by
  have l := project s v
  have t := project s w
  have a := norm_pos_iff.mp (p.trans_le t)
  have b : (1-exp x)*bridgeAt x = 1 := mul_inv_cancel₀ a
  rw [quotient (p.trans_le l) b] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul l t p.le (norm_nonneg _))
    dist_nonneg).trans (by rw [mul_comm]; rwa [sq] at h)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
