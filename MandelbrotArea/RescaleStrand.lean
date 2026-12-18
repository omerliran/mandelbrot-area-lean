module

public import MandelbrotArea.RescaleLogChart
public import MandelbrotArea.RescaleCount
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
# Tracking a branch through a contact with the diagonal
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
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

public structure Meeting where
  c : ℂ
  R : ℝ
  r : ℝ
  D : ℝ
  H : ℝ
  n : ℕ
  a : ℂ
  g : ℂ → ℂ
  pos : 0 < r
  core : Core c R r D H
  free : clear c R n
  loc : a ∈ closedBall c r
  target : g a = a
  last : Pull c R n g

public structure Strand (m : Meeting) (M : ℝ) (Y F : ℂ → ℂ) : Prop where
  earlier : ∃ i < m.n, Pull m.c m.R i Y
  zero : F m.a = 0
  cont : ContinuousOn F (closedBall m.c m.r)
  bound : ∀ z ∈ closedBall m.c m.r, ‖F z‖ ≤ M
  atPoint : ∀ z ∈ closedBall m.c m.r, (1-exp (F z))*(Y z-z) = m.g z-z

variable {m₀ : Meeting}

public lemma Meeting.center (m₀ : Meeting) : m₀.c ∈ closedBall m₀.c m₀.r :=
  mem_closedBall_self m₀.pos.le

public lemma Strand.ne (u : Strand m₀ M Y F) (t : z ∈ ball m₀.c m₀.R) : Y z ≠ z := by
  obtain ⟨i,k,d⟩ := u.earlier
  exact d.ne m₀.free k z t

public lemma Strand.sep (u : Strand m₀ M Y F) (v : Strand m₀ M Z G)
    (t : z ∈ ball m₀.c m₀.R) (e : x ∈ ball m₀.c m₀.R) (h : Y x ≠ Z x) : Y z ≠ Z z := by
  obtain ⟨i,k,d⟩ := u.earlier
  obtain ⟨j,l,b⟩ := v.earlier
  exact fun a ↦ h ((agreement m₀.free t k.le l.le d b a).2 e)

public lemma Strand.weight (u : Strand m₀ M Y F) (t : z ∈ closedBall m₀.c m₀.r) :
    dist (exp (F z)) 1 * dist (Y z) z = dist (m₀.g z) z := by
  rw [dist_comm (exp (F z)),dist_eq_norm,dist_eq_norm,dist_eq_norm,← norm_mul,u.atPoint z t]

public lemma Strand.transfer (u : Strand m₀ M Y F) (v : Strand m₀ M Z G)
    (t : z ∈ closedBall m₀.c m₀.r) :
    dist (exp (F z)) (exp (G z)) * dist (Y z) z = dist (exp (G z)) 1 * dist (Y z) (Z z) := by
  have b : (exp (F z)-exp (G z))*(Y z-z) = (1-exp (G z))*(Y z-Z z) := by
    linear_combination v.atPoint z t - u.atPoint z t
  rw [dist_comm (exp (G z)) 1,dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    ← norm_mul,← norm_mul,b]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
