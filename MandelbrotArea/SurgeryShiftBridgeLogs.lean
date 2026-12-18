module

public import MandelbrotArea.SurgeryShiftBridgeMeeting
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Logarithmic coordinates centered on the shifted critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

public structure Branch (m : MeetingAt) (M : ℝ) (Y F : ℂ → ℂ) : Prop where
  key : Track m Y
  zero : F m.a = 0
  cont : ContinuousOn F (closedBall m.c m.r)
  bound : ∀ z ∈ closedBall m.c m.r, ‖F z‖ ≤ M
  atPoint : ∀ z ∈ closedBall m.c m.r, (1-exp (F z))*(Y z-m.Q z) = m.g z-m.Q z

@[expose] public def All (m : MeetingAt) (M : ℝ) :=
  ∀ Y, Track m Y → ∃ F, Branch m M Y F

public theorem all (t : 1 ≤ T)
    (p₀ : Punctures.Core m₀.c R m₀.r m₀.D m₀.H) (γ : R ≤ m₀.R)
    (d : ∀ Y, Track m₀ Y → ∀ z ∈ ball m₀.c R, dist (Y z) (m₀.g z) ≤ T*dist (Y z) (m₀.Q z)) :
    All m₀ (Punctures.cost m₀.H 1*T+T) := by
  intro Y u
  let f := fun z ↦ (Y z-m₀.g z)/(Y z-m₀.Q z)
  have p (z) (h : z ∈ ball m₀.c m₀.R) := sub_ne_zero.mpr (u.ne h)
  have l : AnalyticOnNhd ℂ f (ball m₀.c m₀.R) :=
    fun z h ↦ ((u.ana z h).sub (m₀.last z h)).div ((u.ana z h).sub (m₀.ana z h)) (p z h)
  have n (z) (h : z ∈ ball m₀.c m₀.R) : f z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (u.other h)) (p z h)
  have b : f m₀.a = 1 := by
    unfold f
    rw [m₀.target,div_self (p _ (m₀.core.inside m₀.loc))]
  have u₀ : ball m₀.c R ⊆ ball m₀.c m₀.R := ball_subset_ball γ
  have h (z) (v : z ∈ ball m₀.c R) : ‖f z‖ ≤ T := by
    unfold f
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (p z (u₀ v))),
      ← dist_eq_norm,← dist_eq_norm]
    exact d Y u z v
  obtain ⟨F,w,y,z⟩ := lift p₀ m₀.loc t (l.mono u₀) (fun z v ↦ n z (u₀ v)) b h
  refine ⟨F,u,w,y,fun i j ↦ (z i j).2,?_⟩
  intro x v
  have k := (div_eq_iff (p x (m₀.core.inside v))).mp (z x v).1
  linear_combination k

public lemma Branch.weight (u : Branch m₀ M Y F) (t : z ∈ closedBall m₀.c m₀.r) :
    dist (exp (F z)) 1 * dist (Y z) (m₀.Q z) = dist (m₀.g z) (m₀.Q z) := by
  rw [dist_comm (exp (F z)),dist_eq_norm,dist_eq_norm,dist_eq_norm,← norm_mul,u.atPoint z t]

public lemma Branch.transfer (u : Branch m₀ M Y F) (v : Branch m₀ M Z G)
    (t : z ∈ closedBall m₀.c m₀.r) :
    dist (exp (F z)) (exp (G z)) * dist (Y z) (m₀.Q z) =
      dist (exp (G z)) 1 * dist (Y z) (Z z) := by
  have b : (exp (F z)-exp (G z))*(Y z-m₀.Q z) = (1-exp (G z))*(Y z-Z z) := by
    linear_combination v.atPoint z t - u.atPoint z t
  rw [dist_comm (exp (G z)) 1,dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    ← norm_mul,← norm_mul,b]

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
