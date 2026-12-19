module

public import MandelbrotArea.SurgeryFlightResponseRate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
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
# Projective estimates at every shielded return without a depth condition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}
variable {a₀ a₁ : ℂ}
open FlightWindow
variable {g₀ g₁ : ℕ → ℂ}
open QuadTransfer.Cutoff

public lemma half (e : ‖-2*x - y*z‖ ≤ 4*R*X) :
    ‖x - y*(-z/2)‖ ≤ 2*R*X := by
  rw [show -2*x-y*z = -2*(x-y*(-z/2)) by ring,norm_mul,norm_neg,Complex.norm_two] at e
  linarith only [e]

/-- Simultaneous control of all relative logarithmic positions and all
logarithmic derivative products by one parameter correction per power. -/
public theorem dual (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (N : ℕ) :
    ∃ A R r : ℝ, 1 ≤ A ∧ 1 ≤ R ∧ 0 < r ∧ ∀ {k : ℕ}, ‖critical k c‖ < r →
    Shielded c k B → ∀ m ≤ N, ∃ a : ℂ, ∀ i ≤ k,
      ‖pulse c k i m-pulse c k k m - (velocity c i-velocity c k)*a‖ ≤
        2*R*lineCost c k i A R N ∧
      ‖acceleration c k i m-rate c i*a‖ ≤ 2*R*rateCost c k i A R N := by
  obtain ⟨A,a,W⟩ := FlightWindow.source b
  obtain ⟨R,r,l,d,U⟩ := common s h b N
  refine ⟨A,R,r,a,l,d,?_⟩
  intro k t Y
  have Ω := W s Y (le_refl _)
  let I := Bool × Fin (k+1)
  let M := fun j : I ↦ if j.1 then rate c j.2.val else velocity c j.2.val-velocity c k
  let V := fun (j : I) (m : Fin (N+1)) ↦
    -2*(if j.1 then acceleration c k j.2.val m.val
      else pulse c k j.2.val m.val-pulse c k k m.val)
  let X := fun j : I ↦ if j.1 then rateCost c k j.2.val A R N
    else lineCost c k j.2.val A R N
  have p (j : I) : 0 < X j := by
    rcases j with ⟨b,i⟩
    cases b
    · exact line_positive Ω (Nat.le_of_lt_succ i.isLt) l N
    exact rate_positive a l c k i.val N
  have q (j : I) : Profile c k R (M j) (V j) (X j) := by
    rcases j with ⟨b,i⟩
    cases b
    · exact relative Ω (Nat.le_of_lt_succ i.isLt) l N
    exact response Ω (Nat.le_of_lt_succ i.isLt) l N
  obtain ⟨P,y⟩ := U t Y p q
  intro m z
  let u : Fin (N+1) := ⟨m,Nat.lt_succ_of_le z⟩
  refine ⟨-P u/2,?_⟩
  intro i v
  let j : Fin (k+1) := ⟨i,Nat.lt_succ_of_le v⟩
  exact ⟨half (y (false,j) u),half (y (true,j) u)⟩

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
