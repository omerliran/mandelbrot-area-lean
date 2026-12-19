module

public import MandelbrotArea.SurgeryFlightDeltaVelocity
public import MandelbrotArea.RimReturnGapNearSame
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Strong interior images avoid points having short access to zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightInterior

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}
open FlightWindow
variable {u : ℕ}

/-- The remaining orbit is long enough to cover any lag at most
`(k+1)/(u+1)`. -/
@[expose] public def Interior (k j u : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → (u+1)*q ≤ k+1 → j+q ≤ k+1

public lemma Interior.of_mul (l : (u+1)*j ≤ u*(k+1)) : Interior k j u := by
  intro q _ p
  exact Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_add,show (u+1)*(k+1) = u*(k+1)+(k+1) by ring]
    exact Nat.add_le_add l p) (Nat.succ_pos u)

public lemma no_access (Ω : Source c k r R A B δ) (p : 0 < q) (l : j+q ≤ k+1)
    (f : 32*α*A ≤ ε)
    (g : ε ≤ ‖dyn c j‖) (m : x ∈ ball c (R/128))
    (v : c ∈ ((quad c)^[q]) '' ball y (α*r^2)) :
    α*r^2 ≤ dist y ((quad c)^[j] x) := by
  have L : j ≤ k := by omega
  obtain ⟨z,t,n⟩ := v
  by_contra! h
  have Z : z ∈ ball ((quad c)^[j] x) (R/2*‖deriv ((quad c)^[j]) x‖/4) := by
    have d : 32*α*A ≤ 2*‖deriv ((quad c)^[j]) x‖ := f.trans (g.trans (Ω.deriv L m).2)
    rw [mem_ball]
    have k : 2*α*r^2 ≤ R/2*‖deriv ((quad c)^[j]) x‖/4 := by
      rw [← Ω.scale]
      linarith only [mul_le_mul_of_nonneg_right d Ω.clear.pos.le]
    exact ((dist_triangle z y _).trans_lt
      (by linarith only [mem_ball.mp t,h] : dist z y+dist y ((quad c)^[j] x) < 2*α*r^2)).trans_le k
  obtain ⟨w,W,rfl⟩ := koebe_quarter' ((iterate_entire c j).mono (subset_univ _))
    ((Ω.injective L).mono (Ω.room m)) Z
  have Q : q+j = q+j-1+1 := by omega
  rw [← iterate_add_apply,Q,iterate_succ_apply',quad] at n
  exact Ω.clear.avoids _ (show q+j-1 ≤ k by omega) w (Ω.room m W)
    (sq_eq_zero_iff.mp (add_right_cancel (n.trans (zero_add c).symm)))

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
