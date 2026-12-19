module

public import MandelbrotArea.SurgeryFlightInteriorMotion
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
# A common positive return time bound along an initial tower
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

/-- Each level through `j+1` avoids itself for the following `N` iterates.
The common waiting time can be much longer than the initial tower. -/
@[expose] public def Protected (c : ℂ) (j N : ℕ) (U : Set ℂ) : Prop :=
  ∀ i ≤ j+1, ∀ p : ℕ, 0 < p → p ≤ N →
    Disjoint (((quad c)^[i]) '' U) (((quad c)^[p+i]) '' U)

public lemma protect (Ω : Source c k r R A B δ) (t : 1 ≤ T) (h : ‖critical j c‖ ≤ T*r)
    (l : j+N < k) (a : τ ≤ 1/128) (w : γ ≤ 1)
    (v : 64*τ*(2*(T+1))^2 ≤ γ)
    (u : ∀ p : ℕ, 0 < p → p ≤ N →
      γ*r^2 ≤ dist (critical (p+j+1) c) (critical (j+1) c)) :
    Protected c j N (ball c (τ*R)) := by
  intro i m p f g
  apply disjoint_left.mpr
  rintro _ ⟨x,b,rfl⟩ ⟨y,d,e⟩
  have E := congrArg ((quad c)^[j+1-i]) e
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel m,
    show j+1-i+(p+i) = p+j+1 by omega] at E
  have F : ‖critical j c‖ ≤ (2*(T+1))*r := by
    linarith only [h,mul_le_mul_of_nonneg_right t Ω.pos.le,Ω.pos]
  have G : γ*r^2 > 0 := by
    have q := dist_nonneg.trans_lt (mem_ball.mp b)
    have o := pos_of_mul_pos_left q Ω.clear.pos.le
    have q' : 0 < 64*τ*(2*(T+1))^2 := by positivity
    exact mul_pos (q'.trans_le v) (sq_pos_of_pos Ω.pos)
  have V := mul_le_mul_of_nonneg_right v (sq_nonneg r)
  have L := motion Ω (by omega : j < k) b a F
  have W : ‖critical (p+j) c‖ ≤ (2*(T+1))*r := by
    apply at_target Ω (by omega : p+j ≤ k) (x:=y) _ w t h
    · rw [E]
      linarith only [L,G,V]
    exact ball_subset_ball (by
      linarith only [mul_le_mul_of_nonneg_right a Ω.clear.pos.le]) d
  have Y := motion Ω (by omega : p+j < k) d a W
  rw [E,dist_comm] at Y
  linarith only [L,Y,V,G,u p f g,
    dist_triangle (critical (p+j+1) c) ((quad c)^[j+1] x) (critical (j+1) c)]

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
