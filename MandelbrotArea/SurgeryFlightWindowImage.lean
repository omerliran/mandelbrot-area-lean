module

public import MandelbrotArea.SurgeryFlightWindowGrowth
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
# A disk in the image of a strong visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightWindow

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

namespace Source
variable (Ω : Source c k r R A B δ)
include Ω

public lemma large (l : i ≤ k) (f : ‖critical i c‖ ≤ 4*r) (e : ε ≤ ‖dyn c (i+1)‖)
    (m : x ∈ ball c (R/128)) :
    ε*r ≤ 16*A*R*‖_root_.deriv ((quad c)^[i]) x‖ := by
  rw [critical_step] at e
  have y := mul_le_mul_of_nonneg_right (Ω.deriv l m).2 (sq_nonneg r)
  have z := congrArg (fun u : ℝ ↦ u*‖_root_.deriv ((quad c)^[i]) x‖) Ω.scale
  have p : ε ≤ 8*r*‖dyn c i‖ := by
    linarith only [e,mul_le_mul_of_nonneg_right f (norm_nonneg (dyn c i))]
  linarith only [y,z,mul_le_mul_of_nonneg_right p Ω.pos.le]

public lemma cover (l : i ≤ k) (f : ‖critical i c‖ ≤ 4*r) (e : ε ≤ ‖dyn c (i+1)‖)
    (m : x ∈ ball c (R/128)) (a : 0 < η) (u : η ≤ 1/2) (v : 0 < ε)
    (t : 128*A*θ ≤ η*ε) :
    closedBall ((quad c)^[i] x) (θ*r) ⊆ (quad c)^[i] '' ball x (η*R) := by
  have b := one_pos.trans_le Ω.norm
  have Q : ball x (η*R) ⊆ ball c R := by
    apply Subset.trans _ (Ω.room m)
    apply ball_subset_ball
    linarith only [mul_le_mul_of_nonneg_right u Ω.clear.pos.le]
  apply Subset.trans _ (koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    ((Ω.injective l).mono Q))
  apply closedBall_subset_ball
  apply lt_of_mul_lt_mul_left _ b.le
  linarith only [mul_le_mul_of_nonneg_right t Ω.pos.le,
    mul_le_mul_of_nonneg_left (Ω.large l f e m) a.le,mul_pos (mul_pos a v) Ω.pos]

public lemma near (l : i ≤ k) (f : ‖critical i c‖ ≤ 4*r)
    (m : x ∈ ball c (R/128)) :
    r ≤ 2*A*‖(quad c)^[i] x‖ ∧ ‖(quad c)^[i] x‖ ≤ 8*r := by
  obtain ⟨u,v⟩ := Ω.comparable l m
  constructor
  · linarith only [Ω.earlier i l,mul_le_mul_of_nonneg_left u (zero_le_one.trans Ω.norm)]
  linarith only [f,v]

public lemma terminal (m : x ∈ ball c (R/128)) : ‖(quad c)^[k] x‖ ≤ 2*r := by
  rw [← Ω.final]
  exact (Ω.comparable le_rfl m).2

end Source

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
