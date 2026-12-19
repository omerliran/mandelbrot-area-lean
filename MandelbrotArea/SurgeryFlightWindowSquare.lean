module

public import MandelbrotArea.SurgeryFlightWindowFree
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
# Pulling a free disk back across the first quadratic map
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

public lemma size (a : 1 ≤ A) :
    0 < 1/(128*A) ∧ 1/(128*A) ≤ 1 ∧ A*(1/(128*A))^2 < 1/128 := by
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [a]),?_⟩
  field_simp
  linarith only [a]

public lemma Source.inside (Ω : Source c k r R A B δ)
    (s : ‖x‖ ≤ 1/(128*A)*r) : quad c x ∈ ball c (R/128) := by
  have a := one_pos.trans_le Ω.norm
  rw [mem_ball,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  apply lt_of_mul_lt_mul_left _ a.le
  have f := pow_le_pow_left₀ (norm_nonneg _) s 2
  rw [mul_pow] at f
  linarith only [Ω.scale,mul_le_mul_of_nonneg_left f a.le,
    mul_lt_mul_of_pos_right (size Ω.norm).2.2 (sq_pos_of_pos Ω.pos)]

public lemma capture (v : 0 < η) (p : 0 < r) (u : R ≤ r^2)
    (g : η*r ≤ ‖x‖) :
    ball (quad c x) (η^2/4*R) ⊆ quad c '' ball x (η/2*r) := by
  have b : AnalyticOnNhd ℂ (quad c) univ := iterate_entire c 1
  apply Subset.trans _ (koebe_quarter' (b.mono (subset_univ _))
    (Flight.injective c (by linarith only [g,mul_pos v p] : η/2*r ≤ ‖x‖)))
  apply ball_subset_ball
  rw [(quad_deriv c x).deriv,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg η),
    mul_le_mul_of_nonneg_left g (mul_pos v p).le]

public lemma within (p : 0 < r) (g : η*r ≤ ‖x‖)
    (m : z ∈ ball x (η/2*r)) (b : θ ≤ η/2) :
    θ*r ≤ ‖z‖ ∧ ball z (θ*r) ⊆ ball x (η*r) := by
  refine ⟨?_,refine_ball m p b⟩
  have W := mem_ball.mp m
  rw [dist_comm,dist_eq_norm] at W
  linarith only [W,g,norm_sub_norm_le x z,mul_le_mul_of_nonneg_right b p.le]

public lemma short (m : z ∈ ball x (η*r)) (u : ‖x‖+η*r ≤ d*r) :
    ‖z‖ ≤ d*r := by
  have W := mem_ball.mp m
  rw [dist_eq_norm] at W
  linarith only [W,u,norm_sub_norm_le z x]

public lemma Source.square (Ω : Source c k r R A B δ)
    (g : ‖x‖+η*r ≤ 1/(128*A)*r) (j : z ∈ ball x (η*r))
    (m : ball z (θ*r) ⊆ ball x (η*r)) (b : 2*θ*A ≤ σ) :
    MapsTo (quad c) (ball z (θ*r)) (ball (quad c z) (σ*R)) := by
  intro w h
  have y := mul_le_of_le_one_left Ω.pos.le (size Ω.norm).2.1
  have D : ‖w+z‖ ≤ 2*r := by
    linarith only [norm_add_le w z,short (m h) g,short j g,y]
  have T := mem_ball.mp h
  rw [dist_eq_norm] at T
  rw [mem_ball,dist_eq_norm,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  have E := congrArg (fun v : ℝ ↦ 2*θ*v) Ω.scale
  linarith only [mul_lt_mul_of_pos_right T (show 0 < 2*r by linarith only [Ω.pos]),
    mul_le_mul_of_nonneg_left D (norm_nonneg (w-z)),E,
    mul_le_mul_of_nonneg_right b Ω.clear.pos.le]

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
