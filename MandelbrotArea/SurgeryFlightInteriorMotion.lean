module

public import MandelbrotArea.SurgeryFlightInteriorWeak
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
# Moving whole orbit disks through an isolated visit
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

public lemma motion (Ω : Source c k r R A B δ) (l : i < k)
    (m : x ∈ ball c (τ*R)) (w : τ ≤ 1/128) (g : ‖critical i c‖ ≤ T*r) :
    dist ((quad c)^[i+1] x) (critical (i+1) c) ≤ 16*τ*T^2*r^2 := by
  have p : 0 < τ := pos_of_mul_pos_left (dist_nonneg.trans_lt (mem_ball.mp m)) Ω.clear.pos.le
  have G := (physical_growth ((iterate_entire c _).mono (subset_univ _))
    (Ω.injective l) (z:=x) (by
      linarith only [mem_ball.mp m,mul_le_mul_of_nonneg_right w Ω.clear.pos.le,Ω.clear.pos])).1
  rw [← critical_eq,(state _ _ _).2.deriv] at G
  change dist ((quad c)^[i+1] x) _ ≤ 2*dist x c*‖dyn c (i+1)‖ at G
  linarith only [G,mul_le_mul_of_nonneg_right (mem_ball.mp m).le (norm_nonneg (dyn c (i+1))),
    mul_le_mul_of_nonneg_left (scaled_slope Ω l.le g) p.le]

public lemma at_target (Ω : Source c k r R A B δ) (l : i ≤ k)
    (m : x ∈ ball c (R/128)) (v : γ ≤ 1) (t : 1 ≤ T) (h : ‖critical j c‖ ≤ T*r)
    (s : dist ((quad c)^[i+1] x) (critical (j+1) c) < γ*r^2) :
    ‖critical i c‖ ≤ (2*(T+1))*r := by
  have e := dist_triangle ((quad c)^[i+1] x) (critical (j+1) c) c
  rw [square_distance,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at e
  rw [iterate_succ_apply',quad] at s
  have w : ‖(quad c)^[i] x‖ ≤ (T+1)*r := by
    apply le_of_sq_le_sq _ (by have := Ω.pos; positivity)
    linarith only [e,s,pow_le_pow_left₀ (norm_nonneg _) h 2,
      mul_le_mul_of_nonneg_right v (sq_nonneg r),mul_le_mul_of_nonneg_right t (sq_nonneg r),
      sq_nonneg r]
  linarith only [w,(Ω.comparable l m).1]

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
