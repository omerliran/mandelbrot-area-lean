module

public import MandelbrotArea.SurgeryFlightWindowFinite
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
# Separation from a marked earlier image on an arbitrary source disk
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

public lemma Source.inherit (Ω : Source c k r R A B δ)
    (v : ‖y‖ ≤ 8*r) : WideFlat.Shield c k ‖y‖ (64*B) := by
  intro z m
  obtain ⟨i,l,f⟩ := m
  have Q := Ω.shield i l z f
  rw [Ω.final] at Q
  linarith only [Q,pow_le_pow_left₀ (norm_nonneg _) v 2]

public theorem one (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < μ) (v : 0 < η) (u : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c x : ℂ} {k i : ℕ} {r R δ : ℝ}, Source c k r R A B δ →
      x ∈ ball c (R/128) → Marked c k r μ i →
      ∃ z ∈ ball x (η/2*R), ε*r < dist ((quad c)^[k] z) ((quad c)^[i] z) := by
  let γ := min 1 (η*μ/(2048*A))
  have g : 0 < γ := by unfold γ; positivity
  have q : 128*A*(8*γ) ≤ η/2*μ := by
    have F := (le_div_iff₀ (by positivity : 0 < 2048*A)).mp
      (show γ ≤ η*μ/(2048*A) from min_le_right _ _)
    linarith only [F]
  obtain ⟨ε,e,H⟩ := WideFlat.no_return
    (show 1 ≤ 64*B by linarith only [b]) g (min_le_left _ _)
  refine ⟨ε*γ/(2*A),by positivity,?_⟩
  rintro c x k i r R δ Ω m ⟨l,t,d⟩
  let y := (quad c)^[i] x
  have G : r ≤ 2*A*‖y‖ ∧ ‖y‖ ≤ 8*r := Ω.near l.le t m
  have J : 0 < ‖y‖ := pos_of_mul_pos_right (Ω.pos.trans_le G.1) (by positivity)
  have N : ¬ WideFlat.DiskAt c y (k-i) (γ*‖y‖) ε :=
    fun h ↦ H Ω.returns J (Ω.inherit G.2) ⟨k-i,by omega,by omega,h⟩
  unfold WideFlat.DiskAt at N
  push Not at N
  obtain ⟨w,o,h⟩ := N
  have W : w ∈ closedBall y (8*γ*r) := by
    rw [mem_closedBall]
    linarith only [mem_closedBall.mp o,mul_le_mul_of_nonneg_left G.2 g.le,mul_pos g Ω.pos]
  obtain ⟨z,T,f⟩ := Ω.cover l.le t d m (half_pos v) (by linarith only [u]) p q W
  rw [← f,← iterate_add_apply,Nat.sub_add_cancel l.le] at h
  refine ⟨z,T,lt_of_le_of_lt ?_ h⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left G.1 (mul_pos e g).le]

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
