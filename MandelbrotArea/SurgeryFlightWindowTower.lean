module

public import MandelbrotArea.SurgeryFlightWindowSquare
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
# A full disjoint tower inside any small test disk at a shielded strong return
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

public theorem physical (a : 1 ≤ A) (b : 1 ≤ B) (d : 0 < δ) (p : 0 < η) (u : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η/2 ∧
      ∀ {c x : ℂ} {k : ℕ} {r R : ℝ}, Source c k r R A B δ → η*r ≤ ‖x‖ →
      ‖x‖+η*r ≤ 1/(128*A)*r →
      ∃ z ∈ ball x (η/2*r), Flight.Tower c (k+1) (ball z (θ*r)) := by
  obtain ⟨σ,q,H⟩ := free a b d (show 0 < η^2/4 by positivity)
    (by linarith only [pow_le_pow_left₀ p.le u 2])
  let θ := min (η/2) (σ/(2*A))
  have e : 0 < θ := by unfold θ; positivity
  have m : θ ≤ η/2 := min_le_left _ _
  have f : 2*θ*A ≤ σ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp
      (show θ ≤ σ/(2*A) from min_le_right _ _)]
  refine ⟨θ,e,m,?_⟩
  intro c x k r R Ω g h
  have y := Ω.pos
  have Z := capture (c:=c) p y Ω.width g
  have X : ball (quad c x) (η^2/4*R) ⊆ ball c (R/128) := by
    intro w j
    obtain ⟨v,t,rfl⟩ := Z j
    exact Ω.inside (short (ball_subset_ball (by linarith only [mul_pos p y]) t) h)
  obtain ⟨w,v,l⟩ := H Ω X
  obtain ⟨z,t,rfl⟩ := Z (v (mem_ball_self (mul_pos q Ω.clear.pos)))
  obtain ⟨j,o⟩ := within y g t m
  refine ⟨z,t,Ω.tower (v.trans X) l j ?_⟩
  exact Ω.square h (o (mem_ball_self (mul_pos e y))) o f

public theorem tower (b : 1 ≤ B) (d : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η/2 ∧
      ∀ {c x : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      η ≤ ‖x‖ → ‖x‖+η ≤ ρ →
      ∃ z ∈ ball x (η/2), Flight.Tower c (k+1)
        (ball (critical k c*z) (‖critical k c‖*θ)) := by
  obtain ⟨A,a,F⟩ := source b
  obtain ⟨u,v,_⟩ := size a
  refine ⟨_,u,v,?_⟩
  intro η p t
  obtain ⟨θ,q,l,H⟩ := physical a b d p t
  refine ⟨θ,q,l,?_⟩
  intro c x k s h e y z
  have r := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨w,m,g⟩ := H (x:=critical k c*x) (F s h e)
    (by rw [norm_mul,mul_comm η]; exact mul_le_mul_of_nonneg_left y r.le)
    (by rw [norm_mul]; linarith only [mul_le_mul_of_nonneg_right z r.le])
  refine ⟨w/critical k c,?_,?_⟩
  · rw [mem_ball,dist_eq_norm,div_sub' (s.no_center k),norm_div,div_lt_iff₀ r]
    rwa [mem_ball,dist_eq_norm] at m
  rw [mul_div_cancel₀ _ (s.no_center k),mul_comm _ θ]
  exact g

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
