module

public import MandelbrotArea.SurgeryFlightWindowThin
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
# One terminal image misses every earlier image of a chosen subdisk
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

public theorem free (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < δ) (v : 0 < η) (u : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k : ℕ} {r R : ℝ}, Source c k r R A B δ →
      ball x (η*R) ⊆ ball c (R/128) →
      ∃ z : ℂ, ball z (θ*R) ⊆ ball x (η*R) ∧ ∀ i < k, Avoid c k i (ball z (θ*R)) := by
  obtain ⟨μ,t,M,j,e,d,F⟩ := finite a b p v u
  obtain ⟨θ,q,_,G⟩ := many a b j e d M
  refine ⟨θ,q,?_⟩
  intro c x k r R Ω m
  obtain ⟨y,l,I,h,H,W⟩ := F Ω m
  obtain ⟨z,t,V⟩ := G Ω (l.trans m) h H
  refine ⟨z,t.trans l,?_⟩
  intro i f
  by_cases g : i ∈ I
  · exact V _ g
  exact (W i f g).mono t

public lemma Source.tower (Ω : Source c k r R A B δ)
    (m : U ⊆ ball c (R/128)) (s : ∀ i < k, Avoid c k i U)
    (a : η ≤ ‖x‖) (d : MapsTo (quad c) (ball x η) U) :
    Flight.Tower c (k+1) (ball x η) := by
  have j : ‖c‖ ≤ 2 := critical_bound Ω.returns.exceptional_mem.1 0
  have H : U ⊆ ball c R := m.trans (ball_subset_ball (by linarith only [Ω.clear.pos]))
  refine ⟨measurableSet_ball,?_,?_,?_⟩
  · rw [iterate_succ]
    exact Ω.clear.inj.comp (Flight.injective c a) (d.mono_right H)
  · rintro i l _ ⟨z,y,rfl⟩
    refine mem_ball_zero_iff.mpr (Flight.backward j l ?_)
    rw [iterate_succ_apply]
    have Q := Ω.clear.orbit le_rfl (z:=quad c z) (mem_closedBall.mpr
      (by linarith only [mem_ball.mp (m (d y)),Ω.clear.pos]))
    rw [dist_eq_norm] at Q
    linarith only [Q,norm_sub_norm_le ((quad c)^[k] (quad c z)) (critical k c),
      critical_bound Ω.returns.exceptional_mem.1 k]
  rintro (_|i) y l
  · omega
  apply disjoint_left.mpr
  rintro _ ⟨z,w,rfl⟩ ⟨v,t,f⟩
  rw [iterate_succ_apply,iterate_succ_apply] at f
  exact s i (Nat.lt_of_succ_lt_succ l) _ (d t) _ (d w) f

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
