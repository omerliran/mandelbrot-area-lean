module

public import MandelbrotArea.SurgeryFlightInteriorShield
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
# Uniformly finite local postcritical sets at strong interior visits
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

public lemma size (p : 0 < r) (w : α ≤ 1) (t : 1 ≤ T)
    (g : ‖critical j c‖ ≤ T*r)
    (h : dist (critical (i+1) c) (critical (j+1) c) < α*r^2) :
    ‖critical i c‖ ≤ (T+1)*r := by
  have e := dist_triangle (critical (i+1) c) (critical (j+1) c) c
  rw [square_distance,square_distance] at e
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) g 2,e,h,
    mul_le_mul_of_nonneg_right w (sq_nonneg r),mul_le_mul_of_nonneg_right t (sq_nonneg r),
    sq_nonneg r]

public theorem finite (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ u : ℕ, ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧
      ∀ {c : ℂ} {k j : ℕ} {r R δ : ℝ},
      Source c k r R A B δ → Interior k (j+1) u →
      ε ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*r →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧
        dist (critical (i+1) c) (critical (j+1) c) < α*r^2) →
        I.card ≤ N ∧ ∀ i ∈ I, θ < ‖dyn c (i+1)‖ := by
  let α := min (ε/(32*A)) 1
  have p : 0 < α := by unfold α; positivity
  have v : α ≤ 1 := min_le_right _ _
  have w : 32*α*A ≤ ε := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 32*A)).mp
      (show α ≤ ε/(32*A) from min_le_left _ _)]
  refine ⟨α,p,?_⟩
  intro u
  have f : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨θ,d,H⟩ := excluded b f p u
  obtain ⟨N,G⟩ := Sweep.count b f d
  refine ⟨θ,N,d,?_⟩
  intro c k j r R δ Ω m y g I L
  have h (i) (l : i ∈ I) := FlightInterior.size Ω.pos v t g (L i l).2
  have U (i) (l : i ∈ I) : θ < ‖dyn c (i+1)‖ := by
    by_contra! z
    have D := H Ω m (w.trans y) (mem_ball_self (by have := Ω.clear.pos; positivity))
      (L i l).1 (h i l) z
    rw [← critical_eq] at D
    exact (L i l).2.not_ge D
  exact ⟨G Ω.returns Ω.shield (fun i l ↦
    ⟨(L i l).1,by rw [Ω.final]; exact h i l,(U i l).le⟩),U⟩

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
