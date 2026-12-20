module

public import MandelbrotArea.RimReturnPlaneLagFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A uniform obstruction at a derivative of infinite multiplicative order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- The conclusions below are uniform over all commuting pairs on
a common disk. The first map may be tested at a moving point. -/
public theorem nonresonant (p : 0 < R) (u : 0 < σ) (K : ℝ)
    (b : a ≠ 0) (m : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {F G : ℂ → ℂ} {z w : ℂ},
      AnalyticOnNhd ℂ F univ → AnalyticOnNhd ℂ G univ →
      (∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ K) →
      (∀ z ∈ ball (0:ℂ) R, ‖G z‖ ≤ K) →
      (∀ z, G (F z) = F (G z)) →
      ‖z‖ ≤ R/2 → σ ≤ dist (F z) z →
      ‖w‖ ≤ δ → ‖F w‖ ≤ δ → dist (deriv F w) 1 ≤ δ →
      ‖G 0‖ ≤ δ → dist (deriv G 0) a ≤ δ → False := by
  by_contra! H
  let d := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have D : Tendsto d (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose U V Z W A B C E M Y I J X O P Q using fun n ↦ H (d n) (by unfold d; positivity)
  obtain ⟨F,f,K₀⟩ := converge_disk L A C
  obtain ⟨G,g,K₁⟩ := converge_disk L B E
  have r := mem_ball_self (x:=(0:ℂ)) p
  have T := K₀ 0 r W (squeeze_pair (a:=0) D (by simpa using J))
  have FF : F 0 = 0 := tendsto_nhds_unique T.1 (squeeze_pair D (by simpa using X))
  have FD : deriv F 0 = 1 := tendsto_nhds_unique T.2 (squeeze_pair D O)
  have S := K₁ 0 r (fun _ ↦ 0) tendsto_const_nhds
  have GG : G 0 = 0 := tendsto_nhds_unique S.1 (squeeze_pair D (by simpa using P))
  have GD : deriv G 0 = a := tendsto_nhds_unique S.2 (squeeze_pair D (fun n ↦ (Q n).1))
  have U₀ : ¬ ∀ᶠ z in 𝓝 (0:ℂ), F z = z := by
    intro h
    have W := f.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_ball (0:ℂ) R).isPreconnected r h
    obtain ⟨z,V₀⟩ := Univalent.cluster L Z Y
    have l := mem_ball_zero_iff.mpr ((le_of_tendsto' V₀.norm Y).trans_lt (half_lt_self p))
    have L₀ := ge_of_tendsto' ((K₀ z l Z V₀).1.dist V₀) I
    rw [W l,dist_self] at L₀
    exact u.not_ge L₀
  have U₁ : ∀ᶠ z in 𝓝 (0:ℂ), G (F z) = F (G z) := by
    filter_upwards [ball_mem_nhds _ p,
      (f 0 r).continuousAt (isOpen_ball.mem_nhds (show F 0 ∈ ball 0 R by rwa [FF])),
      (g 0 r).continuousAt (isOpen_ball.mem_nhds (show G 0 ∈ ball 0 R by rwa [GG]))]
      with z h i j
    have v := (K₀ z h (fun _ ↦ z) tendsto_const_nhds).1
    have w := (K₁ z h (fun _ ↦ z) tendsto_const_nhds).1
    exact tendsto_nhds_unique_of_eventuallyEq (K₁ _ i _ v).1 (K₀ _ j _ w).1
      (Eventually.of_forall fun n ↦ M n z)
  obtain ⟨n,N,k⟩ := resonance (f 0 r) FF FD U₀ (g 0 r) GG (GD ▸ b) U₁
  exact m n N (by rwa [GD] at k)

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
