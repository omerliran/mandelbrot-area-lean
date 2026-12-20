module

public import MandelbrotArea.RimReturnPlaneMotionPhase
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
# A fixed phase window for all accuracies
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

public theorem step_control (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ R M : ℝ, 0 < R ∧ 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
      LocalStep c (I₀ v) (J₁ v-I₀ v) ‖critical (κ₀ v) c‖ R M ε := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b₀
  have P := one_pos.trans_le a
  have Q := one_pos.trans_le t
  let d := (1/16)*η/(16*T*A)
  have p : 0 < d := by unfold d; positivity
  let R := min (d/4) ((1/16)/(16*(T+1)/d)*d)
  have r : 0 < R := by unfold R; positivity
  have g : R < d/2 := lt_of_le_of_lt (min_le_left ..) (by linarith only [p])
  have y : 16*(T+1)/d*(R/d) ≤ 1/16 := by
    rw [← le_div_iff₀' (by positivity : 0 < 16*(T+1)/d),div_le_iff₀ p]
    exact min_le_right ..
  refine ⟨R,4*(T+1)/d+1,r,le_add_of_nonneg_left (by positivity),?_⟩
  intro ε u
  filter_upwards [w _ (lt_min u (lt_min one_pos (by positivity :
    0 < (1/2)^2*η/(8*T*A))))] with v h
  have Ω := F s h.1 (norm_nonneg _)
  have E : Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε :=
    { h.2 with gap := h.2.gap.trans (min_le_left ..) }
  exact phase_step_bounds s E p Q (fun z l ↦
    lag_bound Ω t h.2 ((min_le_right ..).trans (min_le_left ..)) (mem_ball_zero_iff.mp l))
    (phase_origin s Ω t h.2 ((min_le_right ..).trans (min_le_right ..))) g y

public lemma price_sum (c z : ℂ) (n m : ℕ) :
    ‖mulAt c z (n+m)‖ = ‖mulAt c ((quad c)^[n] z) m‖ * ‖mulAt c z n‖ := by
  have D : Differentiable ℂ (quad c) := fun x ↦ (state c x 1).2.differentiableAt
  have J (z : ℂ) (n : ℕ) : mulAt c z n = deriv ((quad c)^[n]) z := (state c z n).2.deriv.symm
  rw [J,J,J,Nat.add_comm,iterate_add,deriv_comp z (D.iterate _ _) (D.iterate _ _),norm_mul]

public lemma LocalStep.suffix {q h : ℕ} (v : LocalStep c i q r R M ε)
    (l : dist z (critical i c) ≤ R*r) (g : ‖mulAt c z (q+h)‖ ≤ K) :
    ‖mulAt c ((quad c)^[q] z) h‖ ≤ 16*K := by
  rw [price_sum] at g
  linarith only [g,mul_le_mul_of_nonneg_left (v.lower _ l)
    (norm_nonneg (mulAt c ((quad c)^[q] z) h))]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
