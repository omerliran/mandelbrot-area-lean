module

public import MandelbrotArea.RimReturnPlaneLagPrior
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
# The same limiting derivative before and after squaring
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

public lemma factor (s : InfiniteReturns c) (k i j : ℕ) :
    dyn c (j+1)/dyn c (i+1) = (dyn c j/dyn c i) *
      (Moment.point c k j/Moment.point c k i) := by
  rw [dyn_succ,dyn_succ,Moment.point,Moment.point]
  have v := s.nonzero i
  have u := s.no_center i
  have w := s.no_center k
  field_simp

public theorem exit_limit (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε)
    (v : Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) l (𝓝 a)) :
    Tendsto (fun i ↦ dyn c (σ₀ i+1)/dyn c (ν₀ i+1)) l (𝓝 a) := by
  obtain ⟨α,p,_,H⟩ := Extension.base b
  have u : Tendsto (fun i ↦ Moment.point c (κ₀ i) (σ₀ i) /
      Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [h (ε*α/2) (by positivity)] with i W
    have P := norm_pos_iff.mpr (s.no_center (κ₀ i))
    have Q : α ≤ ‖Moment.point c (κ₀ i) (ν₀ i)‖ := by
      rw [Moment.point,norm_div,le_div_iff₀ P]
      exact (H s.exceptional_mem.2 W.1).earlier _ (W.2.first.le.trans W.2.last)
    have r₀ := p.trans_le Q
    rw [dist_eq_norm,div_sub_one (norm_pos_iff.mp r₀),norm_div,← dist_eq_norm,div_lt_iff₀ r₀]
    exact W.2.gap.trans_lt ((half_lt_self (mul_pos e p)).trans_le
      (mul_le_mul_of_nonneg_left Q e.le))
  have Z := v.mul u
  rw [mul_one] at Z
  exact Z.congr' (Eventually.of_forall fun i ↦ (factor s (κ₀ i) (ν₀ i) (σ₀ i)).symm)

public theorem slope_limit (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      Revisit c (κ₀ i) (ν₀ i) (σ₀ i) T η ε) :
    ∃ a : ℂ, 1 ≤ ‖a‖ ∧
      Tendsto (fun i ↦ dyn c (σ₀ i)/dyn c (ν₀ i)) (L:Filter ι) (𝓝 a) ∧
      Tendsto (fun i ↦ dyn c (σ₀ i+1)/dyn c (ν₀ i+1)) (L:Filter ι) (𝓝 a) := by
  obtain ⟨_,_,_,_,_,_,u,_,_,Q⟩ := Revisit.analytic_limit L s b t e h
  have V := Q.congr' ((h 1 one_pos).mono (fun _ w ↦ Reach.lag_deriv s (k:=_)
    w.2.first.le))
  exact ⟨_,u,V,exit_limit s b h V⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
