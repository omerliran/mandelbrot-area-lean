module

public import MandelbrotArea.RimReturnPlaneFlatExpansion
public import MandelbrotArea.RimReturnPlaneMotionNeutralRate
public import MandelbrotArea.RimReturnPlaneMotionLimitRate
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
# Vanishing of the individual rates in the expanding case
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

public lemma Small.velocity_bound (h : Small c k ε) (s : InfiniteReturns c)
    (l : n ≤ k) (t : 1 ≤ T) (x : ‖Moment.point c k n‖ ≤ T) :
    proximity c k * ‖velocity c n - velocity c k‖ ≤ ε*(1+Real.log T) := by
  obtain ⟨P,_,q,F⟩ := h
  have r := Real.log_nonneg t
  apply (mul_le_mul_of_nonneg_left (F n l T t x).1 (proximity_pos s.exceptional_mem.2 _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (by positivity)

public lemma Small.rate_bound (h : Small c k ε) (s : InfiniteReturns c)
    (l : n ≤ k) (t : 1 ≤ T) (x : ‖Moment.point c k n‖ ≤ T)
    (e : 0 < η) (y : η ≤ ‖dyn c (n+1)‖) :
    proximity c k * ‖rate c n‖ ≤ ε*(1+Real.log T+Real.log (1/(min 1 η))) := by
  obtain ⟨P,_,q,F⟩ := h
  have r := Real.log_nonneg t
  have v := lt_min one_pos e
  have u := Real.log_nonneg (show 1 ≤ 1/(min 1 η) by
    rw [le_div_iff₀ v,one_mul]
    exact min_le_left ..)
  apply (mul_le_mul_of_nonneg_left ((F n l T t x).2 _ v (min_le_left ..)
    ((min_le_right ..).trans y)) (proximity_pos s.exceptional_mem.2 _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (by positivity)

/-- In the expanding case both individual logarithmic rates vanish in units of the nearest center distance. -/
public theorem expanding_rates (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (r : 1 < A)
    (W : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (V : ∀ᶠ v in l, A*‖dyn c (I₀ v)‖ ≤ ‖dyn c (J₁ v)‖)
    (g : 1 ≤ K) (e : 0 < θ)
    (X : ∀ᶠ v in l, ν₀ v ≤ κ₀ v ∧ ‖Moment.point c (κ₀ v) (ν₀ v)‖ ≤ K ∧
      θ ≤ ‖dyn c (ν₀ v+1)‖) :
    Tendsto (fun v ↦ proximity c (κ₀ v)*‖rate c (ν₀ v)‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε u
  let C := 1+Real.log K+Real.log (1/(min 1 θ))
  have Y := Real.log_nonneg g
  have L := Real.log_nonneg (show 1 ≤ 1/(min 1 θ) by
    rw [le_div_iff₀ (lt_min one_pos e),one_mul]
    exact min_le_left ..)
  have Z : 0 < C := by unfold C; positivity
  obtain ⟨δ,d,H⟩ := expanding_small s h b t p r (show 0 < ε/2/C by positivity)
  filter_upwards [W δ d,V,X] with v U R M
  have a := proximity_pos s.exceptional_mem.2 (κ₀ v)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((H U.1 U.2 R).rate_bound s M.1 g M.2.1 e M.2.2).trans_lt
    ((div_mul_cancel₀ _ Z.ne').trans_lt (half_lt_self u))

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
