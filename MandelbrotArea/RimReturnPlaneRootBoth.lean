module

public import MandelbrotArea.RimReturnPlaneRootCost
public import MandelbrotArea.RimReturnPlaneRootDepth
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
# Every visit to either sign costs arbitrary precritical depth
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- In every marked chart, any visit sufficiently close to either
sign must already be preceded by a much closer preimage at the critical
value. This conclusion has no upper cutoff on the visit time. -/
public theorem both (b : 1 ≤ B) (t : 1 ≤ K) (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x p v : ℂ} {k n i : ℕ} {G : ℂ → ℂ},
      InfiniteReturns c → Shielded c k B → Marker c k n G p v K → x^2 = G 0 →
      dist (Moment.point c k i) x ≤ δ → After c k A i := by
  obtain ⟨d,h,F⟩ := late b t A
  have H : 1 ≤ 2*K^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ t)
  have P := one_pos.trans_le H
  refine ⟨d/2/(2*K^3)^2,by positivity,?_⟩
  intro c x p v k n i G s f w g e
  apply F s f (Nat.succ_le_succ w.time) (root_size t w g)
    (by rw [w.maps_root (by simp) g,mul_zero]) H (root_cost s t w g)
  rw [le_div_iff₀' (by positivity : 0 < (2*K^3)^2)] at e
  exact e.trans_lt (half_lt_self h)

/-- The original prefix stays away from both signs. -/
public theorem shield_gap (b : 1 ≤ B) (t : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x p v : ℂ} {k n : ℕ} {G : ℂ → ℂ},
      InfiniteReturns c → Shielded c k B → Marker c k n G p v K → x^2 = G 0 →
      Punctured.separated c k (k+1) x δ := by
  obtain ⟨d,h,F⟩ := both b t B
  have H := one_pos.trans_le b
  have Q := one_pos.trans_le scale_one
  obtain ⟨r,p,J⟩ := root_gap t (by positivity : 0 < Real.sqrt (1/(B*scaleCost)))
  refine ⟨_,lt_min p h,?_⟩
  intro c x a v k n G s f w g
  constructor
  · apply (min_le_left ..).trans
    rw [← dist_zero_left]
    apply J s w g
    rw [mul_zero,iterate_succ_apply,quad,zero_pow (by decide),zero_add,← critical_eq]
    exact floor s H (protects f le_rfl) w.time
  intro i l
  apply (min_le_right ..).trans
  by_contra! V
  obtain ⟨j,a₀,u,_⟩ := F s f w g V.le
  omega
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
