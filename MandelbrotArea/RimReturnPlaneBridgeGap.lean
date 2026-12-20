module

public import MandelbrotArea.RimReturnPlaneBridgeSpare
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
# Separation of normalized preimages of zero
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

/-- Every normalized square root of the marked center stays a fixed
distance from any point whose next marked image is bounded away from zero. -/
public theorem root_gap (h : 1 ≤ K) (t : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x y p v : ℂ} {k n : ℕ} {G : ℂ → ℂ},
      InfiniteReturns c → Marker c k n G p v K → x^2 = G 0 →
      d*‖critical k c‖ ≤ ‖(quad c)^[n+1] (critical k c*y)‖ → δ ≤ dist y x := by
  let a := min 1 (d/K)
  have r := one_pos.trans_le h
  have P : 0 < a := lt_min one_pos (by positivity)
  have L : a ≤ 1 := min_le_left ..
  have R : a*K ≤ d := (le_div_iff₀ r).mp (min_le_right ..)
  refine ⟨min 1 (a/(4*K*(2*K+1))),lt_min one_pos (by positivity),?_⟩
  intro c x y p v k n G s w b g
  by_contra! J
  have q := J.trans_le (min_le_left ..)
  have f := J.trans_le (min_le_right ..)
  rw [lt_div_iff₀ (by positivity : 0 < 4*K*(2*K+1))] at f
  have D : ‖x‖ ≤ K := by
    have i : ‖x^2‖ ≤ K := b.symm ▸ w.family.base
    rw [norm_pow] at i
    nlinarith only [i,h]
  have F : ‖y+x‖ ≤ 2*K+1 := by
    rw [dist_eq_norm] at q
    linarith only [norm_add_le y x,norm_sub_norm_le y x,D,q]
  have Q : dist (y^2) (G 0) < a*‖deriv G 0‖/4 := by
    rw [← b,dist_eq_norm,show y^2-x^2 = (y-x)*(y+x) by ring]
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left F (norm_nonneg _))
    apply lt_of_mul_lt_mul_left _ r.le
    rw [dist_eq_norm] at f
    linarith only [f,mul_le_mul_of_nonneg_left w.family.lower P.le]
  have S : ball (0 : ℂ) a ⊆ ball 0 1 := ball_subset_ball L
  obtain ⟨z,m,e⟩ := koebe_quarter' (w.family.analytic.mono S)
    (w.family.injective.mono S) (mem_ball.mpr Q)
  rw [w.maps_root (mem_ball_zero_iff.mp (S m)) e.symm,norm_mul,norm_mul] at g
  have H := mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp m) r
  have I := (mul_le_mul_of_nonneg_left w.size (norm_nonneg z)).trans_lt (H.trans_le R)
  have J := mul_lt_mul_of_pos_right I (norm_pos_iff.mpr (s.no_center k))
  linarith only [g,J]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
