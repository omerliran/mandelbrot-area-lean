module

public import MandelbrotArea.RimReturnPlaneFlightHorizon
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
# Uniform gaps in radial distances up to the extended horizon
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
open Rescaling.Span WideFlat
variable {Ψ : ℝ → ℝ}

public lemma rescale_dist (v : u ≠ 0) (x y : ℂ) (a : ℝ) :
    |dist y (u*x) - a*‖u‖| = |dist (y/u) x - a| * ‖u‖ := by
  rw [dist_eq_norm,dist_eq_norm,div_sub' v,norm_div,
    div_sub' (norm_ne_zero_iff.mpr v),mul_comm ‖u‖ a,abs_div,abs_norm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr v)]

public theorem offset (b : 1 ≤ B) (t : 1 ≤ T) (d₀ : 0 < d) (q : d ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
    ∀ x : ℂ, ∀ r : ℝ, ‖x‖+r ≤ T → ∃ a ∈ Icc r (r+d), ∀ i : ℕ,
      WideFlat.Shield c i ‖critical k c‖ B → θ ≤ |dist (critical i c / critical k c) x - a| := by
  have u₀ : 1 ≤ T+2 := by linarith
  obtain ⟨α,p,e,F⟩ := extended_base b u₀
  have u₁ : 1 ≤ (T+2)/α := (one_le_div p).mpr (e.trans u₀)
  obtain ⟨δ,g,G⟩ := Sweep.empty u₁ (div_pos d₀ p)
  refine ⟨min 1 (δ*α),lt_min one_pos (mul_pos g p),?_⟩
  intro c k s h x r L
  obtain ⟨m,_,H,W⟩ := F s h
  have v := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨l,⟨i,j⟩,P⟩ := G H s _ (Sweep.distance_test (critical k c*x)) ((r-d)/α)
  let a := r-d+l*d
  have z : a ∈ Icc r (r+d) :=
    ⟨by unfold a; linarith only [mul_le_mul_of_nonneg_right i d₀.le],
      by unfold a; linarith only [mul_le_mul_of_nonneg_right j d₀.le]⟩
  refine ⟨a,z,?_⟩
  intro n X
  by_cases y : ‖critical n c‖ ≤ (T+2)*‖critical k c‖
  · have D := P n (W n X y) (by rw [← mul_assoc,div_mul_cancel₀ _ p.ne']; exact y)
    rw [show ((r-d)/α+l*(d/α))*(α*‖critical k c‖) = a*‖critical k c‖ by
      unfold a; field_simp, rescale_dist (s.no_center k),← mul_assoc] at D
    exact (min_le_right _ _).trans (le_of_mul_le_mul_right D.le v)
  have D : T+2 < ‖critical n c / critical k c‖ := by
    rw [norm_div,lt_div_iff₀ v]
    exact lt_of_not_ge y
  apply (min_le_left _ _).trans
  apply le_trans _ (le_abs_self _)
  have V := norm_sub_norm_le (critical n c / critical k c) x
  rw [dist_eq_norm]
  linarith only [D,L,q,V,z.2]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
