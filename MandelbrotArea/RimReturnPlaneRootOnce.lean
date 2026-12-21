module

public import MandelbrotArea.RimReturnPlaneRootTrack
public import MandelbrotArea.RimReturnPlaneRootNear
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
# A single visit to the union of the two root neighborhoods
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

public lemma root_size (h : 1 ≤ K) (w : Marker c k n G p v K) (b : x^2 = G 0) :
    ‖x‖ ≤ K := by
  have i : ‖x^2‖ ≤ K := b.symm ▸ w.family.base
  rw [norm_pow] at i
  nlinarith only [i,h]

/-- At most one visit to the union of the two neighborhoods is possible.
The cutoff need not be the time which sets the scale. -/
public theorem once (h : 1 ≤ K) (t : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x y p v : ℂ} {k n i j : ℕ} {G : ℂ → ℂ},
      InfiniteReturns c → Marker c k n G p v K → x^2 = G 0 → y^2 = G 0 →
      i < j → (∀ a ≤ j, d*‖critical k c‖ ≤ ‖critical a c‖) →
      dist (Moment.point c k i) x < δ → δ ≤ dist (Moment.point c k j) y := by
  obtain ⟨D,d₀,F⟩ := root_gap h t
  have p₀ := one_pos.trans_le h
  let r := min (1/32) (D/(64*(K+1)))
  have r₀ : 0 < r := lt_min (by norm_num) (by positivity)
  have r₁ : r ≤ 1/32 := min_le_left ..
  have r₂ : r*(64*(K+1)) ≤ D := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨min (D/2) (min 1 (r/(4*K*(2*K+1)))),
    lt_min (half_pos d₀) (lt_min one_pos (by positivity)),?_⟩
  intro c x y p v k n i j G s w b a l H P
  by_contra! Q
  obtain ⟨z,z₀,e⟩ := near_root h r₀ (r₁.trans (by norm_num)) w b
    (P.trans_le (min_le_right ..))
  obtain ⟨m,rfl⟩ : ∃ m, j = i+(m+1) := ⟨j-i-1,by omega⟩
  have m₀ : m < n := by
    by_contra! g
    have E := P.trans_le (min_le_left ..)
    have u := F (y := Moment.point c k i) s w b
    apply (show dist (Moment.point c k i) x < D by linarith only [E,d₀]).not_ge
    apply u
    rw [Moment.point,mul_div_cancel₀ _ (s.no_center _),critical_eq i,← iterate_add_apply,
      ← critical_eq]
    exact H _ (by omega)
  have U := Q.trans_le (min_le_left ..)
  have V := (Q.trans_le (min_le_right ..)).trans_le (min_le_left ..)
  have W : ‖Moment.point c k (i+(m+1))‖ ≤ K+1 := by
    rw [dist_eq_norm] at V
    linarith only [V,root_size h w a,norm_sub_norm_le (Moment.point c k (i+(m+1))) y]
  let Y := (quad c)^[m+1] (critical k c*x) / critical k c
  have L : D ≤ dist Y y := by
    apply F s w a
    unfold Y
    rw [mul_div_cancel₀ _ (s.no_center _),land_track w b]
    exact H _ (by omega)
  have X : dist (Moment.point c k (i+(m+1))) Y ≤ D/2 := by
    apply (track s w b e (z₀.le.trans r₁) m₀).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left z₀.le (by norm_num : (0:ℝ) ≤ 32)) W
      (norm_nonneg _) (by positivity)).trans
    linarith only [r₂]
  linarith only [L,U,X,dist_triangle_left Y y (Moment.point c k (i+(m+1)))]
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
