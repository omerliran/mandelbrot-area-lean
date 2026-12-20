module

public import MandelbrotArea.RimReturnPlaneMotionSample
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
# Holomorphic motion on the disk free of centers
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

/-- Parameter in the disk normalized by the nearest earlier center. -/
@[expose] public def atScale (c : ℂ) (k : ℕ) (z : ℂ) :=
  c + (proximity c k:ℂ)*z

/-- Relative motion of the two visits on the parameter disk. -/
@[expose] public def relativeVisit (c : ℂ) (k i j : ℕ) (z : ℂ) :=
  critical j (atScale c k z) / critical i (atScale c k z)

public lemma scale_distance (s : InfiniteReturns c) (k : ℕ) (z : ℂ) :
    dist (atScale c k z) c = proximity c k * ‖z‖ := by
  rw [atScale,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (proximity_pos s.exceptional_mem.2 _).le]

public lemma scale_sphere (s : InfiniteReturns c) (v : a ∈ sphere c (r*proximity c k)) :
    ∃ z ∈ sphere (0:ℂ) r, atScale c k z = a := by
  have p := proximity_pos s.exceptional_mem.2 k
  have q : (proximity c k:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine ⟨(a-c)/(proximity c k:ℂ),?_,?_⟩
  · rw [mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,
      ← dist_eq_norm,mem_sphere.mp v,mul_div_cancel_right₀ _ p.ne']
  · rw [atScale,mul_div_cancel₀ _ q,add_sub_cancel]

public lemma relative_analytic (s : InfiniteReturns c) (u : i ≤ k) (j : ℕ) :
    AnalyticOnNhd ℂ (relativeVisit c k i j) (ball 0 1) := by
  intro z x
  have D : atScale c k z ∈ ball c (proximity c k) := by
    rw [mem_ball,scale_distance s]
    exact mul_lt_of_lt_one_right (proximity_pos s.exceptional_mem.2 _) (mem_ball_zero_iff.mp x)
  have V : AnalyticAt ℂ (atScale c k) z :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  exact (ratio_analytic (gap_clear c k) u j _ D).comp V

public theorem relative_height (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T)
    (h : Shielded c k B) (w : Revisit c k i j T η ε) (p : 0 < r) (q : r < 1)
    (v : z ∈ ball (0:ℂ) r) :
    ‖relativeVisit c k i j z‖ ≤ ratioBound (2/(1-r)) (T^2*B) * Span.thickness (2/(1-r)) + 1 := by
  have S := proximity_pos s.exceptional_mem.2 k
  have J := sub_pos.mpr q
  let D := (1-r)/2*proximity c k
  have P : 0 < D := by unfold D; positivity
  have W : 2/(1-r)*D = proximity c k := by unfold D; field_simp
  apply ratio_bound s b₀ t h (w.first.le.trans w.last) w.last w.next S (gap_clear _ _)
    P (r:=proximity c k-D) (by linarith) ((le_div_iff₀ J).mpr (by linarith))
    (by linarith only [W,P])
  rw [scale_distance s]
  unfold D
  linarith only [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp v) S]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
