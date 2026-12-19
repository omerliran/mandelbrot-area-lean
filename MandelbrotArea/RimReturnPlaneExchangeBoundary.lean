module

public import MandelbrotArea.RimReturnPlaneExchangeRescale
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
# Fast returns cannot persist at a boundary of local boundedness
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
/-- The limiting obstruction allows a different time and point at each index. -/
@[expose] public def Blocked (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ)
    (U₁ : ι → Set ℂ) (o : ℂ) :=
  ∀ r d : ℝ, 0 < r → 0 < d → ∀ᶠ i in l,
    ¬ Fast c (U₁ i) (critical (κ₀ i) c*o)
      (‖critical (κ₀ i) c‖*r) (‖critical (κ₀ i) c‖*d)

public lemma small (t : Tendsto (fun i ↦ ‖P₀ i‖) l (𝓝 0)) (o : ℂ) (r : ℝ) :
    ∀ᶠ i in l, closedBall (P₀ i*o) (‖P₀ i‖*r) ⊆ ball (0:ℂ) 4 := by
  have g := t.mul_const (r+‖o‖)
  rw [zero_mul] at g
  filter_upwards [g.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))] with i a z m
  apply mem_ball_zero_iff.mpr
  have w := dist_triangle z (P₀ i*o) 0
  rw [dist_zero_right,dist_zero_right,norm_mul] at w
  linarith only [w,a,mem_closedBall.mp m]

/-- U may vary. Only its mass and separation from the observation
disk are needed in addition to the orbit conditions. -/
public theorem boundary (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) D) (k₀ : o ∈ D)
    (j : o ∈ closure (regularSet (L:Filter ι) (forms c κ₀ Z₀)))
    (n : o ∉ regularSet (L:Filter ι) (forms c κ₀ Z₀))
    (v : 0 < t) (m : ∀ᶠ i in (L:Filter ι), MeasurableSet (U₁ i) ∧
      U₁ i ⊆ ball (0:ℂ) 4 ∧ (∫ z in U₁ i, ‖Z₀ i z‖) ≤ C ∧
      Disjoint (closedBall (critical (κ₀ i) c*o) (‖critical (κ₀ i) c‖*t)) (U₁ i)) :
    Blocked (L:Filter ι) c κ₀ U₁ o := by
  intro r d p e
  apply Ultrafilter.frequently_iff_eventually.mp
  apply not_eventually.mp
  intro g
  obtain ⟨t',b,A⟩ := a o k₀
  obtain ⟨R,P,N,K,V⟩ := local_scale o p e (lt_min v b)
  obtain ⟨y,⟨S,u,M,w⟩,h⟩ := Metric.mem_closure_iff.mp j _ (show 0 < R/4 by positivity)
  rw [dist_comm o] at h
  obtain ⟨X₀,f,W⟩ := T.budgets
  apply n
  refine ⟨ball o (R/4),ball_mem_nhds _ (by positivity),
    (4*10^19*(C+1)+8*R^2*M)/R^2,?_⟩
  filter_upwards [g,m,A,w,small q o (min t t'),f.eventually (ge_mem_nhds zero_lt_one)]
    with i G E H Y J X z Z
  have F := W i
  have X' : 0 ≤ X₀ i := by
    obtain ⟨_,_,_,u⟩ := F.transfer
    exact (integral_nonneg fun _ ↦ norm_nonneg _).trans u
  have d₀ := norm_pos_iff.mpr (s.no_center (κ₀ i))
  exact rescaled (critical_bound s.exceptional_mem.1 0) F X' X d₀
    (H.mono (closedBall_subset_closedBall (min_le_right _ _))) E.1 E.2.1 E.2.2.1
    (E.2.2.2.mono_left (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (min_le_left _ _) d₀.le))) J G
    (V y (mem_ball.mpr h)) N K h.le (Y _ (mem_of_mem_nhds u)) Z

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
