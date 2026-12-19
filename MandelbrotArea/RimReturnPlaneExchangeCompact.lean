module

public import MandelbrotArea.RimReturnPlaneExchangeBoundary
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
# Every compact part of the bounded region may be avoided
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
@[expose] public def physical (u : ℂ) (E : Set ℂ) := (fun z ↦ u*z) '' E

public lemma physical_sub (p : 0 < ‖u‖) (q : E ⊆ ball (0:ℂ) M) :
    physical u E ⊆ ball (0:ℂ) (‖u‖*M) := by
  rintro _ ⟨z,a,rfl⟩
  rw [mem_ball_zero_iff,norm_mul]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (q a)) p

public lemma physical_disjoint (p : 0 < ‖u‖) (q : closedBall o t ⊆ Eᶜ) :
    Disjoint (closedBall (u*o) (‖u‖*t)) (physical u E) := by
  apply Set.disjoint_left.mpr
  rintro _ a ⟨z,m,rfl⟩
  rw [mem_closedBall,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm] at a
  exact q (mem_closedBall.mpr (le_of_mul_le_mul_left a p)) m

public lemma physical_mass (i : IntegrableOn F (ball 0 4)) (e : IsCompact E)
    (p : 0 < ‖u‖) (r : 0 < M) (q : E ⊆ ball (0:ℂ) M) (v : ‖u‖*M ≤ 4)
    (y : ∀ z ∈ E, ‖zoom u F z‖ ≤ C) :
    MeasurableSet (physical u E) ∧ physical u E ⊆ ball (0:ℂ) 4 ∧
    (∫ z in physical u E, ‖F z‖) ≤ M^2*π*max 0 C := by
  have h := physical_sub p q
  have m : MeasurableSet (physical u E) :=
    (e.image (continuous_const.mul continuous_id')).measurableSet
  have b := h.trans (ball_subset_ball v)
  refine ⟨m,b,?_⟩
  have a := measure_ne_top_of_subset h (measure_ball_lt_top (μ:=volume)).ne
  have g : (∫ z in physical u E, ‖u‖^2*‖F z‖) ≤
      ∫ _z in physical u E, max 0 C := by
    apply setIntegral_mono_on ((i.mono_set b).norm.const_mul _) (integrableOn_const a) m
    rintro _ ⟨z,k,rfl⟩
    simpa only [zoom,norm_mul,norm_pow] using (y z k).trans (le_max_right 0 C)
  rw [integral_const_mul,setIntegral_const,smul_eq_mul] at g
  have Z := measureReal_mono (μ:=volume) h measure_ball_lt_top.ne
  rw [area _ (mul_pos p r)] at Z
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  linarith only [g,mul_le_mul_of_nonneg_right Z (le_max_left 0 C)]

public theorem compact_avoid (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) D) (k₀ : o ∈ D)
    (j : o ∈ closure (regularSet (L:Filter ι) (forms c κ₀ Z₀)))
    (n : o ∉ regularSet (L:Filter ι) (forms c κ₀ Z₀))
    (e : IsCompact E) (v : E ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀)) :
    Blocked (L:Filter ι) c κ₀ (fun i ↦ physical (critical (κ₀ i) c) E) o := by
  obtain ⟨C,m⟩ := BoundedOn.compact e v
  obtain ⟨r,i,h⟩ := Metric.isOpen_iff.mp e.isClosed.isOpen_compl o (fun g ↦ n (v g))
  obtain ⟨M,w⟩ := e.isBounded.subset_ball 0
  obtain ⟨_,_,G⟩ := T.budgets
  let K := max 1 M
  have t : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have A := q.mul_const K
  rw [zero_mul] at A
  apply boundary (C:=K^2*π*max 0 C) L s T q a k₀ j n (half_pos i)
  filter_upwards [m,A.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4))] with b y f
  have P := norm_pos_iff.mpr (s.no_center (κ₀ b))
  obtain ⟨Q,V,W⟩ := physical_mass (G b).integrable e P t
    (w.trans (ball_subset_ball (le_max_right _ _))) f y
  exact ⟨Q,V,W,physical_disjoint P ((closedBall_subset_ball (half_lt_self i)).trans h)⟩

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
