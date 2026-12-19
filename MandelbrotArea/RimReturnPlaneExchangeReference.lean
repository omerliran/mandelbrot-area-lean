module

public import MandelbrotArea.RimReturnPlaneExchangeWindow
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
# Localizing the orbit obstruction outside one window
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
@[expose] public def reference (c : ℂ) (k : ℕ) (M : ℝ) :=
  physical (critical k c) (patch c k M)

public theorem blocked (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) D) (k₀ : o ∈ D)
    (j : o ∈ closure (regularSet (L:Filter ι) (forms c κ₀ Z₀)))
    (n : o ∉ regularSet (L:Filter ι) (forms c κ₀ Z₀))
    (p : 1 ≤ M) (h : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M),
      ‖forms c κ₀ Z₀ i z‖ ≤ 1) :
    Blocked (L:Filter ι) c κ₀ (fun i ↦ reference c (κ₀ i) M) o := by
  have v := one_pos.trans_le p
  have e : ∀ᶠ i in (L:Filter ι), ¬∃ z ∈ patch c (κ₀ i) M, dist z o ≤ 1/(4*M) :=
    not_frequently.mp (fun g ↦ n (seed L p h g))
  obtain ⟨_,_,G⟩ := T.budgets
  have A := q.mul_const (2*M)
  rw [zero_mul] at A
  apply boundary (C:=(2*M)^2*π*max 0 1) L s T q a k₀ j n
    (show 0 < 1/(4*M) by positivity)
  filter_upwards [h,e,A.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4))] with b y r f
  have P := norm_pos_iff.mpr (s.no_center (κ₀ b))
  have t : patch c (κ₀ b) M ⊆ ball (0:ℂ) (2*M) :=
    fun _ i ↦ mem_ball_zero_iff.mpr (by linarith only [v,i.1])
  have w : ∀ z ∈ patch c (κ₀ b) M, ‖forms c κ₀ Z₀ b z‖ ≤ 1 :=
    fun _ i ↦ y _ (larger v (by linarith only [v] : M ≤ 2*M) i)
  obtain ⟨Q,V,W⟩ := physical_mass (G b).integrable (patch_compact _ _ _) P (by positivity) t f w
  exact ⟨Q,V,W,physical_disjoint P (fun z m i ↦ r ⟨z,i,mem_closedBall.mp m⟩)⟩

public theorem band (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {κ₀ : ι → ℕ} {Z₀ : ι → ℂ → ℂ} {V₁ P₀ : ι → ℂ} {M : ℝ},
      (∀ i, ‖critical (κ₀ i) c‖ < δ) → Tested c κ₀ (L:Filter ι) Z₀ B →
      Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) →
      let D := domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i + 1)
      let Y := forms c κ₀ Z₀
      Holomorphic (L:Filter ι) Y D →
      1 ≤ M → (∀ i, V₁ i ∈ patch c (κ₀ i) M) →
      (∀ i, P₀ i ∈ patch c (κ₀ i) (2*M)) →
      (∀ i, 1 ≤ ‖Y i (P₀ i)‖) →
      (∀ i, ∀ z ∈ patch c (κ₀ i) (2*M), ‖Y i z‖ ≤ 1) →
      ∃ x ∈ D, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ D ∧
        ∀ t : ℝ, 0 ≤ t → t < r → ∃ z ∈ sphere x t,
          Blocked (L:Filter ι) c κ₀ (fun i ↦ reference c (κ₀ i) M) z := by
  obtain ⟨δ,u,V⟩ := visible L s h b
  refine ⟨δ,u,?_⟩
  intro κ₀ Z₀ V₁ P₀ M d T e D Y a p m f w k
  have v := one_pos.trans_le p
  have B₁ := Eventually.of_forall (f:=(L:Filter ι)) k
  obtain ⟨x,x₁,r,r₁,q,A⟩ := V d T a (by positivity : 0 < 2*M) f w (started L p B₁ m)
  refine ⟨x,x₁,r,r₁,q,?_⟩
  intro t y l
  rcases y.eq_or_lt with j|j
  · subst t
    have P : x ∈ closure (regularSet (L:Filter ι) Y) ∧ x ∉ regularSet (L:Filter ι) Y := by
      have h₀ : x ∈ closure (closure (regularSet (L:Filter ι) Y) \ regularSet (L:Filter ι) Y) := by
        rw [Metric.mem_closure_iff]
        intro ε p
        obtain ⟨t,f,G⟩ := exists_between (lt_min r₁ p)
        obtain ⟨z,z₁,z₂⟩ := A t f (lt_min_iff.mp G).1
        exact ⟨z,z₂,by rw [dist_comm,mem_sphere.mp z₁];exact (lt_min_iff.mp G).2⟩
      rwa [(isClosed_closure.sdiff regularSet_open).closure_eq] at h₀
    exact ⟨x,mem_sphere.mpr (dist_self _),blocked L s T e a x₁ P.1 P.2 p B₁⟩
  obtain ⟨z,z₁,w,y⟩ := A t j l
  exact ⟨z,z₁,blocked L s T e a (q (closedBall_subset_closedBall l.le
    (sphere_subset_closedBall z₁))) w y p B₁⟩

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
