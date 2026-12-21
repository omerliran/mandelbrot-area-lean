module

public import MandelbrotArea.RimReturnPlaneBridgeMarks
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
# Ordered packing with an arbitrary target region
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

/-- An omitted preimage at a controlled distance for every mark.
It may land at the final time only when the target avoids zero. -/
@[expose] public def Prior (c x : ℂ) (k n : ℕ) (W : Set ℂ) (δ A : ℝ) :=
  ∀ {i : ℕ} {g : ℂ → ℂ} {v : ℂ}, Mark c x (critical k c) n W δ i g v →
    ∃ j, k < j ∧ j ≤ n-i ∧ (j = n-i → 0 ∉ W) ∧ ∃ p,
      (quad c)^[j] p = 0 ∧ A*dist p c < ‖critical k c‖^2

public lemma prior_of_after (u : 0 ∉ W)
    (l : ∀ i : ℕ, critical i c ∈ W → After c k A i) : Prior c x k n W δ A := by
  intro i g v m
  obtain ⟨j,h,t,Z⟩ := l _ m.post
  exact ⟨j,h,t,fun _ ↦ u,Z⟩

public lemma Mark.region (h : Mark c x u n W δ i g v)
    (v₀ : 0 < R) (D : W ⊆ ball 0 R)
    (a : j ≤ n-i) (p : (quad c)^[j] p₀ = 0)
    (e : j = n-i → 0 ∉ W) (b : k < n-i) (q : (quad c)^[k] q₁ = 0) :
    MapsTo g Renorm.disk (Ordered.region c 0 p₀ q₁ R) := by
  intro z m
  have Z : g z ∈ g '' Renorm.disk := ⟨z,m,rfl⟩
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_eq_norm,norm_zero]
    apply (norm_sub_le _ _).trans_lt
    by_cases H : 2+‖c‖ ≤ ‖g z‖
    · have d := mem_ball_zero_iff.mp (D (h.image _ Z))
      linarith only [outside_orbit c H (n-i),d,norm_nonneg c,v₀]
    linarith only [H,norm_nonneg c,v₀]
  rintro (d|d)
  · rcases a.eq_or_lt with t|t
    · apply e t
      rw [← p,t]
      exact h.image _ (d ▸ Z)
    exact h.omits _ (d ▸ Z) _ t p
  change g z = q₁ at d
  exact h.omits _ (d ▸ Z) _ b q

/-- A collection of shifted disks with pairwise unmatched durations
has arbitrarily small total cost, regardless of the chart shape. -/
public theorem independent (b : 1 ≤ B) (a : 0 < δ) (e : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {c x : ℂ} {k n : ℕ} {R : ℝ} {W : Set ℂ} {I : Finset ℕ}
        {G : ℕ → ℂ → ℂ} {V : ℕ → ℂ},
      InfiniteReturns c → Shielded c k B → 0 < R → W ⊆ ball 0 R →
      Prior c x k n W δ A →
      (∀ i ∈ I, Mark c x (critical k c) n W δ i (G i) (V i)) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → ¬returns c x W (j-i)) →
      ∑ i ∈ I, Univalent.Punctured.loss (V i) ≤ ε := by
  obtain ⟨K,r,T⟩ := packing a e (by linarith only [b] : 1 ≤ 2*B)
    (by norm_num : (0:ℝ) < 10^122)
  refine ⟨max K (2*B),r.trans (le_max_left ..),?_⟩
  intro c x k n R W I G V s h v d l H u
  rcases I.eq_empty_or_nonempty with rfl|m
  · simpa using e.le
  obtain ⟨j,M,J,O,z,f,D⟩ := l (H _ (I.max'_mem m))
  obtain ⟨q,i,a₁,t,w,Y⟩ := pair_distance s b h (le_max_right ..) D
  have o : K*dist z c < ‖critical k c‖^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg).trans_lt D
  have Q : Sequence c (Ordered.region c 0 z q R) I G V := by
    refine ⟨fun _ m ↦ (H _ m).analytic,?_,fun _ m ↦ (H _ m).inside,
      fun _ m ↦ (H _ m).mark,fun i m j a w ↦ (H i m).omit (H j a) w (u i m j a w)⟩
    intro r m₀
    have A : j ≤ n-r := J.trans (Nat.sub_le_sub_left (I.le_max' _ m₀) n)
    refine (H _ m₀).region v d A f (fun E ↦ O ?_) (a₁.trans_lt (M.trans_le A)) t
    have := I.le_max' _ m₀
    omega
  exact T (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center _))) o w Y (region_open c 0 z q R)
    (base_mem s v f t) ⟨3+2*‖c‖+‖(0:ℂ)‖+1024*R,by positivity,sdiff_subset⟩
    (fun t ↦ t.2 (by simp)) (fun t ↦ t.2 (by simp)) Q
    (fun _ m₀ ↦ (H _ m₀).away)

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
