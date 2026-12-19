module

public import MandelbrotArea.RimReturnGapSweepLimitVisits
public import MandelbrotArea.SurgeryFlightPressureDry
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
# A finite number of accumulation steps on each bounded disk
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
open Sweep Sweep.LimitPosts

/-- Punctures left by normalized critical values have uniformly finite
Cantor–Bendixson rank on each fixed disk. -/
public theorem post_rank (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ J : ℕ, ∀ {ι : Type} (L : Ultrafilter ι) {c : ℂ} {κ₀ : ι → ℕ},
      InfiniteReturns c → (∀ i, Shielded c (κ₀ i) B) →
      derivedSet^[J] ((clear (L:Filter ι) c κ₀)ᶜ ∩ closedBall 0 T) = ∅ := by
  obtain ⟨α,a,k,H⟩ := Extension.base b
  have t₁ : 1 ≤ (T+1)/α := (one_le_div a).mpr (by linarith only [k,t])
  obtain ⟨J,A⟩ := LimitPosts.rank t₁
  refine ⟨J,?_⟩
  intro ι L c κ₀ s h
  let u := fun i ↦ critical (κ₀ i) c
  have g : ∀ i, u i ≠ 0 := fun i ↦ s.no_center _
  have R (i : ι) : Extension.Base c (κ₀ i) (LimitPosts.size α u i) :=
    H s.exceptional_mem.2 (h i)
  apply rank_subset _ (A L s a g R)
  rintro x ⟨n,m⟩ ε e θ _
  rw [mem_closedBall,dist_zero_right] at m
  have Q : ∀ᶠ i in (L:Filter ι), ¬Dry c (κ₀ i) x (min ε 1) :=
    Ultrafilter.eventually_not.mpr fun j ↦ n ⟨_,lt_min e one_pos,j⟩
  filter_upwards [Q] with i z
  unfold Dry at z
  push Not at z
  obtain ⟨j,l,v⟩ := z
  refine ⟨critical j c,⟨(R i).earlier _ l,?_⟩,v.le.trans (min_le_left _ _),j,l,rfl⟩
  have d : ‖critical j c/u i‖ ≤ T+1 := by
    linarith only [m,v.trans_le (min_le_right _ _),
      norm_sub_norm_le (critical j c/u i) x,dist_eq_norm (critical j c/u i) x]
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (g i))] at d
  rwa [LimitPosts.size,← mul_assoc,div_mul_cancel₀ _ a.ne']

public theorem post_countable (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) : ((clear (L:Filter ι) c κ₀)ᶜ).Countable := by
  let E := (clear (L:Filter ι) c κ₀)ᶜ
  have H (n : ℕ) : (E ∩ closedBall 0 (n+1:ℝ)).Countable := by
    obtain ⟨J,r⟩ := post_rank b (show 1 ≤ (n+1:ℝ) by simp)
    exact countable_of_empty (r L s h)
  apply (Set.countable_iUnion H).mono
  intro x m
  obtain ⟨n,p⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨n,m,mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [p])⟩

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
