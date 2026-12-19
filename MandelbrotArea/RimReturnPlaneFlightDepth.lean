module

public import MandelbrotArea.RimReturnPlaneFlightScreen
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
# Countably many limit points arise before preimages approach the critical value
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
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

@[expose] public def boundedDepth (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (A : ℝ) : Set ℂ :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ j : ℕ,
    WideFlat.Shield c j ‖critical (κ₀ i) c‖ A ∧ dist (critical j c/critical (κ₀ i) c) x ≤ ε}

public theorem depth_rank (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ J : ℕ, ∀ {ι : Type} (L : Ultrafilter ι) {c : ℂ} {κ₀ : ι → ℕ},
      InfiniteReturns c → (∀ i, Shielded c (κ₀ i) B) →
      derivedSet^[J] (boundedDepth (L:Filter ι) c κ₀ B ∩ closedBall 0 T) = ∅ := by
  obtain ⟨α,a,v,H⟩ := extended_base b (show 1 ≤ T+1 by linarith)
  have t₁ : 1 ≤ (T+1)/α := (one_le_div a).mpr (by linarith only [v,t])
  obtain ⟨J,A⟩ := Sweep.LimitPosts.rank t₁
  refine ⟨J,?_⟩
  intro ι L c κ₀ s h
  let u := fun i ↦ critical (κ₀ i) c
  have g : ∀ i, u i ≠ 0 := fun i ↦ s.no_center _
  choose m _ R W using fun i ↦ H s (h i)
  apply rank_subset _ (A L (κ₀:=m) s a g R)
  rintro x ⟨n,f⟩ ε e θ _
  rw [mem_closedBall,dist_zero_right] at f
  filter_upwards [n _ (lt_min e one_pos)] with i z
  obtain ⟨j,l,y⟩ := z
  have d : ‖critical j c/u i‖ ≤ T+1 := by
    have r := y.trans (min_le_right _ _)
    rw [dist_eq_norm] at r
    linarith only [f,r,norm_sub_norm_le (critical j c/u i) x]
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (g i))] at d
  have Y := W i j l d
  refine ⟨critical j c,⟨(R i).earlier _ Y,?_⟩,y.trans (min_le_left _ _),j,Y,rfl⟩
  rwa [Sweep.LimitPosts.size,← mul_assoc,div_mul_cancel₀ _ a.ne']

public theorem depth_countable (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) : (boundedDepth (L:Filter ι) c κ₀ B).Countable := by
  let E := boundedDepth (L:Filter ι) c κ₀ B
  have H (n : ℕ) : (E ∩ closedBall 0 (n+1:ℝ)).Countable := by
    obtain ⟨J,r⟩ := depth_rank b (show 1 ≤ (n+1:ℝ) by simp)
    exact countable_of_empty (r L s h)
  apply (Set.countable_iUnion H).mono
  intro x m
  obtain ⟨n,p⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨n,m,mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [p])⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
