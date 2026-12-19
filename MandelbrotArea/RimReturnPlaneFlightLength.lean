module

public import MandelbrotArea.RimReturnPlaneFlightProject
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
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Positive one-dimensional measure of the positions requiring deep preimages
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

public lemma radial_size {P₁ E₁ : Set ℂ} (h : (P₁ \ E₁).Countable)
    (w : Icc r (r+d) ⊆ (fun z ↦ dist z x) '' P₁) :
    ENNReal.ofReal d ≤ μH[1] (E₁ ∩ closedBall x (r+d)) := by
  let f : ℂ → ℝ := fun z ↦ dist z x
  let V := E₁ ∩ closedBall x (r+d)
  have U : Icc r (r+d) ⊆ (f '' V) ∪ (f '' (P₁ \ E₁)) := by
    intro a m
    obtain ⟨z,i,j⟩ := w m
    by_cases y : z ∈ E₁
    · exact Or.inl ⟨z,⟨y,mem_closedBall.mpr (j.le.trans m.2)⟩,j⟩
    exact Or.inr ⟨z,⟨i,y⟩,j⟩
  have H := (measure_mono (μ:=volume) U).trans (measure_union_le _ _)
  rw [Real.volume_Icc,add_sub_cancel_left,(h.image f).measure_zero volume,add_zero] at H
  have g : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact abs_dist_sub_le a b x
  have T := g.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) V
  rw [hausdorffMeasure_real,ENNReal.coe_one,ENNReal.one_rpow,one_mul] at T
  exact H.trans T

public theorem deep_length (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < R) (w : VisitsSlow c B T R N Q) :
    ∃ κ : ℕ → ℕ, (∀ n, Q (κ n) ∧ Trial c B T R N (resolution n) (κ n)) ∧
    ∃ x : ℂ, ∃ r d : ℝ, 0 ≤ r ∧ 0 < d ∧ d ≤ 1 ∧ ‖x‖+r ≤ 1/d ∧
    ∀ L : Ultrafilter ℕ, (L:Filter ℕ) ≤ atTop →
      ENNReal.ofReal d ≤ μH[1] (deepLimit (L:Filter ℕ) c κ ∩ closedBall x (r+d)) := by
  obtain ⟨k,W,x,r,d,g,y,u,m,F⟩ := (screen s v b t p w).project
  refine ⟨k,W,x,r,d,g,y,u,m,?_⟩
  intro L h
  exact radial_size (shallow_countable L s b (fun n ↦ (W n).2.2.1)) (F L h)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
