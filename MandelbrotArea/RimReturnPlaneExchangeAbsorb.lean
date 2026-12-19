module

public import MandelbrotArea.RimReturnPlaneExchangeRim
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
# Absorbing the outer strip at a weighted maximum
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
public lemma mass_union (i : IntegrableOn F (ball (0:ℂ) 4))
    (a : S ⊆ ball (0:ℂ) 4) (d : U ⊆ ball (0:ℂ) 4) (q : MeasurableSet U) :
    (∫ z in S ∪ U, ‖F z‖) ≤ (∫ z in S, ‖F z‖) + ∫ z in U, ‖F z‖ := by
  have G := Exterior.Sweep.mono i (show S ∪ U ⊆ (S \ U) ∪ U from by
    rintro z (h|h)
    · by_cases e : z ∈ U
      · exact .inr e
      exact .inl ⟨h,e⟩
    exact .inr h)
  have H := Exterior.Sweep.mono i (sdiff_subset (s:=S) (t:=U))
  rw [Exterior.Sweep.add i q disjoint_sdiff_left,exact_mass d,exact_mass (union_subset a d)] at G
  rw [exact_mass a] at H
  linarith only [G,H]

namespace Peak
variable (H₁ : Peak F o x R h₀)
include H₁

public theorem absorb (e : ‖c‖ ≤ 2) (b : Budget c 0 F X) (t : 0 ≤ X)
    (p : closedBall o R ⊆ ball (0:ℂ) 4)
    (d : dist y o + h₀/2 = dist x o) (j : dist y x ≤ h₀/2)
    (m : MeasurableSet S) (v : S ⊆ ball (0:ℂ) 4) (l : ball x h₀ ⊆ S)
    (n : MeasurableSet W) (w : W ⊆ ball (0:ℂ) 4)
    (h : source c S (spot x h₀) ⊆
        pool c F (core x h₀) (ball x (3*h₀/4)) (spot x h₀) ∪ (W ∪ strip x h₀)) :
    (R-dist x o)^2*‖F x‖ ≤ 10^19*((∫ z in W, ‖F z‖) + X) := by
  have a := H₁.pos
  have u := H₁.small.trans p
  have i := b.integrable.mono_set u
  have r : strip x h₀ ⊆ ball (0:ℂ) 4 := sdiff_subset.trans u
  have g : MeasurableSet (strip x h₀) := measurableSet_ball.diff measurableSet_ball
  have q := strip_small (x:=x) a
  have J := core_sub (x:=x) a
  have Q : 0 < volume.real (spot x h₀) := by rw [spot_area x a];positivity
  have I := compare e b measurableSet_ball (J.trans u) q isOpen_ball isOpen_ball
    measure_ball_lt_top.ne ((spot_area x a).trans (spot_area y a).symm) Q H₁.centre_sub
    (spot_subset a j) m v (H₁.centre_sub.trans (q.trans (J.trans l)))
    (n.union g) (union_subset w r) h
  have Y := H₁.strip_mass i
  have C := H₁.high_mass i
  have D := H₁.low_mass i d j
  have A : 0 ≤ ∫ z in W, ‖F z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have N : 3*(h₀/10000)^2 ≤ volume.real (spot x h₀) := by
    rw [spot_area x a,mul_comm]
    exact mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sq_nonneg _)
  unfold spot at Y C D N
  rw [H₁.scale]
  linarith only [I,Y,C,D,mass_union b.integrable w r g,t,A,
    mul_le_mul_of_nonneg_right N (norm_nonneg (F x)),
    mul_nonneg (sq_nonneg h₀) (norm_nonneg (F x))]

end Peak

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
