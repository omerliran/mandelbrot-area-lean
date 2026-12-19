module

public import MandelbrotArea.RimReturnPlaneContinuationCoverage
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
# A weighted obstruction on differences of critical visit times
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Survivor

/-- A probability distribution on critical visits such that no subset
of mass at least ε avoids all matched time differences. -/
@[expose] public def heavy (c y z : ℂ) (n : ℕ) (R ε : ℝ) :=
  ∃ I ⊆ times c y n R, ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧ (∑ i ∈ I, W i) = 1 ∧
    ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬matched c y z n R (i-j+(j-i))) →
      (∑ i ∈ J, W i) < ε

/-- Independent subfamilies have small absolute cost, regardless of
the total number of encounters or the number of colors needed. -/
public lemma independent {I : Finset ℕ} {G : ℕ → ℂ → ℂ} {V : ℕ → ℂ}
    (s : Segment c y z k n A R) (j : ∀ i ∈ I, Encounter c y z n R i (G i) (V i))
    (p : 0 < ε) (b : ε ≤ 1/4)
    (w : ∀ l < n, (stretch (1-ε^2)+1)*‖critical k c‖^2 ≤ A*‖(quad c)^[l] z‖^2)
    (a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬matched c y z n R (i-j+(j-i))) :
    ∑ i ∈ I, Univalent.Punctured.loss (V i) ≤ 10^23*ε := by
  have H : Univalent.Punctured.Family I c G V := by
    refine ⟨fun i u ↦ ?_,fun i u ↦ mem_ball_zero_iff.mp (j i u).inside,
      fun i u ↦ ?_,fun i u ↦ (j i u).hits,?_⟩
    · obtain ⟨_,e⟩ := (j i u).branch
      exact e.source
    · intro d
      have r := (j i u).rim
      rw [d,norm_zero] at r
      norm_num at r
    intro i u l v d
    exact (j i u).apart (j l v) d (a _ u _ v d)
  exact H.sum p.le b (fun i u ↦ s.thin (j i u) p w)

public theorem heavy_of_cost (s : Segment c y z k n A R)
    (h : total c y z n R n B) (u : 1/100 < B)
    (p : 0 < ε) (b : ε ≤ 1/4)
    (w : ∀ l < n, (stretch (1-ε^2)+1)*‖critical k c‖^2 ≤ A*‖(quad c)^[l] z‖^2) :
    heavy c y z n R (10^25*ε) := by
  obtain ⟨I,G,V,t,E⟩ := h
  have P : 0 < B := by linarith
  refine ⟨I,fun _ v ↦ (t _ v).2.mem,fun i ↦ Univalent.Punctured.loss (V i)/B,
    fun i ↦ div_nonneg (sq_nonneg _) P.le,?_,?_⟩
  · rw [← Finset.sum_div,E,div_self P.ne']
  intro J j a
  have H := independent s (G:=G) (V:=V) (fun i v ↦ (t i (j v)).2) p b w a
  rw [← Finset.sum_div,div_lt_iff₀ P]
  linarith only [H,mul_lt_mul_of_pos_right u p]

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
