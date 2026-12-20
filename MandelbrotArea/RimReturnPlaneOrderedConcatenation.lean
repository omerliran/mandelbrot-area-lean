module

public import MandelbrotArea.RimReturnPlaneOrderedDurations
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
# Control of visits under inverse iteration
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

open Continuation

/-- Concatenation keeps the clearance and charges at most one
additional intermediate visit at the join. -/
public lemma join_prior (h : (quad c)^[n] z = w)
    (p : Avoid c u z n A) (q : Avoid c u w m A)
    (b : (prior c y z n R).card ≤ N) (d : (prior c y w m R).card ≤ k) :
    Avoid c u z (n+m) A ∧ (prior c y z (n+m) R).card ≤ N+1+k := by
  constructor
  · intro j a
    by_cases t : j < n
    · exact p _ t
    rw [show j = (j-n)+n by omega,iterate_add_apply,h]
    exact q _ (by omega)
  let I := insert n (prior c y z n R)
  let J := (prior c y w m R).image (fun t ↦ t+n)
  have U : prior c y z (n+m) R ⊆ I ∪ J := by
    intro j e
    obtain ⟨l,f,Y⟩ := Finset.mem_filter.mp e
    have v := Finset.mem_range.mp l
    rcases lt_trichotomy j n with r|rfl|r
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr r,f,Y⟩))
    · exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨j-n,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by omega,?_⟩,by omega⟩
    rw [← h,← iterate_add_apply,Nat.sub_add_cancel r.le]
    exact Y
  exact (Finset.card_le_card U).trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ b)) (Finset.card_image_le.trans d)))

/-- Use a single inverse branch at a perturbed target. Suffix
distortion controls the visit count at the smaller scale. -/
public lemma turn (a : 0 < r) (b : 1024*r ≤ R) (e : r*‖x‖ ≤ R^2)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x (r/2))
    (v : w ∈ closedBall x r) (p : Avoid c u (g y) n A)
    (d : (prior c y (g y) n R).card ≤ N) :
    (quad c)^[n] (g w) = w ∧ Avoid c u (g w) n (A/2) ∧
      (prior c y (g w) n r).card ≤ N := by
  have q : dist w y ≤ 2*r :=
    by linarith only [mem_closedBall.mp j,mem_closedBall.mp v,dist_triangle_right w y x,a]
  refine ⟨l.inv _ (mem_ball.mpr (by linarith only [a,b,q])),
    avoid_near l p (by linarith only [a,b,q]),le_trans (Finset.card_le_card ?_) d⟩
  intro i h
  obtain ⟨m,t,z⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨m,t,same_prior a b e l j
    (mem_ball.mpr (by linarith only [a,mem_closedBall.mp v])) (Finset.mem_range.mp m)
    (mem_ball.mpr (by linarith only [a,mem_ball.mp z,mem_closedBall.mp j,dist_triangle ((quad c)^[i] (g w)) y x]))⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
