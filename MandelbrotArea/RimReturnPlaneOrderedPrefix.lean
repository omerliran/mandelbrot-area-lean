module

public import MandelbrotArea.RimReturnPlaneOrderedCoverage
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
# Local derivative bounds without an interior time margin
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
open Duo

/-- Finitely many visits up to i control a smaller neighborhood through
the entire shielded prefix, even when i is arbitrarily close to k. -/
public theorem prefix_floor (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (J : ℕ) :
    ∃ r η : ℝ, ∃ N : ℕ, 0 < r ∧ 0 < η ∧
    ∀ {c : ℂ} {k i : ℕ}, InfiniteReturns c → Shielded c k B → i ≤ k →
      ‖Moment.point c k i‖ ≤ T →
      (visits c k i (Moment.point c k i) R).card ≤ J →
      (visits c k k (Moment.point c k i) r).card ≤ N ∧
      ∀ n ∈ visits c k k (Moment.point c k i) r, η ≤ ‖dyn c (n+1)‖ := by
  induction J generalizing T R with
  | zero =>
    refine ⟨1,1,0,one_pos,one_pos,?_⟩
    intro c k i _ _ _ _ X
    exact False.elim (X.not_gt (Finset.card_pos.mpr
      ⟨i,mem_visits.mpr ⟨le_rfl,(dist_self _).le.trans p.le⟩⟩))
  | succ J ih =>
    obtain ⟨a,d,M,u,v,H⟩ := ih (show 1 ≤ T+1 by linarith) (half_pos p)
    let σ := min 1 (min (a/2) (R/2))
    have h : 0 < σ := by unfold σ;positivity
    obtain ⟨r,e,N,y,_,q,F⟩ := first_floor b t h
    refine ⟨min σ r,min d e,max M N,lt_min h y,lt_min v q,?_⟩
    intro c k i s w l g Z
    by_cases A : ∀ n < i, σ ≤ dist (Moment.point c k n) (Moment.point c k i)
    · obtain ⟨f,W⟩ := F s w l g A
      have L : visits c k k (Moment.point c k i) (min σ r) ⊆
          visits c k k (Moment.point c k i) r := by
        intro j m
        obtain ⟨j₀,j₁⟩ := mem_visits.mp m
        exact mem_visits.mpr ⟨j₀,j₁.trans (min_le_right _ _)⟩
      exact ⟨(Finset.card_le_card L).trans (f.trans (le_max_right ..)),
        fun n x ↦ (min_le_right _ _).trans (W n (L x))⟩
    push Not at A
    obtain ⟨j,j₀,j₁⟩ := A
    have j₂ := post_size (mem_visits.mpr ⟨j₀.le,j₁.le⟩) g
      (show σ ≤ 1 from min_le_left _ _)
    have J₀ : σ ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
    have J₁ : σ ≤ R/2 := (min_le_right _ _).trans (min_le_right _ _)
    have D : visits c k j (Moment.point c k j) (R/2) ⊂
        visits c k i (Moment.point c k i) R := by
      apply (Finset.ssubset_iff_of_subset ?_).mpr
      · exact ⟨i,mem_visits.mpr ⟨le_rfl,(dist_self _).le.trans p.le⟩,
          fun m ↦ j₀.not_ge (mem_visits.mp m).1⟩
      intro n h₀
      obtain ⟨n₀,n₁⟩ := mem_visits.mp h₀
      exact mem_visits.mpr ⟨n₀.trans j₀.le,(dist_triangle _ _ _).trans
        (add_le_add n₁ (j₁.le.trans J₁) |>.trans (by linarith))⟩
    obtain ⟨f,W⟩ := H s w (j₀.le.trans l) j₂ (Nat.le_of_lt_succ
      ((Finset.card_lt_card D).trans_le Z))
    have L : visits c k k (Moment.point c k i) (min σ r) ⊆
        visits c k k (Moment.point c k j) a := by
      intro n m
      obtain ⟨n₀,n₁⟩ := mem_visits.mp m
      exact mem_visits.mpr ⟨n₀,(dist_triangle_right _ _ _).trans
        (add_le_add (n₁.trans (min_le_left _ _)) j₁.le |>.trans (by linarith only [J₀]))⟩
    exact ⟨(Finset.card_le_card L).trans (f.trans (le_max_left ..)),
      fun n x ↦ (min_le_left _ _).trans (W n (L x))⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
