module

public import MandelbrotArea.RimReturnPlaneFlatSelect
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
# Expanding collisions control every visit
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

public theorem cluster (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (p : 0 < R) (o : R ≤ 1) :
    ∃ P δ : ℝ, 0 < P ∧ 0 < δ ∧
      ∀ ⦃k i j : ℕ⦄ ⦃x : ℂ⦄, Shielded c k B → Hit c k i j x T δ →
        (Moment.visits c k j x R).card ≤ N →
        ∃ n ∈ Moment.visits c k j x R, ∃ m ∈ Moment.visits c k j x R,
          n < m ∧ velocity c n ≠ velocity c m ∧
          Bounds c k (P*‖velocity c n - velocity c m‖) := by
  have j₀ : 1 ≤ T+1 := by linarith
  obtain ⟨P,d,a,v,_,F⟩ := select s b t (Q:=fun C k n m ↦ velocity c n ≠ velocity c m ∧
    Bounds c k (C*‖velocity c n - velocity c m‖))
    (fun _ r ↦ uniform s h b j₀ r) N p o
  refine ⟨P,d,a,v,?_⟩
  intro k i j x V G H
  obtain ⟨n,w,m,y,l,C,_,q,u,D⟩ := F V G H
  exact ⟨n,w,m,y,l,u,D.mono (mul_le_mul_of_nonneg_right q (norm_nonneg _))⟩

public theorem cluster_small (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (p : 0 < R) (o : R ≤ 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃k i j : ℕ⦄ ⦃x : ℂ⦄, Shielded c k B → Hit c k i j x T δ →
        (Moment.visits c k j x R).card ≤ N → Small c k ε := by
  obtain ⟨_,d,_,v,_,F⟩ := select s b t (Q:=fun _ k _ _ ↦ Small c k ε)
    (fun _ r ↦ by
      obtain ⟨δ,q,U⟩ := isolated_small s h b (show 1 ≤ T+1 by linarith) r e
      exact ⟨1,δ,one_pos,q,U⟩) N p o
  refine ⟨d,v,?_⟩
  intro k i j x V G H
  obtain ⟨_,_,_,_,_,_,_,_,D⟩ := F V G H
  exact D

/-- Expansion and closeness alone force flatness throughout the prefix
at any parameter where coverage fails. -/
public theorem expanding_small (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (r : 1 < A) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B → Revisit c k i j T η δ →
      A*‖dyn c i‖ ≤ ‖dyn c j‖ → Small c k ε := by
  obtain ⟨a,N,z,J⟩ := expanding_count s b t p r
  obtain ⟨d,u,D⟩ := cluster_small s h b t N (lt_min z one_pos) (min_le_right ..) e
  refine ⟨min a d,lt_min z u,?_⟩
  intro k i j S V G
  apply D (i:=i) (j:=j) S ⟨V.first,V.last,V.bounded,(dist_self _).le.trans u.le,
    V.gap.trans (min_le_right ..)⟩
  refine le_trans (Finset.card_le_card ?_) (J S (V.relax (min_le_left ..)) G)
  intro l l₀
  obtain ⟨l₁,m⟩ := mem_visits.mp l₀
  exact mem_visits.mpr ⟨l₁.trans V.last,m.trans (min_le_left ..)⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
