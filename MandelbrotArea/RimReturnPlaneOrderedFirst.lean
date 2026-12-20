module

public import MandelbrotArea.RimReturnPlaneOrderedUniform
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
# The first entrance and any fixed number of prior visits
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
@[expose] public def prior (c y z : ℂ) (n : ℕ) (R : ℝ) :=
  (Finset.range n).filter fun i ↦ 0 < i ∧ (quad c)^[i] z ∈ ball y (1024*R)

public lemma sparse_count (d : (prior c y z n R).card ≤ N) :
    sparse (past c y z n R) (times c y n R) N := by
  intro J q u
  let i := J.min' u
  let K := neighbors (past c y z n R) J i
  have a (j) (w : j ∈ K) : i < j ∧ j < n := by
    obtain ⟨m,b,_⟩ := Finset.mem_filter.mp w
    exact ⟨lt_of_le_of_ne (J.min'_le _ m) b,Finset.mem_range.mp (Finset.mem_filter.mp (q m)).1⟩
  let f (j : ℕ) := n-(j-i)
  have e : Set.InjOn f ↑K := by
    intro j m l r g
    have := a j m
    have := a l r
    unfold f at g
    omega
  refine ⟨i,J.min'_mem u,?_⟩
  apply le_trans _ d
  change K.card ≤ _
  rw [← Finset.card_image_of_injOn e]
  apply Finset.card_le_card
  intro t l
  obtain ⟨j,w,rfl⟩ := Finset.mem_image.mp l
  have k := a j w
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f;omega),by unfold f;omega,?_⟩
  have v := (Finset.mem_filter.mp w).2.2
  rw [Nat.sub_eq_zero_of_le k.1.le,zero_add] at v
  exact v

public theorem Works.lift (h : Works c k o r α N)
    (u : 0 < n) (j : (quad c)^[n] z = y)
    (m : y ∈ closedBall (critical k c*o) (‖critical k c‖*r))
    (g : ∀ i < n, α*‖critical k c‖ ≤ ‖(quad c)^[i] z‖)
    (d : (prior c y z n (‖critical k c‖*r)).card ≤ N) :
    ∃ G, Lift c G y n (250*(‖critical k c‖*r)) ∧ G y = z := by
  subst y
  exact h z n u m g (sparse_count d)

public theorem Works.first (h : Works c k o r α N)
    (u : 0 < n) (j : (quad c)^[n] z = y)
    (m : y ∈ closedBall (critical k c*o) (‖critical k c‖*r))
    (g : ∀ i < n, α*‖critical k c‖ ≤ ‖(quad c)^[i] z‖)
    (d : ∀ i : ℕ, 0 < i → i < n →
      (quad c)^[i] z ∉ ball y (1024*(‖critical k c‖*r))) :
    ∃ G, Lift c G y n (250*(‖critical k c‖*r)) ∧ G y = z := by
  apply h.lift u j m g
  have a : prior c y z n (‖critical k c‖*r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i w
    obtain ⟨e,t,v⟩ := Finset.mem_filter.mp w
    exact d i t (Finset.mem_range.mp e) v
  rw [a,Finset.card_empty]
  exact Nat.zero_le _

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
