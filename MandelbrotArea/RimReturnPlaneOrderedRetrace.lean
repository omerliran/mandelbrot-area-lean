module

public import MandelbrotArea.RimReturnPlaneOrderedSpan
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
import Mathlib.Combinatorics.Pigeonhole

/-!
# Almost repeated positions and derivatives after many blocks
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
/-- Refine a derivative sublist by normalized position. -/
public lemma narrow_position (o : ℂ) (R : ℝ) (e : 0 < ε) :
    ∃ K : ℕ, ∀ {c u : ℂ} {α : ℝ} {j M : ℕ} {I : Finset ℕ},
      u ≠ 0 → I ⊆ actual c u o R α j → K*M < I.card →
      ∃ J ⊆ I, M < J.card ∧
        ∀ i ∈ J, ∀ m ∈ J, dist (critical i c) (critical m c) < ε*‖u‖ := by
  obtain ⟨S,_,t,H⟩ := (isCompact_closedBall o R).finite_cover_balls (half_pos e)
  refine ⟨t.toFinset.card,?_⟩
  intro c u α j M I v h l
  let g := fun i ↦ critical i c/u
  have p := norm_pos_iff.mpr v
  have w (i) (f : i ∈ I) : ∃ x ∈ t.toFinset, g i ∈ ball x (ε/2) := by
    have a : g i ∈ closedBall o R := by
      unfold g
      rw [mem_closedBall,Plane.shifted v,div_le_iff₀ p,mul_comm R]
      exact mem_closedBall.mp (Finset.mem_filter.mp (h f)).2.1
    obtain ⟨x,q⟩ := mem_iUnion.mp (H a)
    obtain ⟨v,k⟩ := mem_iUnion.mp q
    exact ⟨x,t.mem_toFinset.mpr v,k⟩
  choose! f m r using w
  obtain ⟨x,_,q⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to m l
  refine ⟨_,Finset.filter_subset (fun i ↦ f i = x) I,q,?_⟩
  intro i a k b
  obtain ⟨u₁,y⟩ := Finset.mem_filter.mp a
  obtain ⟨u₂,z⟩ := Finset.mem_filter.mp b
  have k₁ := mem_ball.mp (r i u₁)
  have k₂ := mem_ball.mp (r k u₂)
  rw [y] at k₁
  rw [z] at k₂
  have k₃ : dist (g i) (g k) < ε := by
    linarith only [k₁,k₂,dist_triangle_right (g i) (g k) x]
  unfold g at k₃
  rwa [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,div_lt_iff₀ p] at k₃

/-- A return of the critical orbit itself whose complex derivative
is close to one. Its duration exceeds L full shielded prefixes. -/
@[expose] public def retraces (c : ℂ) (k : ℕ) (o : ℂ) (d α ε : ℝ) (L : ℕ) :=
  let u := critical k c
  ∃ i j : ℕ, i+L*(k+1) < j ∧
    critical i c ∈ closedBall (u*o) (‖u‖*d) ∧
    critical j c ∈ closedBall (u*o) (‖u‖*d) ∧
    dist (critical i c) (critical j c) < ε*‖u‖ ∧
    dist (dyn c i) (dyn c j) < ε*‖dyn c i‖ ∧
    ∀ t, i ≤ t → t < j → α*‖u‖ ≤ ‖critical t c‖

public theorem retrace_of_cap (s : InfiniteReturns c) (o : ℂ) (R : ℝ)
    (e : 0 < ε) (M L : ℕ) :
    ∃ Q : ℕ, ∀ {k j : ℕ} {α : ℝ},
      (∀ I ⊆ actual c (critical k c) o R α j,
        (∀ a ∈ I, ∀ b ∈ I, b-a ≤ k) → I.card ≤ M) →
      Q < (actual c (critical k c) o R α j).card → retraces c k o R α ε L := by
  obtain ⟨K,F⟩ := narrow e
  obtain ⟨C,G⟩ := narrow_position o R e
  refine ⟨K*(C*((L+1)*M)),?_⟩
  intro k j α H b
  obtain ⟨I,d,w,y⟩ := F s b
  obtain ⟨J,v,u,z⟩ := G (s.no_center _) d w
  have A := v.trans d
  obtain ⟨m,g,n,q,l⟩ := far_pair (fun E h ↦ H E (h.trans A)) u
  obtain ⟨_,a,_,_,f⟩ := Finset.mem_filter.mp (A g)
  obtain ⟨b₁,p,_⟩ := Finset.mem_filter.mp (A q)
  exact ⟨m,n,l,a,p,z _ g _ q,y _ (v g) _ (v q),
    fun i r t ↦ f i r (t.trans (Finset.mem_range.mp b₁))⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
