module

public import MandelbrotArea.RimReturnPlaneSurvivorLive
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
# Survival throughout the complement of the regular set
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


public lemma lives.reindex (j : κ₀ =ᶠ[l] ν₀) :
    lives l c κ₀ W ⊆ lives l c ν₀ W := by
  intro x h S v w r p n
  filter_upwards [h S v w r p n,j] with i e f
  rwa [← f]

public lemma lives.mono (j : S ⊆ W) :
    lives l c κ₀ W ⊆ lives l c κ₀ S :=
  fun _ h K a ↦ h K (a.trans j)

public lemma boundary_blocked (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) D) (d : z ∈ D)
    (v : z ∈ frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀)))
    (w : S ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀)) (k : IsCompact S) :
    Blocked (L:Filter ι) c κ₀ (fun i ↦ physical (critical (κ₀ i) c) S) z := by
  rw [regularSet_open.frontier_eq] at v
  obtain ⟨C,h⟩ := BoundedOn.compact k w
  obtain ⟨X₀,_,N⟩ := T.budgets
  obtain ⟨M,b⟩ := k.isBounded.subset_ball 0
  let R := max 1 M
  have e : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have f := q.mul_const R
  rw [zero_mul] at f
  have y : z ∈ Sᶜ := fun l ↦ v.2 (w l)
  obtain ⟨t,p,i⟩ := Metric.isOpen_iff.mp k.isClosed.isOpen_compl _ y
  have W : Blocked (L:Filter ι) c κ₀ (fun i ↦ physical (critical (κ₀ i) c) S) z := by
    apply boundary (C:=R^2*π*max 0 C) L s T q a d v.1 v.2 (half_pos p)
    filter_upwards [h,f.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4))] with n m l
    have q₀ := norm_pos_iff.mpr (s.no_center (κ₀ n))
    obtain ⟨h₀,h₁,h₂⟩ := physical_mass (N n).integrable k q₀ e
      (b.trans (ball_subset_ball (le_max_right _ _))) l m
    exact ⟨h₀,h₁,h₂,physical_disjoint q₀ ((closedBall_subset_ball (half_lt_self p)).trans i)⟩
  exact W

public structure Barrier (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (S W : Set ℂ) : Prop
    extends Delivery.Flow l c κ₀ S W where
  returns : Reach.clear l c κ₀ \ W ⊆ lives l c κ₀ W
  blocked_returns : ∀ z ∈ Reach.clear l c κ₀, z ∈ frontier W →
    ∀ K ⊆ W, IsCompact K → Blocked l c κ₀ (fun i ↦ physical (critical (κ₀ i) c) K) z

public theorem Barrier.weaken (f : Barrier l c κ₀ S W) (j : O ⊆ S) :
    Barrier l c κ₀ O W := ⟨f.toFlow.weaken j,f.returns,f.blocked_returns⟩

public theorem necessary (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (k : IsCompact S) (u : S ⊆ Reach.clear (L:Filter ι) c κ₀) :
    ∃ W, Barrier (L:Filter ι) c κ₀ S W := by
  obtain ⟨k,Z,j,X,q,a,f⟩ := Delivery.necessary_data L s h b t p w k u
  have H := (partial_limit (c:=c) (W:=∅) j.symm).1
  refine ⟨_,f,?_,?_⟩
  · rintro x ⟨v,y⟩
    exact lives.reindex j (survives L s X q a ⟨H v,y⟩)
  intro z i v K g m r d p e
  filter_upwards [boundary_blocked L s X q a (H i) v g m r d p e,j] with u b h
  rwa [← h]

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
