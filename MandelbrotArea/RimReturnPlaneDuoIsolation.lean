module

public import MandelbrotArea.RimReturnPlaneDuoAnnuli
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
# Isolation in the limiting prefix from a bounded local visit count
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

variable {Q : ℕ → ℕ → Prop}

public lemma Focused.nonzero [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : Focused l c κ₀ B T η Q x) : x ≠ 0 := by
  rintro rfl
  let A := B*Rescaling.Span.scaleCost
  have a : 0 < A := one_pos.trans_le
    (one_le_mul_of_one_le_of_one_le b Rescaling.Span.scale_one)
  obtain ⟨v,H,i,j,Z,_,V⟩ := (h _ (show 0 < 1/(2*A) by positivity)).exists
  have F : ‖critical (κ₀ v) c‖ ≤ A*‖critical i c‖ :=
    (protects H le_rfl).lower s.exceptional_mem.2 b (Z.first.le.trans Z.last)
  have p := norm_pos_iff.mpr (s.no_center (κ₀ v))
  rw [dist_zero_right,Moment.point,norm_div,div_le_iff₀ p,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < 2*A)] at V
  linarith only [V,F,p]

/-- Choose the smallest upper bound for the number of visits on any
neighborhood. No other limiting post can remain in its interior. -/
public theorem isolated (L : Ultrafilter ι) (w : x ≠ 0) (p : 0 < R)
    (h : ∀ᶠ v in (L:Filter ι), (visits c (κ₀ v) (κ₀ v) x R).card ≤ N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, 0 < dist z x → dist z x ≤ ρ →
      z ∈ domain (L:Filter ι) c κ₀ (fun v ↦ κ₀ v+1) := by
  let C := fun n : ℕ ↦ ∃ r : ℝ, 0 < r ∧
    ∀ᶠ v in (L:Filter ι), (visits c (κ₀ v) (κ₀ v) x r).card ≤ n
  have E : ∃ n, C n := ⟨N,R,p,h⟩
  obtain ⟨r,y,V⟩ := Nat.find_spec E
  refine ⟨min (r/2) (‖x‖/2),lt_min (half_pos y) (half_pos (norm_pos_iff.mpr w)),?_⟩
  intro z a b
  have u := b.trans (min_le_left _ _)
  have t : z ≠ 0 := by
    rintro rfl
    have G := b.trans (min_le_right _ _)
    rw [dist_zero_left] at G
    exact (half_lt_self (norm_pos_iff.mpr w)).not_ge G
  let d := dist z x/4
  have D : 0 < d := by unfold d;linarith only [a]
  refine ⟨min d ‖z‖,lt_min D (norm_pos_iff.mpr t),?_⟩
  by_contra U
  have W := Ultrafilter.eventually_not.mpr U
  have A : ∀ᶠ v in (L:Filter ι),
      (visits c (κ₀ v) (κ₀ v) x d).card < Nat.find E := by
    filter_upwards [V,W] with v f g
    obtain ⟨n,n₀,g₀⟩ := not_forall.mp (fun m ↦ g ⟨min_le_right _ _,m⟩) |>.imp
      fun _ m ↦ not_imp.mp m
    have q : dist (Moment.point c (κ₀ v) n) z < d :=
      lt_of_lt_of_le (lt_of_not_ge g₀) (min_le_left _ _)
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) f
    have sub : visits c (κ₀ v) (κ₀ v) x d ⊆ visits c (κ₀ v) (κ₀ v) x r :=
      fun _ m ↦ mem_visits.mpr ⟨(mem_visits.mp m).1,(mem_visits.mp m).2.trans
        (by unfold d;linarith only [u,y])⟩
    apply (Finset.ssubset_iff_of_subset sub).mpr
    refine ⟨n,mem_visits.mpr ⟨Nat.le_of_lt_succ n₀,?_⟩,?_⟩
    · exact (dist_triangle _ z _).trans (by unfold d at q;linarith only [q,u,y])
    intro m
    have G := (mem_visits.mp m).2
    have J := dist_triangle_left z x (Moment.point c (κ₀ v) n)
    unfold d at q G
    linarith only [q,G,J,a]
  have o := Nat.zero_lt_of_lt A.exists.choose_spec
  exact Nat.find_min E (Nat.sub_one_lt o.ne') ⟨d,D,A.mono fun _ m ↦ by omega⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
