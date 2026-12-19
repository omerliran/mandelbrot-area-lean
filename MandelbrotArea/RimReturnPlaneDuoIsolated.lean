module

public import MandelbrotArea.RimReturnPlaneDuoCoverage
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
# Bounded multiplicity at every isolated puncture of the prefix limit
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

@[expose] public def Isolated (D : Set ℂ) (x : ℂ) :=
  x ∉ D ∧ ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closedBall x R, z ≠ x → z ∈ D

public lemma avoid_compact (a : IsCompact S) (d : S ⊆ domain l c κ₀ (fun i ↦ κ₀ i+1)) :
    ∀ᶠ i in l, ∀ n ≤ κ₀ i, Moment.point c (κ₀ i) n ∉ S := by
  let P := fun S : Set ℂ ↦ ∀ᶠ i in l, ∀ n ≤ κ₀ i, Moment.point c (κ₀ i) n ∉ S
  apply a.induction_on (p:=P)
  · exact Eventually.of_forall fun _ _ _ m ↦ m.elim
  · intro U V j h
    exact h.mono fun _ g n w v ↦ g n w (j v)
  · intro U V g h
    exact (g.and h).mono fun _ f n w v ↦ v.elim (f.1 n w) (f.2 n w)
  intro x m
  obtain ⟨r,p,H⟩ := d m
  refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),?_⟩
  exact H.mono fun _ f n w v ↦ (mem_ball.mp v).not_ge (f.2 n (Nat.lt_succ_of_le w))

/-- Isolation of a missing prefix value alone forces bounded multiplicity and
a derivative floor for every hit in a fixed neighborhood, with no time margin. -/
public theorem isolated_count (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : Isolated (domain l c κ₀ (fun i ↦ κ₀ i+1)) x) :
    ∃ R η : ℝ, ∃ J : ℕ, 0 < R ∧ 0 < η ∧ ∀ᶠ i in l, Shielded c (κ₀ i) B →
      (visits c (κ₀ i) (κ₀ i) x R).card ≤ J ∧
      ∀ n ∈ visits c (κ₀ i) (κ₀ i) x R, η ≤ ‖dyn c (n+1)‖ := by
  obtain ⟨_,d,p,H⟩ := h
  let T := ‖x‖+1
  have t : 1 ≤ T := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨r,η,J,q,_,g,F⟩ := first_floor b t (half_pos p)
  let ε := min 1 (min (r/2) (d/2))
  have y : 0 < ε := by unfold ε; positivity
  have v : ε ≤ 1 := min_le_left _ _
  have u : ε ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have w : ε ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  have G := avoid_compact (l:=l) (κ₀:=κ₀) (c:=c)
    ((isCompact_closedBall x d).diff (isOpen_ball (x:=x) (ε:=ε)))
    (fun z j ↦ H z j.1 (fun e ↦ j.2 (e.symm ▸ mem_ball_self y)))
  refine ⟨ε,η,J,y,g,?_⟩
  filter_upwards [G] with i e a
  let I := visits c (κ₀ i) (κ₀ i) x ε
  by_cases m : I.Nonempty
  · let n := I.min' m
    have M : n ∈ I := I.min'_mem m
    have L := mem_visits.mp M
    have Q := post_size M (le_refl ‖x‖) v
    have W (j : ℕ) (f : j < n) : d/2 ≤ dist (Moment.point c (κ₀ i) j)
        (Moment.point c (κ₀ i) n) := by
      by_contra! t
      have k := f.le.trans L.1
      have b₀ : Moment.point c (κ₀ i) j ∈ closedBall x d := mem_closedBall.mpr (by
        linarith only [w,L.2,t,dist_triangle (Moment.point c (κ₀ i) j)
          (Moment.point c (κ₀ i) n) x])
      have Y : j ∈ I := mem_visits.mpr ⟨k,le_of_not_gt fun z ↦ e j k
        ⟨b₀,fun h ↦ z.not_ge (mem_ball.mp h).le⟩⟩
      exact f.not_ge (I.min'_le j Y)
    obtain ⟨D,E⟩ := F s a L.1 Q W
    have V : I ⊆ visits c (κ₀ i) (κ₀ i) (Moment.point c (κ₀ i) n) r := by
      intro j z
      have A := mem_visits.mp z
      exact mem_visits.mpr ⟨A.1,by
        linarith only [u,A.2,L.2,dist_triangle_right (Moment.point c (κ₀ i) j) (Moment.point c (κ₀ i) n) x]⟩
    exact ⟨(Finset.card_le_card V).trans D,fun _ k ↦ E _ (V k)⟩
  change I.card ≤ _ ∧ ∀ n ∈ I, _
  simp [Finset.not_nonempty_iff_eq_empty.mp m]

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
