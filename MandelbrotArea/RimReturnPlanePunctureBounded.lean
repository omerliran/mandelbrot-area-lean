module

public import MandelbrotArea.RimReturnPlanePunctureOmission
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
# Local boundedness on a neighborhood omitting two values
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
public lemma compact_bound (k : IsCompact S) (H : S ⊆ calm f) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ z ∈ S, ‖f^[n] z‖ ≤ B := by
  refine k.induction_on (p:=fun U ↦ ∃ B : ℝ, ∀ n : ℕ, ∀ z ∈ U, ‖f^[n] z‖ ≤ B) ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ _ h ↦ (notMem_empty _ h).elim⟩
  · rintro A B t ⟨M,W⟩
    exact ⟨M,fun n z a ↦ W n z (t a)⟩
  · rintro A B ⟨M,W⟩ ⟨N,L⟩
    refine ⟨max M N,fun n z q ↦ ?_⟩
    rcases q with q|q
    · exact (W n z q).trans (le_max_left _ _)
    exact (L n z q).trans (le_max_right _ _)
  intro z h
  obtain ⟨r,M,p,b⟩ := (H h)
  exact ⟨ball z r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),M,b⟩

public lemma prefix_bound (g : AnalyticOnNhd ℂ f univ) (k : IsCompact S) (N : ℕ) :
    ∃ B : ℝ, ∀ n < N, ∀ z ∈ S, ‖f^[n] z‖ ≤ B := by
  induction N with
  | zero => exact ⟨0,fun _ e ↦ (Nat.not_lt_zero _ e).elim⟩
  | succ N ih =>
    obtain ⟨B,t⟩ := ih
    obtain ⟨C,w⟩ := k.exists_bound_of_continuousOn ((iterates g N).mono (subset_univ _)).continuousOn
    refine ⟨max B C,?_⟩
    intro n p z h
    rcases (Nat.le_of_lt_succ p).eq_or_lt with rfl|l
    · exact (w _ h).trans (le_max_right _ _)
    exact (t _ l _ h).trans (le_max_left _ _)

public lemma propagate (g : AnalyticOnNhd ℂ f univ) (m : x ∈ omission f)
    (w : ∀ r : ℝ, 0 < r → ∃ y ∈ closedBall x r, ∃ M : ℝ, ∀ n : ℕ, ‖f^[n] y‖ ≤ M) :
    x ∈ calm f := by
  obtain ⟨a,b,d,N,q⟩ := m
  obtain ⟨r,p,t⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨y,j,M,Y⟩ := w _ (half_pos p)
  obtain ⟨B,k⟩ := prefix_bound g (isCompact_closedBall x (r/2)) N
  let C := max 1 ((M+‖a‖)/‖b-a‖)
  refine ⟨r/2,max B (Punctures.cost 2 C*‖b-a‖+‖a‖),half_pos p,?_⟩
  intro n z u
  rcases lt_or_ge n N with l|l
  · exact (k n l z (ball_subset_closedBall u)).trans (le_max_left _ _)
  have y₀ : ‖f^[n] y-a‖ ≤ C*‖b-a‖ :=
    (norm_sub_le _ _).trans ((add_le_add_left (Y n) _).trans
      ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr d.symm))).mp (le_max_right _ _)))
  have v := two (half_pos p) d ((iterates g n).mono (subset_univ _))
    (fun z h ↦ t (by rwa [two_mul,add_halves] at h) n l) j
    (ball_subset_closedBall u) (le_max_left _ _) y₀
  exact (norm_le_norm_sub_add _ a).trans ((add_le_add_left v _).trans (le_max_right _ _))

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
