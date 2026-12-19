module

public import MandelbrotArea.RimReturnPlaneDuoFloor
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
# Uniformly bounded pole contributions near an isolated first visit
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

public lemma pole_bound (Ω : Source c k r ρ A B δ) (l : j ≤ k)
    (t : 1 ≤ T) (m : 1 ≤ M) (h : ‖Moment.point c k i‖ ≤ T+1)
    (v : i ≤ k) (p : 0 < η) (u : η ≤ ‖dyn c (i+1)‖) (a : TestedOn c k M z) :
    ‖Moment.charge c k j i/(z-Moment.point c k i)‖ ≤ 4096*A/η*(T+1)*M := by
  have E := one_pos.trans_le m
  have P := one_pos.trans_le Ω.norm
  have Q := one_pos.trans_le t
  have b : 1/M ≤ ‖z-Moment.point c k i‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact a.2.2 i v
  rw [norm_div,Moment.charge,norm_mul,norm_neg]
  apply (div_le_div_of_nonneg_right (mul_le_mul
    ((FlightResponse.line_bound Ω l i).trans (div_le_div_of_nonneg_left (by positivity) p u))
      h (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (one_div_pos.mpr E) b).trans
  simp [div_eq_mul_inv]

/-- Subtract a holomorphic function on the disk. Only the visits inside it
contribute to the error. No count elsewhere is needed. -/
public lemma local_part (Ω : Source c k r ρ A B δ) (l : j ≤ k)
    (t : 1 ≤ T) (m : 1 ≤ M) (x₀ : ‖x‖ ≤ T) (o : d < ‖x‖) (e : d ≤ 1)
    (p : 0 < η) (a : (visits c k k x d).card ≤ N)
    (b : ∀ n ∈ visits c k k x d, η ≤ ‖dyn c (n+1)‖) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall x d) ∧ ∀ z, TestedOn c k M z →
      ‖Moment.part c k j z-G z‖ ≤ N*(4096*A/η*(T+1)*M) := by
  let P := fun n ↦ dist (Moment.point c k n) x ≤ d
  let I := (Finset.range j).filter P
  have s : I ⊆ visits c k k x d := by
    intro i w
    obtain ⟨y,h⟩ := Finset.mem_filter.mp w
    exact mem_visits.mpr ⟨(Finset.mem_range.mp y).le.trans l,h⟩
  let f := fun (z : ℂ) n ↦ Moment.charge c k j n/(z-Moment.point c k n)
  let G := fun z ↦ (∑ n ∈ Finset.range j with ¬P n, f z n) + (critical k c/critical j c)/z
  refine ⟨G,?_,?_⟩
  · intro z v
    have u : z ≠ 0 := by
      rintro rfl
      exact o.not_ge (by simpa using mem_closedBall.mp v)
    apply AnalyticAt.add _ (analyticAt_const.div analyticAt_id u)
    apply Finset.analyticAt_fun_sum
    intro i w
    have y : z ≠ Moment.point c k i := by
      rintro rfl
      exact (Finset.mem_filter.mp w).2 (mem_closedBall.mp v)
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr y)
  intro z v
  have q : Moment.part c k j z-G z = ∑ n ∈ I, f z n := by
    rw [partial_fractions Ω.returns]
    change (∑ n ∈ Finset.range j, f z n)+_ - _ = _
    rw [← Finset.sum_filter_add_sum_filter_not _ P]
    unfold G I
    abel
  rw [q]
  have w := one_pos.trans_le t
  have y := one_pos.trans_le m
  have z₁ := one_pos.trans_le Ω.norm
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (4096*A/η*(T+1)*M) ?_).trans ?_)
  · intro i h
    exact pole_bound Ω l t m (post_size (s h) x₀ e) (mem_visits.mp (s h)).1 p (b i (s h)) v
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card s).trans a))
    (by positivity)

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
