module

public import MandelbrotArea.RimReturnPlaneFlatMatrix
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
# Later logarithmic tests on the collision disk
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

/-- Subtract a holomorphic function on the disk. Only the visits inside it
contribute to the error. No count elsewhere is needed. -/
public theorem local_matrix (Ω : Source c k r ρ A B δ) (l : j ≤ k) (g : Chain c j β₀)
    (t : 1 ≤ T) (m : 1 ≤ M) (x₀ : ‖x‖ ≤ T) (o : d < ‖x‖) (e : d ≤ 1)
    (p : 0 < η) (a : (Moment.visits c k k x d).card ≤ N)
    (b : ∀ n ∈ Moment.visits c k k x d, η ≤ ‖dyn c (n+1)‖) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall x d) ∧ ∀ z, TestedOn c k M z →
      ‖Moment.corrected c k (form c j β₀) (rate c j) z-G z‖ ≤ N*(price A (T+1) M η * A) := by
  let P := fun n ↦ dist (Moment.point c k n) x ≤ d
  let I := (Finset.range j).filter P
  have s : I ⊆ Moment.visits c k k x d := by
    intro i w
    obtain ⟨y,h⟩ := Finset.mem_filter.mp w
    exact mem_visits.mpr ⟨(Finset.mem_range.mp y).le.trans l,h⟩
  let f := fun (z : ℂ) n ↦ matrixTerm c k β₀ n z
  let G := fun z ↦ (∑ n ∈ Finset.range j with ¬P n, f z n) + (2/z^2 + (critical k c/critical j c)/z)
  refine ⟨G,?_,?_⟩
  · intro z v
    have u : z ≠ 0 := by
      rintro rfl
      exact o.not_ge (by simpa using mem_closedBall.mp v)
    apply AnalyticAt.add _ ((analyticAt_const.div (analyticAt_id.pow 2)
      (pow_ne_zero 2 u)).add (analyticAt_const.div analyticAt_id u))
    apply Finset.analyticAt_fun_sum
    intro i w
    have y : z ≠ Moment.point c k i := by
      rintro rfl
      exact (Finset.mem_filter.mp w).2 (mem_closedBall.mp v)
    have j := sub_ne_zero.mpr y
    unfold f matrixTerm
    rw [convert_pair _ _ (Ω.returns.no_center i) (Ω.returns.no_center k)]
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
      (pow_ne_zero 2 j)).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) j)
  intro z v
  have q : Moment.corrected c k (form c j β₀) (rate c j) z-G z = ∑ n ∈ I, f z n := by
    rw [Moment.corrected,FlightResponse.form_identity Ω.returns g,FlightResponse.polesAt]
    change (∑ n ∈ Finset.range j, f z n)+_ - _ = _
    rw [← Finset.sum_filter_add_sum_filter_not _ P]
    unfold G I
    abel
  rw [q]
  have t₀ : 1 ≤ T+1 := by linarith only [t]
  have y := price_pos Ω.norm t₀ m p
  have z₁ := one_pos.trans_le Ω.norm
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (price A (T+1) M η * A) ?_).trans ?_)
  · intro i h
    exact matrix_bound Ω l g (Finset.mem_range.mp (Finset.mem_filter.mp h).1) t₀ m
      (post_size (s h) x₀ e) p (b i (s h)) v
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card s).trans a))
    (by positivity)

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
