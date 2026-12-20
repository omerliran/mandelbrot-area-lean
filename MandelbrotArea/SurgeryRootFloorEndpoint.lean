module

public import MandelbrotArea.SurgeryRootFloorDescent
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
# Lifting a sequence with additive errors through one fixed quadratic
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {b e : ℕ → ℝ} {P : ℕ → ℂ}

/-- Each transition can have its own error and its own inverse cost.
The conclusion concerns the final position and does not assert that
a single preimage follows the entire sequence. -/
public theorem endpoint
    (h : ∀ i ≤ n, 0 < b i ∧ ∀ u ∈ ball c R,
      1 < b i * ‖deriv ((quad c)^[i]) u‖)
    (a₀ : 1 ≤ b 0) (p₀ : dist (P 0) c ≤ e 0)
    (p : ∀ i < n, dist (quad c (P i)) (P (i+1)) ≤ e (i+1))
    (v : ∑ i ∈ Finset.range (n+1), b i * e i < R) :
    ∃ w, (quad c)^[n] w = P n ∧
      dist w c ≤ ∑ i ∈ Finset.range (n+1), b i * e i := by
  induction n with
  | zero =>
    refine ⟨P 0,rfl,?_⟩
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    exact p₀.trans (le_mul_of_one_le_left (dist_nonneg.trans p₀) a₀)
  | succ n ih =>
    rw [Finset.sum_range_succ] at v ⊢
    obtain ⟨g,H⟩ := h (n+1) le_rfl
    have T := p n (Nat.lt_succ_self _)
    obtain ⟨x,W,D⟩ := ih (fun i l ↦ h i (Nat.le_succ_of_le l))
      (fun i l ↦ p i (Nat.lt_succ_of_lt l))
      ((le_add_of_nonneg_right (mul_nonneg g.le (dist_nonneg.trans T))).trans_lt v)
    have M := add_le_add D (mul_le_mul_of_nonneg_left T g.le)
    rw [← W,← iterate_succ_apply' (quad c) n x] at M
    obtain ⟨y,Y,L⟩ := advance g H (M.trans_lt v)
    exact ⟨y,Y,L.trans M⟩

/-- Substituting one perturbed parameter gives the same error at every step. -/
public lemma orbit_endpoint
    (h : ∀ i ≤ n, 0 < b i ∧ ∀ u ∈ ball c R,
      1 < b i * ‖deriv ((quad c)^[i]) u‖)
    (a₀ : 1 ≤ b 0) (v : (∑ i ∈ Finset.range (n+1), b i)*dist c a < R) :
    ∃ w, (quad c)^[n] w = critical n a ∧
      dist w c ≤ (∑ i ∈ Finset.range (n+1), b i)*dist c a := by
  rw [Finset.sum_mul] at v ⊢
  refine endpoint (P:=fun i ↦ critical i a) (e:=fun _ ↦ dist c a)
    h a₀ (dist_comm a c).le (fun i _ ↦ ?_) v
  change dist ((critical i a)^2 + c) ((critical i a)^2 + a) ≤ dist c a
  exact (dist_add_left _ _ _).le

end
end MandelbrotArea.Periods.Surgery.RootFloor
