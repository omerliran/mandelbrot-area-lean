module

public import MandelbrotArea.QuadCutPatches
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

/-!
# Exact matching of the removed principal parts
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

public lemma start_step (c : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    start c n r z + start c n r (-z) = (2*z)^2 * principal c n 0 r (quad c z) := by
  rw [start,start,neg_sq,show quad c (-z) = quad c z by rw [quad,quad,neg_sq]]
  ring

public lemma branch_step (l : i < n) (m : z ∈ patch c i r) :
    principal c n i r z = (2*z)^2 * principal c n (i+1) r (quad c z) := by
  have p : quad c z ∈ patch c (i+1) r := by rw [next]; exact mem_image_of_mem _ m
  rw [principal,indicator_of_mem m,principal,indicator_of_mem p,
    show n-i = n-(i+1)+1 by omega,iterate_succ,
    deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
      (quad_deriv c z).differentiableAt,comp_apply,(quad_deriv c z).deriv]
  ring

public lemma absent (m : z ∉ patch c i r) (n : ℕ) : principal c n i r z = 0 :=
  indicator_of_notMem m _

namespace Tube
variable (h : Tube c n r R B)
include h

omit h in
public theorem match_step_to (h₀ : Tube c q r R B) (en : n ≤ q) (l : i < n) (z : ℂ) :
    principal c n i r z + principal c n i r (-z) =
    (2*z)^2 * principal c n (i+1) r (quad c z) := by
  by_cases m : z ∈ patch c i r
  · rw [absent (h₀.disjoint (l.trans_le en) m),add_zero,branch_step l m]
  by_cases v : -z ∈ patch c i r
  · rw [absent m,zero_add,branch_step l v,show quad c (-z) = quad c z by rw [quad,quad,neg_sq]]
    ring
  have e : quad c z ∉ patch c (i+1) r := by
    rw [next]
    rintro ⟨x,t,g⟩
    rw [quad,quad] at g
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel g) with d | d
    · exact m (d ▸ t)
    · exact v (d ▸ t)
  rw [absent m,absent v,absent e,zero_add,mul_zero]

public theorem match_step (l : i < n) (z : ℂ) :
    principal c n i r z + principal c n i r (-z) =
    (2*z)^2 * principal c n (i+1) r (quad c z) :=
  h.match_step_to le_rfl l z

omit h in
public theorem match_sum_to (h₀ : Tube c q r R B) (en : n ≤ q) (z : ℂ) :
    start c n r z + start c n r (-z) +
      ∑ i ∈ Finset.range n, (principal c n i r z + principal c n i r (-z)) =
      (2*z)^2 * ((∑ i ∈ Finset.range n, principal c n i r (quad c z)) +
        principal c n n r (quad c z)) := by
  rw [start_step,Finset.sum_congr rfl (fun i l ↦ h₀.match_step_to en (Finset.mem_range.mp l) z),
    ← Finset.mul_sum,← mul_add,← Finset.sum_range_succ,Finset.sum_range_succ',add_comm]

public theorem match_sum (z : ℂ) :
    start c n r z + start c n r (-z) +
      ∑ i ∈ Finset.range n, (principal c n i r z + principal c n i r (-z)) =
      (2*z)^2 * ((∑ i ∈ Finset.range n, principal c n i r (quad c z)) +
        principal c n n r (quad c z)) :=
  h.match_sum_to le_rfl z

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
