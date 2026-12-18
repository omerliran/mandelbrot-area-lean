module

public import MandelbrotArea.HankelSections
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two extremal eigenvectors and the common bound of finite sections

The whole matrix is defined without the zeroth frequency. Its largest
eigenvalue and the least common bound for all principal section norms
coincide, and determine the unweighted radial sum.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public lemma second : sequence 2 = -1/16 := by
  have t := table_correct (by decide : 0 < 2)
  rw [frequency,moment_two] at t
  have v : table 2 = -5*π/8 := by exact_mod_cast t.symm
  rw [sequence,response_step,Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton]
  change (table 2 * sequence 0 + table 1 * sequence 1) / π = _
  rw [v,initial,table_one,first]
  field_simp
  ring

@[expose] public def vector (t : ℝ) (i : ℕ) := square 0 i + t * hankel 0 i

public lemma vector_nonzero (t : ℝ) (e : t^2 = scale^2) : ∃ i, vector t i ≠ 0 := by
  by_contra! h
  have p := h 0
  have q := h 1
  rw [vector,square_zero,hankel,zero_add,first] at p
  rw [vector,square_edge one_pos,hankel,zero_add,first,second] at q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with r | r <;> linarith

public lemma vector_sum (t : ℝ) : Summable (fun i ↦ vector t i ^ 2) := by
  apply (summable_nat_add_iff 1).mp
  have u := (summable_nat_add_iff 1).mpr total_sum.summable
  have a := u.mul_left ((scale-1)^2)
  have b := ((summable_nat_add_iff 1).mpr (row_sum 0)).mul_left (t^2)
  refine ((a.add b).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_
  intro n
  dsimp only [vector]
  rw [square_edge (by omega)]
  nlinarith only [sq_nonneg ((scale-1) * sequence (n+1) - t * hankel 0 (n+1))]

public theorem eigen {t : ℝ} (e : t^2 = scale^2) : Eigen t := by
  refine ⟨vector t,vector_nonzero t e,vector_sum t,fun j ↦ ?_⟩
  have v := (cube_sum 0 j).add ((square_sum 0 j).mul_left t)
  rw [← e,show t^2 * hankel 0 j + t * square 0 j = t * vector t j by unfold vector; ring] at v
  exact v.congr_fun fun i ↦ by unfold vector; ring

public theorem largest : IsGreatest {t | Eigen t} scale :=
  ⟨eigen rfl, fun t b ↦ (le_abs_self t).trans (controls.eigen_bound b)⟩

public theorem smallest : IsLeast {t | Eigen t} (-scale) :=
  ⟨eigen (neg_sq _), fun _ b ↦ (abs_le.mp (controls.eigen_bound b)).1⟩

public theorem sharp : IsLeast {t | Controls t} scale := by
  refine ⟨controls,fun t (b : Controls t) ↦ ?_⟩
  simpa only [abs_of_pos scale_pos] using b.eigen_bound largest.1

@[expose] public def sectionNorm : ℝ := sInf {t | Controls t}

public theorem radial_norm : (∑' w : Phase, scaledRadial w) = ((π*(sectionNorm⁻¹-2):ℝ):ℂ) := by
  rw [sectionNorm,sharp.csInf_eq,radial_scale]

public theorem radial_eigen :
    (∑' w : Phase, scaledRadial w) = ((π*((sSup {t | Eigen t})⁻¹-2):ℝ):ℂ) := by
  rw [largest.csSup_eq,radial_scale]

end
end MandelbrotArea.Periods.Resolvent
