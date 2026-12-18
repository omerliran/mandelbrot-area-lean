module

public import MandelbrotArea.StringCount
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bound for the sum of conformal radii on an arbitrary index set
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

/-- The restricted sum form of the weak square bound. -/
public theorem weak_sum {f : ℕ → ℝ} (a : 0 < A)
    (d : ∀ J ⊆ I, ∀ j ∈ J, (∀ i ∈ J, f j ≤ f i) → Real.sqrt J.card * f j ≤ A) :
    ∑ i ∈ I, f i ≤ 2*A*Real.sqrt I.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
  rcases I.eq_empty_or_nonempty with e|v
  · simp [e]
  obtain ⟨j,m,b⟩ := I.exists_min_image f v
  let J := I.erase j
  have g : J ⊆ I := Finset.erase_subset _ _
  have h := ih J (Finset.erase_ssubset m) (fun T s ↦ d T (s.trans g))
  have y := d I Subset.rfl j m b
  have u : (J.card : ℝ) + 1 = I.card := by exact_mod_cast Finset.card_erase_add_one m
  have l : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr v
  have r : 1 ≤ 2*(Real.sqrt I.card-Real.sqrt J.card)*Real.sqrt I.card := by
    nlinarith only [Real.sq_sqrt l.le,Real.sq_sqrt (by positivity : (0:ℝ) ≤ J.card),u,
      sq_nonneg (Real.sqrt I.card-Real.sqrt J.card)]
  have k : f j ≤ 2*A*(Real.sqrt I.card-Real.sqrt J.card) := by
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr l)).mp
    linarith only [y,mul_le_mul_of_nonneg_left r a.le]
  rw [← Finset.sum_erase_add I f m]
  change (∑ i ∈ J, f i) + f j ≤ _
  linarith only [h,k]

public theorem Separated.sum (d : Separated I G)
    (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A) :
    ∑ i ∈ I, scale G i ≤ 24*A*Real.sqrt I.card := by
  rw [show 24*A = 2*(12*A) by ring]
  exact weak_sum (by positivity) (fun J s j _ l ↦
    (d.smaller s).count a (fun _ m ↦ b _ (s m)) (norm_nonneg _) l)

@[expose] public def weight (A : ℝ) (G : ℕ → ℂ → ℂ) (i : ℕ) :=
  min (scale G i / A) (A * (scale G i / ‖G i 0‖^2))

public lemma Separated.sum_weight (d : Separated I G) (a : 0 < A) :
    ∑ i ∈ I, weight A G i ≤ 48*Real.sqrt I.card := by
  let U := I.filter fun i ↦ ‖G i 0‖ ≤ A
  let V := I.filter fun i ↦ ¬ ‖G i 0‖ ≤ A
  have u : U ⊆ I := Finset.filter_subset _ _
  have v : V ⊆ I := Finset.filter_subset _ _
  have p := (d.smaller u).sum a (fun _ m ↦ (Finset.mem_filter.mp m).2)
  have q := (d.invert.smaller v).sum (inv_pos.mpr a) (by
    intro i m
    rw [Pi.inv_apply,norm_inv]
    exact (inv_le_inv₀ (a.trans (lt_of_not_ge (Finset.mem_filter.mp m).2)) a).mpr
      (le_of_not_ge (Finset.mem_filter.mp m).2))
  have e : ∑ i ∈ U, weight A G i ≤ 24*Real.sqrt I.card := by
    refine le_trans (Finset.sum_le_sum (fun _ _ ↦ min_le_left _ _)) ?_
    rw [← Finset.sum_div,div_le_iff₀ a]
    linarith only [p,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show (U.card:ℝ) ≤ I.card by exact_mod_cast Finset.card_le_card u)) a.le]
  have f : ∑ i ∈ V, weight A G i ≤ 24*Real.sqrt I.card := by
    refine le_trans (b := ∑ i ∈ V, A * scale (fun j ↦ (G j)⁻¹) i)
      (Finset.sum_le_sum fun i m ↦ by rw [d.inv_scale (v m)]; exact min_le_right _ _) ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left q a.le).trans ?_
    rw [show A*(24*A⁻¹*Real.sqrt V.card) = 24*Real.sqrt V.card by field_simp]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by exact_mod_cast Finset.card_le_card v)) (by norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ ‖G i 0‖ ≤ A)]
  change ∑ i ∈ U, weight A G i + ∑ i ∈ V, weight A G i ≤ _
  linarith

end
end MandelbrotArea.Rigidity.Moving
