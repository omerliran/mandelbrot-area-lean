module

public import MandelbrotArea.LocalCubicTargetBound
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

/-!
# A count of weak visits near a specified target
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

open scoped Classical

/-- Only the visits in the target disk with small enough derivative enter the count. -/
@[expose] public def hits (c y : ℂ) (n : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun j ↦ dist (critical j c) y ≤ R ∧
    4096*‖y‖^2*‖dyn c j‖ < R

public lemma hit_mono (c y : ℂ) (R : ℝ) (e : i ≤ j) :
    hits c y i R ⊆ hits c y j R :=
  Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ e))

public lemma reciprocal_step (p : 0 < X) (t : X+1 ≤ Y) :
    1/Y+(1/Y)^2 ≤ 1/X := by
  have u : 0 < Y := by linarith only [p,t]
  have a : X*(Y+1) ≤ Y^2 := by
    linarith only [mul_le_mul_of_nonneg_right t u.le,t]
  field_simp
  linarith only [a]

public lemma by_count (c y : ℂ) (R : ℝ) :
    Weights c y R (fun j ↦ 1/((hits c y j R).card+1:ℝ)) := by
  refine ⟨fun _ ↦ by positivity,fun j ↦ ?_,?_,?_⟩
  · rw [div_le_one (by positivity)]
    simp
  · intro i j e
    have a := Finset.card_le_card (hit_mono c y R e)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.succ_le_succ a)
  intro i j e d v
  have a : hits c y i R ⊂ hits c y j R := by
    apply (Finset.ssubset_iff_of_subset (hit_mono c y R e.le)).mpr
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),d,v⟩,?_⟩
    intro u
    exact (Nat.not_lt.mpr e) (Finset.mem_range.mp (Finset.mem_filter.mp u).1)
  exact reciprocal_step (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (Finset.card_lt_card a))

/-- The first approach time and the number of weak visits control the
dynamical derivative at the final point. No return hypothesis is needed. -/
public theorem localized (s : NoShort c (n+1)) (a : Start c (critical n c) m R)
    (p : 0 < R) (u : R ≤ ‖critical n c‖) (v : 0 < m) :
    share m (n+1)^3 * R ≤ 2048*‖critical n c‖*‖dyn c (n+1)‖ *
      ((hits c (critical n c) n R).card+1:ℝ)^2 := by
  have z := point s a p u v (by_count c (critical n c) R)
  rw [← div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by rw [div_pow,one_pow];ring)) z

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
