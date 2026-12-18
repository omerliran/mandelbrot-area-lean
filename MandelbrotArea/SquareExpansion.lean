module

public import MandelbrotArea.SquareCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An absolutely convergent expansion with separated quadratic factors
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

open PolynomialGrid
variable {α : Type} [Fintype α] {f : (α → ℕ) → ℕ} {r : ℕ} {a : ℝ}

@[expose] public def weight (i : α) := unitWeight (fun x : α → ℕ ↦ x i + 1)

public theorem summable (t : Tests f) (i : α) (h : Summable (charge (weight i) t.diff r)) :
    Summable (charge (weight (.inl i)) (diff t) (copies α r)) := by
  refine ((raw_sum (reciprocal α)).add (transport_sum h)).of_nonneg_of_le (fun _ ↦ charge_nn _) ?_
  intro u
  by_cases p : Good u
  · apply le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.mpr (volumeFactor_pos _).le)
      (envelope_pos _).le)
    rw [transport,Set.indicator_of_mem (show u ∈ {v | Good v} from p)]
    unfold weight unitWeight
    rw [natural_charge,natural_charge,envelope,
      one_div_mul_one_div]
    apply one_div_le_one_div_of_le
    · have d := size_pos (t.diff (X u))
      have b := size_pos (err u)
      positivity
    · exact_mod_cast good_denom t p i r
  · apply le_add_of_le_of_nonneg _ (transport_nn (fun _ ↦ charge_nn _) _)
    unfold weight unitWeight
    rw [natural_charge,envelope,one_div_mul_one_div]
    apply one_div_le_one_div_of_le
    · have d := volumeFactor_pos (raw u)
      have b := size_pos (err u)
      positivity
    · rw [volumeFactor]
      exact_mod_cast bad_denom t p i r

@[expose] public def series (t : Tests f) (i : α) (r : ℕ) :=
  expand (weight (.inl i)) (diff t) (copies α r)

public theorem expanded (t : Tests f) (i : α)
    (h : Summable (charge (weight i) t.diff r)) (s : HasSum (select (weight i) t.diff) a) :
    HasSum (series t i r) (a * scale (copies α r) (Fintype.card (Rows t))) :=
  expansion (show 0 < copies α r by unfold copies; omega) (summable t i h) (selected t i s)

end
end MandelbrotArea.Factors.Separated
