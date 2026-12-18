module

public import MandelbrotArea.ClusterComparison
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The net multiplicities of competing centers

Use the difference of the two orbit lengths to count only the
contribution that survives cancellation of the incomplete circuit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


open scoped Classical

@[expose] public def weight (n : ℕ) (H G : ↑components) :=
  n/period G - (n%period H)/period G

@[expose] public def influence (c : ℂ) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :=
  ∏ G ∈ I, (dist (central H).val (central G).val /
    dist c (central G).val)^weight n H G

public lemma cancel (c : ℂ) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :
    ‖block c n I (central H)‖ =
      influence c n H I * ‖block c (n%period H) I (central H)‖ := by
  rw [block,block,norm_prod,norm_prod,influence,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro G _
  rw [piece_norm,piece_norm,← pow_add,weight,Nat.sub_add_cancel
    (Nat.div_le_div_right (Nat.mod_le _ _))]

public theorem Fit.comparison (u : Fit c C n H I L k) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) :
    (dist c (central H).val * jac H)^(n/period H) ≤
      influence c n H (I.erase H) * C * (Real.exp 1 ^ 2)^k := by
  let i := n%period H
  let W := I.erase H
  have b := norm_pos_iff.mpr (block_off s (Finset.notMem_erase H I) i)
  have j : i < period H := Nat.mod_lt n (period_pos H)
  have d := norm_pos_iff.mpr ((before H (Dirichlet.center_in H)).weaken
    (show i ≤ period H-1 by omega)).nonzero
  have h := u.upper a s v.bounded
  have lower := u.lower a s v j
  have e : 0 ≤ influence c n H W := Finset.prod_nonneg fun _ _ ↦ by positivity
  have y := mul_le_mul_of_nonneg_left lower (show 0 ≤ influence c n H W * Real.exp 1 ^ k
    from mul_nonneg e (by positivity))
  rw [cancel] at h
  apply le_of_mul_le_mul_right _ d
  change _ ≤ influence c n H W * C * (Real.exp 1 ^ 2)^k * ‖dyn (central H) i‖
  apply h.trans
  apply le_of_eq_of_le _ (y.trans_eq (by rw [pow_right_comm]; ring))
  unfold W i
  ring

public lemma Fit.bound (u : Fit c C n H I L (n/period H)) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) (w : 0 ≤ B) (q : influence c n H (I.erase H) ≤ B^(n/period H)) :
    dist c (central H).val * jac H ≤ B * C * Real.exp 1 ^ 2 := by
  have j := Nat.div_pos u.period_le (period_pos H)
  have l := one_pos.trans_le a
  have y := pow_le_pow_right₀ a (show 1 ≤ n/period H from j)
  rw [pow_one] at y
  apply le_of_pow_le_pow_left₀ j.ne' (by positivity)
  apply (u.comparison a s v).trans
  rw [mul_pow (B*C),mul_pow B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul q y l.le (by positivity)) (by positivity)

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
