module

public import MandelbrotArea.SurgeryCompanionShape
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A no-later companion contributes at least one whole copy of the chosen weight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


@[expose] public def ratio (H G : ↑components) := ((period H / period G : ℕ):ℝ)

public lemma one (l : period G ≤ period H) : 1 ≤ ratio H G := by
  unfold ratio
  exact_mod_cast Nat.div_pos l (period_pos G)

public lemma weight (n : ℕ) (H G : ↑components) :
    times n H * ratio H G ≤ (Cluster.weight n H G:ℝ) := by
  have p := period_pos G
  have k : (n%period H)/period G + (n/period H)*(period H/period G) ≤ n/period G := by
    rw [Nat.le_div_iff_mul_le p,add_mul,mul_assoc]
    apply (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _
      (Nat.div_mul_le_self _ _))).trans
    rw [mul_comm _ (period H),Nat.mod_add_div]
  unfold times ratio Cluster.weight
  exact_mod_cast (show (n/period H)*(period H/period G) ≤
    n/period G - (n%period H)/period G by omega)

public lemma pressure (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (q : G ≠ H) (l : period G ≤ period H)
    (v : dist (central G).val (central H).val * jac H ≤ A)
    (w : A ≤ dist c (central H).val * jac H) :
    Layer.term c n H G ≤ times n H * ratio H G *
      (Real.log A - Real.log (dist c (central H).val * jac H)) := by
  have j := jac_pos H
  have p := center_dist_pos s H
  have b := center_dist_pos s G
  have u := dist_pos.mpr (Cluster.central_separate q.symm)
  rw [dist_comm] at v
  have a := (mul_pos u j).trans_le v
  have y : dist (central H).val (central G).val / dist c (central G).val ≤
      A / (dist c (central H).val * jac H) := by
    rw [div_le_div_iff₀ b (mul_pos p j)]
    linarith only [mul_le_mul_of_nonneg_left (h.2 G (l.trans h.1)) a.le,
      mul_le_mul_of_nonneg_left v p.le]
  have r := Real.log_le_log (div_pos u b) y
  rw [Real.log_div a.ne' (mul_pos p j).ne'] at r
  rw [Layer.term]
  exact (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonpos_right (weight _ _ _) (sub_nonpos.mpr (Real.log_le_log a w)))

end Companion

end
end MandelbrotArea.Periods.Surgery
