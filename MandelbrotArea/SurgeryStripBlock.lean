module

public import MandelbrotArea.SurgeryStripRim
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
# Controlling removed factors using only the centers in the stated disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def mass (c : ℂ) (n : ℕ) (R : ℝ) :=
  total c n R (Circuit.near c n R)

namespace Local
variable (u₀ : Local c n R A)
include u₀

public lemma own (a : 1 ≤ L) (j : i ≤ n) (m : G ∈ Circuit.near c n R)
    (v : dist (Dirichlet.g G z) c ≤ R) :
    ‖Cluster.block c i (Circuit.near c n R) (Dirichlet.g G z)‖ ≤
      Real.exp (mass c n R + 10^25*L*A) * ‖z‖^(i/period G) := by
  let I := Circuit.near c n R
  have e : dist (Dirichlet.g G z) c ≤ 1*R := by simpa using v
  have h := inside_piece u₀.outside j u₀.pos.le le_rfl e
  have k := block_bound u₀.outside j u₀.pos.le le_rfl e (I.erase G)
  have w := mul_le_mul h k (norm_nonneg _) (by positivity)
  have y : (16:ℝ)^(i/period G) ≤ Real.exp (10^25*L*A) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    change times i G * Real.log 16 ≤ _
    have b := (times_mono j G).trans (u₀.bounded _ m)
    have t := le_mul_of_one_le_left (zero_le_one.trans u₀.large) a
    linarith only [t,b,u₀.large,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)) (times_nonneg i G)]
  rw [Cluster.block,← Finset.mul_prod_erase _ _ m,norm_mul]
  refine w.trans ?_
  have M : mass c n R = Crowd.charge c n R G + total c n R (I.erase G) :=
    (Finset.add_sum_erase I _ m).symm
  rw [one_mul,one_mul,mul_pow,M,Real.exp_add,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y (by positivity)) (by positivity))
  exact le_of_eq (by ring)

public lemma raw (a : 1 ≤ L) (j : i ≤ n) (v : R ≤ L*(R-dist c x)) :
    ‖Cluster.block c i (Circuit.near c n R) x‖ ≤
      Real.exp (mass c n R + 10^25*L*A) * (((n:ℝ)+1)^3 * ‖dyn x i‖) := by
  have p := one_pos.trans_le a
  have l := one_pos.trans_le u₀.large
  have t : dist x c ≤ R := (dist_comm _ _).le.trans
    (sub_pos.mp (pos_of_mul_pos_right (u₀.pos.trans_le v) p.le)).le
  have b := block_bound u₀.outside j u₀.pos.le (show 1 ≤ (1:ℝ) from le_rfl)
    (by simpa using t : dist x c ≤ 1*R) (Circuit.near c n R)
  rw [one_mul] at b
  have f : (((i:ℝ)+1)^3 * ‖dyn x i‖) ≤ (((n:ℝ)+1)^3 * ‖dyn x i‖) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right j 1) _) (norm_nonneg _)
  by_cases e : x ∈ lemniscate 3 i
  · have h := lemniscate_sub le_rfl i e
    rw [← components_cover] at h
    obtain ⟨G,u⟩ := mem_iUnion.mp h
    rw [← Dirichlet.image] at u
    obtain ⟨z,y,rfl⟩ := u
    have q := mem_ball_zero_iff.mp y
    have g := (cubic_interior G q i).trans f
    have m : period G ≤ n := by
      by_contra! k
      have E := cubic_interior G q i
      rw [Nat.div_eq_of_lt (j.trans_lt k),pow_zero] at E
      exact E.not_gt e
    rcases le_or_gt (dist c (central G).val) R with d|d
    · exact (u₀.own a j (Circuit.mem_near.mpr ⟨m,d⟩) t).trans
        (mul_le_mul_of_nonneg_left g (by positivity))
    rw [Real.exp_add,mul_assoc]
    exact b.trans (le_mul_of_one_le_right (Real.exp_pos _).le
      ((u₀.rim_power a v q d j).trans (mul_le_mul_of_nonneg_left g (by positivity))))
  rw [Real.exp_add,mul_assoc]
  exact b.trans (le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      ((le_of_not_gt e).trans f)))

end Local

end Strip

end
end MandelbrotArea.Periods.Surgery
