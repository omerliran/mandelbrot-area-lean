module

public import MandelbrotArea.SurgeryCrowdMinimum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# The complementary product at the base and at the chosen center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

@[expose] public def outside (c : ℂ) (n i : ℕ) (R : ℝ) (x : ℂ) :=
  Cluster.block c i (cutoff n \ near c n R) x * dyn c i

public lemma outside_analytic (c : ℂ) (n i : ℕ) (R : ℝ) (x : ℂ) :
    AnalyticAt ℂ (outside c n i R) x :=
  (block_analytic _ _ _ _).mul analyticAt_const

public lemma outside_base (s : c ∉ attracting) (n i : ℕ) (R : ℝ) :
    outside c n i R c = dyn c i := by rw [outside,block_base s,one_mul]

public lemma split (s : c ∉ attracting) (j : i ≤ n) (R : ℝ) (x : ℂ) :
    dyn x i = Cluster.block c i (near c n R) x * outside c n i R x := by
  rw [Distortion.whole s j x,outside,← mul_assoc,mul_comm _ (Cluster.block c i (_ \ _) x)]
  exact congrArg (fun w ↦ w * dyn c i) (Finset.prod_sdiff (near_sub c n R)).symm

public lemma outside_ratio (j : i ≤ n) (c : ℂ) (R : ℝ) (x : ℂ) :
    outside c n n R x = Circuit.outer c n i R x * outside c n i R x := by
  rw [outside,block_ratio j,tail_eq j c,Circuit.outer,outside]
  ring

namespace Geometry

variable (u : Geometry c n d L B)
include u

public lemma upper (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B) (h : dist c y = d) :
    ‖Crowd.outside c n n (2*(L*d)) y‖ ≤ Real.exp (264*B) * ‖dyn c n‖ := by
  have v := u.change s (le_refl n) a z (outside_analytic c n n (2*(L*d)))
    (split s le_rfl _) (by rw [dist_self]; exact u.positive.le) h
  rw [outside_base s] at v
  exact v l.bounded

public lemma lower (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n) (j : i ≤ n)
    (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B) (h : dist c y = d) :
    ‖dyn c n‖ ≤ C * (Real.exp (264*B) * ‖Crowd.outside c n i (2*(L*d)) y‖) := by
  by_cases b : ‖Crowd.outside c n i (2*(L*d)) y‖ ≤ C
  · have w := (dist_comm y c).trans h
    have v := u.change s j a z (outside_analytic c n i (2*(L*d))) (split s j _) w.le w b
    rw [outside_base s] at v
    exact (l i j).trans (mul_le_mul_of_nonneg_left v (zero_le_one.trans a))
  have k : 1 ≤ Real.exp (264*B) := Real.one_le_exp (mul_nonneg (by norm_num)
    (zero_le_one.trans u.large))
  exact l.bounded.trans (le_mul_of_one_le_right (zero_le_one.trans a)
    (one_le_mul_of_one_le_of_one_le k (a.trans (not_le.mp b).le)))

end Geometry

end Crowd

end
end MandelbrotArea.Periods.Surgery
