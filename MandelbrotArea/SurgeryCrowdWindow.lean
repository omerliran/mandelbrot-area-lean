module

public import MandelbrotArea.SurgeryCrowdWeighted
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
# A single local disk with unweighted center count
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

@[expose] public def width (C : ℝ) (n : ℕ) (H : ↑components) :=
  max 4 (Real.log (((n:ℝ)+1)^3*C) / times n H)

@[expose] public def window (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  near c n (2*(width C n H * dist c (central H).val))

public lemma width_four (C : ℝ) (n : ℕ) (H : ↑components) : 4 ≤ width C n H :=
  le_max_left _ _

public lemma width_budget (C : ℝ) (p : period H ≤ n) (a : 1 ≤ A) :
    Real.log (((n:ℝ)+1)^3*C) ≤ width C n H * (A*times n H) := by
  have q := one_pos.trans_le (times_one p)
  have k : Real.log (((n:ℝ)+1)^3*C) / times n H ≤ width C n H := le_max_right _ _
  exact ((div_le_iff₀ q).mp k).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left q.le a) (le_trans (by norm_num) (width_four _ _ _)))

public lemma Selected.geometry (h : Selected c n H) (s : c ∉ attracting)
    (k : (window c C n H).card ≤ m) :
    Geometry c n (dist c (central H).val) (width C n H) ((2*m+1)*times n H) := by
  have b : 1 ≤ 2*(m:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have y := times_one h.period_le
  have r := zero_le_one.trans y
  refine ⟨center_dist_pos s _,width_four _ _ _,one_le_mul_of_one_le_of_one_le b y,?_,
    fun G i _ z v t ↦ ?_⟩
  · apply (h.total s (window c C n H) (near_sub c n _)).trans
    have u : ((window c C n H).card:ℝ) ≤ m := by exact_mod_cast k
    exact mul_le_mul_of_nonneg_right (by linarith only [u]) r
  apply rim s v (center_dist_pos s H)
    (le_trans (by norm_num) (width_four _ _ _)) (by positivity) t
  apply (h.best G i).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact (pow_le_pow_left₀ r (le_mul_of_one_le_left r b) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (le_trans (by norm_num) (width_four _ _ _)))

public theorem Selected.contact (h : Selected c n H) (s : c ∉ attracting)
    (a : 1 ≤ C) (l : Low c C n) (k : (window c C n H).card ≤ m) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(2*m+1)) :=
  Crowd.contact s a l h.period_le
    (width_budget C h.period_le (le_add_of_nonneg_left (by positivity))) (h.geometry s k)

public theorem Selected.chart (h : Selected c n H) (s : c ∉ attracting)
    (a : 1 ≤ C) (l : Low c C n) (k : (window c C n H).card ≤ m) :
    Distortion.Chart c H (1/(4*(C*Real.exp (529*(2*m+1))))) (16*π) :=
  Crowd.chart s a l h.period_le
    (width_budget C h.period_le (le_add_of_nonneg_left (by positivity))) (h.geometry s k)

end Crowd

end
end MandelbrotArea.Periods.Surgery
