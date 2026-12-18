module

public import MandelbrotArea.LocalCubicReturn
public import MandelbrotArea.SurgeryMarginFloor
public import MandelbrotArea.CutoffStrip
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
# A single periodic rate on a parameter disk without short centers
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery

variable {H : ↑components}

public lemma chart (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ < 1) (j : period H ≤ n)
    (r : 10^24*d ≤ A*(n*(d-dist c (Dirichlet.g H z)))) :
    Real.exp (-A) ^ period H ≤ ‖z‖ := by
  have u : 0 < ‖z‖ := by
    by_contra! b
    have e := norm_eq_zero.mp (le_antisymm b (norm_nonneg _))
    rw [e,show Dirichlet.g H 0 = (central H).val from (inverseBranch _).center] at l
    exact l.not_ge (Threshold.away h j)
  have a := Margin.logarithm s h l v j
  have p : 0 < (n:ℝ) := by exact_mod_cast (period_pos H).trans_le j
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le u]
  apply le_of_mul_le_mul_left _ (mul_pos p (sub_pos.mpr l))
  linarith only [a,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (period H))]

public lemma common (a : Attracts x y q) (b : Attracts x z i)
    (p : 0 < θ) (e : θ^i ≤ ‖mulAt x z i‖) :
    θ^q ≤ ‖mulAt x y q‖ := by
  apply (pow_le_pow_iff_left₀ (pow_pos p _).le (norm_nonneg _) b.pos.ne').mp
  rw [← pow_mul,mul_comm,pow_mul,mulAt,← norm_pow,Grid.common_multiplier a b,norm_pow]
  exact pow_le_pow_left₀ (pow_pos p _).le e _

public theorem parameter (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c x < d) (p : 0 ≤ A) (r : 10^24*d ≤ A*(n*(d-dist c x))) :
    Safe x n (Real.exp (-A)) := by
  have u := Real.exp_pos (-A)
  have b := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p)
  refine ⟨u,b,?_⟩
  intro q t y f
  rcases le_or_gt 1 ‖mulAt x y q‖ with w|w
  · exact (pow_le_one₀ u.le b).trans w
  have a : x ∈ test q := ⟨y,(state _ _ _).1.trans f,w⟩
  have m : x ∈ attracting := mem_iUnion.mpr ⟨q,a⟩
  rw [← components_cover] at m
  obtain ⟨H,j⟩ := mem_iUnion.mp m
  obtain ⟨v,k⟩ := (test_of_layer (period_spec H j) _).mp a
  have g : Attracts x y q := ⟨v,f,_,(state _ _ _).2,w⟩
  rw [← Dirichlet.image] at j
  obtain ⟨z,o,rfl⟩ := j
  have z₀ := chart s h l (mem_ball_zero_iff.mp o) ((Nat.le_of_dvd v k).trans t) r
  have y₀ := (inverseBranch (central H)).multiplier o
  have e : index (central H)+1 = period H := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _)]
  rw [e] at y₀
  exact common g y₀.1 u (by rwa [mulAt,Dirichlet.g,y₀.2])

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
