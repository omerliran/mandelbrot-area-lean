module

public import MandelbrotArea.SurgeryCircuitOutside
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
# Uniform comparison at an inner point from scalar control on a gap circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

public lemma Gap.maximum (g : Gap c n r) (s : c ∉ attracting) (j : i ≤ n)
    (b : 1 ≤ B) (d : ∀ x ∈ Metric.sphere c (2*r), ‖dyn x n‖ ≤ B)
    (w : x ∈ ball c (2*r)) : ‖outer c n i r x‖ < 2*B * fee n := by
  have p := g.positive
  have h : 0 < 2*r := by positivity
  have a : AnalyticOnNhd ℂ (outer c n i r) (closure (ball c (2*r))) :=
    fun _ _ ↦ outer_analytic _ _ _ _ _
  have y : 0 < B := one_pos.trans_le b
  have f : 0 < fee n := by unfold fee; positivity
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (show B < 2*B by linarith only [y]) f)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    a.differentiableOn.diffContOnCl _ (subset_closure w)
  rw [frontier_ball _ h.ne']
  intro z m
  exact (g.sphere s j m).trans (tail_bound s j b (d z m) (g.space m))

@[expose] public def budget (n : ℕ) (B : ℝ) :=
  Real.log (2*B) + 170*Real.sqrt (n+1)

public lemma budget_upper (n : ℕ) (b : 1 ≤ B) :
    Real.log (2*B * fee n) ≤ budget n B := by
  have e : 0 < B := one_pos.trans_le b
  have f : 0 < fee n := by unfold fee; positivity
  rw [Real.log_mul (by positivity) f.ne',budget]
  exact add_le_add_right (fee_upper n) _

public lemma Gap.compare (g : Gap c n r) (s : c ∉ attracting) (j : i ≤ n)
    (b : 1 ≤ B) (d : ∀ x ∈ Metric.sphere c (2*r), ‖dyn x n‖ ≤ B)
    (a : 1 ≤ C) (l : Low c C n) (h : dist c y ≤ r)
    (k : 0 ≤ L) (e : dist c y * budget n B ≤ L * r) :
    ‖outer c n i r y‖ ≤ C * Real.exp L := by
  have p := g.positive
  have z : 0 < 2*r := by positivity
  let t := dist c y / (2*r)
  have m : t * (2*r) = dist c y := div_mul_cancel₀ _ z.ne'
  have u : 0 ≤ t := div_nonneg dist_nonneg z.le
  have v : t < 1 := (div_lt_one z).mpr (by linarith only [h,p])
  have o : y ∈ closedBall c (t*(2*r)) := by rw [m,mem_closedBall,dist_comm]
  have y₀ : y ∈ ball c (2*r) := by
    rw [mem_ball,dist_comm]
    linarith only [h,p]
  have w := Terminal.harnack z u v (fun x _ ↦ outer_analytic c n i r x)
    (fun _ h ↦ g.nonzero s j h) (fun _ h ↦ g.maximum s j b d h) o
  have y₁ := g.nonzero s j y₀
  have c₀ := dyn_before_return (a:=c) (n:=i) (fun u _ ↦ Distortion.noncentral s u)
  have d₀ : ‖outer c n i r c‖ ≤ C := by
    rw [outer_base s]
    have v := l _ j
    rw [tail_eq j c,norm_mul,mul_comm] at v
    exact le_of_mul_le_mul_right v (norm_pos_iff.mpr c₀)
  have d₁ := Real.log_le_log
    (norm_pos_iff.mpr (g.nonzero s j (mem_ball_self z))) d₀
  have b₀ : 2*t*Real.log (2*B * fee n) ≤ L := by
    apply (mul_le_mul_of_nonneg_left (budget_upper n b) (by positivity : 0 ≤ 2*t)).trans
    apply le_of_mul_le_mul_right _ p
    rw [← m] at e
    linarith only [e]
  have e₀ := mul_le_mul_of_nonneg_left d₁ (sub_nonneg.mpr v.le)
  have x₀ := one_pos.trans_le a
  rw [← Real.log_le_log_iff (norm_pos_iff.mpr y₁) (by positivity),
    Real.log_mul x₀.ne' (Real.exp_pos _).ne',Real.log_exp]
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
  linarith only [w,b₀,e₀,mul_nonneg u (Real.log_nonneg a),mul_nonneg u k]

end Circuit

end
end MandelbrotArea.Periods.Surgery
