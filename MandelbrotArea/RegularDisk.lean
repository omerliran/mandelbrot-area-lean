module

public import MandelbrotArea.EnergyCauchy
public import MandelbrotArea.ReturnProfile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Control on a disk in parameter space

The sharp growth theorem uses a subdisk of the multiplier disk.
The radial bounds then apply throughout an explicit disk about each
superattracting parameter, with no loss depending on the period.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {r : ℝ} {a : ↑centers}

@[expose] public def unitScale (a : ↑centers) := ‖centerDerivative a.val (index a)‖

public lemma scale_pos (a : ↑centers) : 0 < unitScale a :=
  norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one (inverseBranch a).derivative)

public theorem subdisk (a : ↑centers) (l : r < 1)
    (h : dist z a.val * ((1+r)^2 * unitScale a) < r) :
    ∃ p : ℂ, Phase z p (index a) ∧ ‖mulAt z p (index a+1)‖ < r := by
  let b := inverseBranch a
  have s : ball (0:ℂ) r ⊆ disk := ball_subset_ball l.le
  have u : 0 < r := lt_of_le_of_lt (by have := scale_pos a; positivity) h
  have t : z ∈ ball (b.g 0) (r/(1+r)^2 * ‖deriv b.g 0‖) := by
    have d := scale_pos a
    rw [mem_ball,b.center,eq_inv_of_mul_eq_one_right b.derivative,norm_inv,← unitScale]
    field_simp
    linarith
  obtain ⟨w,m,rfl⟩ := Univalent.sharp_image b.analytic b.injective u.le l t
  obtain ⟨d,e⟩ := b.multiplier (s m)
  obtain ⟨p,v,k,u⟩ := critical_phase d
  refine ⟨p,⟨NeutralCycle.layer_graph a (s m),v,k⟩,?_⟩
  rw [u,mulAt,e]
  exact mem_ball_zero_iff.mp m

@[expose] public def width (n i : ℕ) (z : ℂ) := dyn z i / dyn z n ^ 2

namespace Phase

variable (h : Phase z p n)
include h

public lemma width_analytic (i : ℕ) : AnalyticAt ℂ (width n i) z :=
  (position analyticAt_id analyticAt_id i).2.fun_div
    ((position analyticAt_id analyticAt_id n).2.fun_pow _)
      (pow_ne_zero _ (norm_pos_iff.mp (h.derivative_pos le_rfl)))

public lemma width_bound (m : ‖mulAt z p (n+1)‖ ≤ r) (l : r < 1) :
    (∑ i ∈ Finset.range (n+1), ‖width n i z‖^2) ≤ (1/(1-r^2)^4)^2 := by
  have d := h.derivative_pos le_rfl
  have u := energy_sharp h.exact_period h.cycle
  have e : 0 ≤ energy z n := by unfold energy; positivity
  have s := (norm_nonneg _).trans m
  have f := sub_pos.mpr (pow_lt_one₀ s l (by decide : 2 ≠ 0))
  have q := pow_le_pow_left₀ (norm_nonneg _) m 2
  have t : (1-r^2)^8 ≤ (1-‖mulAt z p (n+1)‖^2)^8 := pow_le_pow_left₀ f.le (by linarith) _
  have b : (1-r^2)^8 ≤ (1-‖mulAt z p (n+1)‖^2)^4 :=
    t.trans (pow_le_pow_of_le_one (by linarith) (by exact sub_le_self _ (sq_nonneg _)) (by decide))
  simp only [width,norm_div,norm_pow,div_pow,← Finset.sum_div,Finset.sum_range_succ,← pow_mul,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold energy at e u
  rw [one_mul,add_mul]
  apply le_trans _ u
  rw [mul_comm _ ((1-r^2)^(4*2)),mul_comm (‖dyn z n‖^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (t.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) e)
      (mul_le_mul_of_nonneg_right b (sq_nonneg _))

public lemma height_local (m : ‖mulAt z p (n+1)‖ ≤ r) (l : r < 1) :
    ‖J n z‖ ≤ profile r := h.profile_bound.trans (profile_mono m l)

end Phase

end
end MandelbrotArea.Periods.ReturnJet
