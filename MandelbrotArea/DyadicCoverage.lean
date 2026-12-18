module

public import MandelbrotArea.ReturnReflection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Ray.Multibrot.Basic

/-!
# Coverage using only the signed dyadic itinerary

Each finite history ending with two positive terms produces an
exact-period center. At an infinite history the centers converge
and their normalized squared distances are uniformly bounded.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open MeasureTheory
variable {t a : ℝ} {j : ℕ}

public lemma History.min_speed (v : History j t) : (14/25:ℝ)^j ≤ H j t := by
  induction j with
  | zero => simp [H,h]
  | succ j ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (v.mono (Nat.le_succ j))) (by norm_num)).trans
      (v.previous.1.forward v.previous.2.nn)

public lemma History.height (v : History j t) : p j t ≤ (42/100)^j * t := by
  induction j with
  | zero => simp [p,G]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact v.previous.2.bound.trans (mul_le_mul_of_nonneg_left
      (ih (v.mono (Nat.le_succ j))) (by norm_num))

public lemma Branch.length (d : Branch j a t) :
    t-a ≤ (3/4)^j * (Real.exp 4000*t) := by
  have r := d.history _ (right_mem_Icc.mpr d.lt.le)
  have l := d.history _ (left_mem_Icc.mpr d.lt.le)
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (14/25:ℝ)^j by positivity)).mp
  refine (mul_le_mul_of_nonneg_left l.min_speed (sub_nonneg.mpr d.lt.le)).trans
    (d.distance.trans ((mul_le_mul_of_nonneg_left r.height (Real.exp_nonneg _)).trans_eq ?_))
  rw [mul_right_comm ((3/4:ℝ)^j),← mul_pow,show (3/4:ℝ)*(14/25)=42/100 by norm_num]
  ring

public theorem Branch.component (d : Branch j a t) (r : Ratio j t) :
    ∃ C : ↑components, period C = 2^j ∧ (central C).val = -(a:ℂ) ∧
      score (-(t:ℂ)) C ≤ (4*Real.exp 4000)^2 := by
  have v := d.history _ (left_mem_Icc.mpr d.lt.le)
  obtain ⟨C,b,k,l⟩ := Return.component ((critical_zero j a).mpr d.root)
    (period_minimal v d.root)
  refine ⟨C,b.trans (time_succ _),k,?_⟩
  rw [score,k,l,center_norm v,dist_neg_neg,dist_eq_norm,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr d.lt)]
  have := d.H_pos
  have := v.slope
  exact pow_le_pow_left₀ (by have := sub_pos.mpr d.lt; positivity) (d.combined r) _

namespace Itinerary
variable (d : Itinerary t)
include d

public theorem components_at (j : ℕ) :
    ∃ C : ↑components, period C = 2^j ∧ score (-(t:ℂ)) C ≤ (4*Real.exp 4000)^2 ∧
      dist (central C).val (-(t:ℂ)) ≤ (3/4)^j * (Real.exp 4000*t) := by
  obtain ⟨a,u⟩ := (d.history j).branch (d j).1
  obtain ⟨C,k,e,b⟩ := u.component ⟨(d (j+1)).1.le,(d j).2⟩
  refine ⟨C,k,b,?_⟩
  rw [e,dist_comm,dist_neg_neg,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr u.lt)]
  exact u.length

public theorem coverage : (-(t:ℂ)) ∈ exceptional ∧ Ample (-(t:ℂ)) := by
  choose C pc s l using d.components_at
  have pow : StrictMono (fun j : ℕ ↦ (2:ℕ)^j) := pow_right_strictMono₀ (by decide)
  have inj : Injective C := fun i j h ↦
    pow.injective ((pc i).symm.trans ((congrArg period h).trans (pc j)))
  have lim : Tendsto (fun j ↦ (central (C j)).val) atTop (𝓝 (-(t:ℂ))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (Real.exp 4000*t)
    rw [zero_mul] at z
    exact squeeze_zero (fun _ ↦ dist_nonneg) l z
  have b (j : ℕ) : (central (C j)).val ∈ (C j).val := by
    have e := center_mem (central (C j))
    rwa [central_spec] at e
  refine ⟨⟨?_,?_⟩,ample_of_scores C inj (by positivity : 0 < (4*Real.exp 4000)^2)
    (fun j ↦ (s j).trans (le_mul_of_one_le_right (sq_nonneg _) (by simp)))⟩
  · have cl : IsClosed M := by rw [M_eq_multibrot]; exact isCompact_multibrot.isClosed
    exact cl.mem_of_tendsto lim (Eventually.of_forall fun j ↦ component_sub (C j) (b j))
  intro a
  obtain ⟨q,hq⟩ := mem_iUnion.mp a
  obtain ⟨j,k,m⟩ := ((pow.tendsto_atTop.eventually (eventually_gt_atTop q)).and
    (lim.eventually ((isOpen_test q).eventually_mem hq))).exists
  have z := period_spec (C j) (b j)
  rw [pc] at z
  exact (mem_layer.mp z).2 _ k m

end Itinerary

end
end MandelbrotArea.Periods.Doubling
