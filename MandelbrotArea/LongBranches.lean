module

public import MandelbrotArea.ExtensionEstimates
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

/-!
# A large real inverse branch at every scale

The signed return takes a real interval, containing the entire
squared critical interval, across the two endpoints ±R. That
interval lies strictly inside (−R²,R²).
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Extension

variable {j : ℕ} {t L T R : ℝ} (d : Extension t j L T R) (v : Itinerary t)
include d v

public lemma middle :
    ∃ a b : ℝ, 0 < a ∧ a < p j t ∧ p j t < b ∧ b < 31/20*p j t ∧
      a^2 ∈ Ioo L T ∧ b^2 ∈ Ioo L T ∧
      G j t (a^2) = 19/20*p j t ∧ G j t (b^2) = -(19/20*p j t) := by
  have p0 := (v j).1
  have z := d.large
  obtain ⟨x,hx,h⟩ := d.root (x := 19/20*p j t) (by linarith) (by linarith)
  obtain ⟨y,hy,k⟩ := d.root (x := -(19/20*p j t)) (by linarith) (by linarith)
  have h0 : 0 < x := d.less (d.sub start) (Ioo_subset_Icc_self hx) (by
    change G j t x < p j t
    linarith)
  have s : x < p j t^2 := d.less (Ioo_subset_Icc_self hx) (d.sub finish)
    (by linarith [p_next j t,(v (j+1)).1])
  have u : p j t^2 < y := d.less (d.sub finish) (Ioo_subset_Icc_self hy)
    (by linarith [p_next j t,(v j).2])
  have y0 := (sq_nonneg _).trans_lt u
  have f := d.root_upper v hy k
  refine ⟨√x,√y,Real.sqrt_pos.mpr h0,(Real.sqrt_lt h0.le p0.le).mpr ?_,?_,?_,?_⟩
  · exact s
  · exact (Real.lt_sqrt p0.le).mpr u
  · exact (Real.sqrt_lt y0.le (by positivity)).mpr f
  · rw [Real.sq_sqrt h0.le,Real.sq_sqrt y0.le]
    exact ⟨hx,hy,h,k⟩

public theorem extend : ∃ A B, Extension t (j+1) A B (19/20*p j t) := by
  obtain ⟨a,b,s,f,g,h,ha,hb,u,w⟩ := d.middle v
  have p0 := (v j).1
  have z := d.large
  obtain ⟨A,hA,eA⟩ := d.root (x := b) (by linarith) (by linarith)
  obtain ⟨B,hB,eB⟩ := d.root (x := a) (by linarith) (by linarith)
  have m : A < 0 := d.less (Ioo_subset_Icc_self hA) (d.sub start) (by
    change p j t < G j t A
    linarith)
  have n : 0 < B := d.less (d.sub start) (Ioo_subset_Icc_self hB) (by
    change G j t B < p j t
    linarith)
  have sub : Icc A B ⊆ Icc L T := Icc_subset_Icc hA.1.le hB.2.le
  have loc (x : ℝ) (l : x ∈ Icc A B) : G j t x ∈ Icc a b := by
    rw [← eA,← eB]
    exact ⟨d.route.anti.antitoneOn (sub l) (Ioo_subset_Icc_self hB) l.2,
      d.route.anti.antitoneOn (Ioo_subset_Icc_self hA) (sub l) l.1⟩
  have path : Route t (j+1) A B := by
    refine .next d.route sub (fun x l ↦ s.trans_le (loc x l).1) ?_
    intro x l
    obtain ⟨i,k⟩ := loc x l
    exact ⟨ha.1.le.trans (pow_le_pow_left₀ s.le i 2),
      (pow_le_pow_left₀ (s.le.trans i) k 2).trans hb.2.le⟩
  have r : G (j+1) t B = -(19/20*p j t) := by rw [G,eB,u]
  have right : p (j+1) t^2 < B := by
    by_contra! l
    have k := (v.controls (j+1)).G_anti ⟨n.le,l⟩ finish l
    linarith [p_next (j+1) t,(v (j+1)).2,(v j).2]
  have ub : B < p j t^2*(9/10) := by
    have t0 : p j t^2*(9/10) ∈ segment j t := scale_mem _ _ (by norm_num)
    exact d.less (Ioo_subset_Icc_self hB) (d.sub t0) (by linarith [v.sign j])
  exact ⟨A,B,path,m,right,by rw [G,eA,w,neg_neg],r,v.target_scale j,
    d.left_room v hA m (eA.trans_lt h),by linarith [sq_pos_of_pos p0]⟩

end Extension

namespace Itinerary

@[expose] public def targetRadius (t : ℝ) : ℕ → ℝ
  | 0 => 3*t
  | j+1 => 19/20*p j t

variable {t : ℝ} (v : Itinerary t)
include v

public theorem range (j : ℕ) : ∃ L T, Extension t j L T (targetRadius t j) := by
  induction j with
  | zero =>
    rw [targetRadius]
    have a := (v 0).1
    change 0 < t-0 at a
    have l := (v 1).1
    have r := (v 0).2
    simp only [p,G,sub_zero] at l r
    have b : 1 < t := by nlinarith
    refine ⟨t-3*t,t+3*t,.base _ _,by linarith,?_,?_,?_,?_,?_,?_⟩ <;>
      (try simp only [G,p,sub_zero]) <;> nlinarith
  | succ j ih =>
    obtain ⟨L,T,d⟩ := ih
    obtain ⟨A,B,h⟩ := d.extend v
    exact ⟨A,B,h⟩

end Itinerary

end
end MandelbrotArea.Periods.Doubling
