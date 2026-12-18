module

public import MandelbrotArea.DyadicRestrictions
public import MandelbrotArea.CompactContraction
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
# A lens for the inverse of a period-doubling return

Reflect the plane so the critical value is positive. The right-hand
inverse sends the next target into a round disk strictly on the right.
Cutting the target by a slightly larger disk tangent at zero gives a
domain mapped compactly into itself.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm Itinerary

@[expose] public def inverseStep (t : ℝ) (j : ℕ) := rightRoot ∘ back t j

/-- Uniform enclosures for one of the two inverse branches. -/
public structure Enclosure (t : ℝ) (j : ℕ) (a b B : ℝ) : Prop where
  pos : 0 < a
  small : a < p j t
  large : p j t < b
  strict : b < B
  outer : B < targetRadius t j
  branch : ∀ z ∈ ball (0:ℂ) (targetRadius t (j+1)),
    inverseStep t j z ∈ round a b ∧
    (inverseStep t j z)^2 = back t j z ∧ AnalyticAt ℂ (inverseStep t j) z
  inner : ∃ r < targetRadius t (j+1), ∀ z ∈ round 0 B,
    ‖back t j z‖ ≤ r^2 ∧ 0 ≤ r

variable {t L T a b B : ℝ} {j : ℕ}

namespace Itinerary

variable (v : Itinerary t)
include v

private lemma tighten (d : Extension t j L T (targetRadius t j))
    (lo : p j t < B) (hi : B < 31/20*p j t) :
    ∃ r < targetRadius t (j+1), ∀ z ∈ round 0 B, ‖back t j z‖ ≤ r^2 ∧ 0 ≤ r := by
  have z := (v j).1
  have w := d.large
  obtain ⟨x,hx,ex⟩ := d.root (x := B) (by linarith) (by linarith)
  obtain ⟨y,hy,ey⟩ := d.root (x := 0) (by linarith) (by linarith)
  have l : x < 0 := d.less (Ioo_subset_Icc_self hx) (d.sub start) (by
    change p j t < G j t x; linarith)
  have k : 0 < y := d.less (d.sub start) (Ioo_subset_Icc_self hy) (by
    change G j t y < p j t; linarith)
  have u : y < p j t^2*(9/10) := d.less (Ioo_subset_Icc_self hy)
    (d.sub (scale_mem _ _ (by norm_num))) (by linarith [v.sign j])
  have i := d.left_room v hx l (ex.trans_lt hi)
  have m : 0 ≤ max (-x) y := k.le.trans (le_max_right _ _)
  refine ⟨√(max (-x) y),?_,fun q hq ↦ ?_⟩
  · rw [targetRadius,Real.sqrt_lt m (by positivity)]
    exact max_lt (by linarith) (by linarith [sq_pos_of_pos z])
  · have e := d.route.inverse (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      (l.trans k)
    rw [ey,ex] at e
    rw [Real.sq_sqrt m]
    exact ⟨(round_bound (e q hq).1).le,Real.sqrt_nonneg _⟩

public theorem enclosure (j : ℕ) : ∃ a b B, Enclosure t j a b B := by
  obtain ⟨L,T,d⟩ := v.range j
  obtain ⟨a,b,s,f,g,h,ha,hb,u,w⟩ := d.middle v
  have l := f.trans g
  obtain ⟨B,lo,hi⟩ := exists_between h
  refine ⟨a,b,B,s,f,g,lo,by linarith [d.large],?_,v.tighten d (g.trans lo) hi⟩
  intro z hz
  have e := d.route.inverse (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
    (pow_lt_pow_left₀ l s.le (by decide))
  rw [u,w,round_center] at e
  obtain ⟨k,_,m⟩ := e z hz
  obtain ⟨r,p,q⟩ := root_map s l k
  exact ⟨r,p,q.comp m⟩

end Itinerary

namespace Enclosure

@[expose] public def lens (t : ℝ) (j : ℕ) (B : ℝ) :=
  ball (0:ℂ) (Itinerary.targetRadius t (j+1)) ∩ round 0 B

variable (e : Enclosure t j a b B)
include e

public lemma width : a < b := e.small.trans e.large

private lemma collar :
    closedBall (↑((a+b)/2:ℝ) : ℂ) ((b-a)/2) ⊆ round 0 B := by
  intro z hz
  apply mem_ball.mpr
  refine lt_of_le_of_lt (dist_triangle _ (↑((a+b)/2:ℝ) : ℂ) _) ?_
  rw [dist_eq_norm (↑((a+b)/2:ℝ) : ℂ),← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  have u : |(a+b)/2-(0+B)/2| < (B-0)/2 - (b-a)/2 :=
    abs_lt.mpr ⟨by linarith [e.pos],by linarith [e.strict]⟩
  linarith [mem_closedBall.mp hz]

public lemma larger : round a b ⊆ round 0 B := ball_subset_closedBall.trans e.collar

public lemma outer_disk : round a b ⊆ ball 0 (Itinerary.targetRadius t j) := by
  intro z hz
  exact mem_ball_zero_iff.mpr ((round_bound hz).trans (max_lt
    (by linarith [e.pos,e.width,e.strict,e.outer]) (e.strict.trans e.outer)))

public theorem inside : ∃ K, Inside (lens t j B) K (inverseStep t j)
    (Itinerary.targetRadius t (j+1)) := by
  obtain ⟨r,hr,s⟩ := e.inner
  let K := closedBall (0:ℂ) r ∩ closedBall (↑((a+b)/2:ℝ) : ℂ) ((b-a)/2)
  refine ⟨K,?_,inter_subset_left,isOpen_ball.inter isOpen_ball,
    (convex_closedBall _ _).inter (convex_closedBall _ _),
    (isCompact_closedBall _ _).inter_right isClosed_closedBall,?_,?_,?_⟩
  · rw [Itinerary.targetRadius]
    linarith [e.pos,e.small]
  · exact inter_subset_inter (closedBall_subset_ball hr) e.collar
  · exact fun _ hz ↦ (e.branch _ hz.1).2.2.differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨k,p,_⟩ := e.branch z hz.1
    refine ⟨mem_closedBall_zero_iff.mpr ?_,ball_subset_closedBall k⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (s z hz.2).2,← norm_pow,p]
    exact (s z hz.2).1

end Enclosure

end
end MandelbrotArea.Periods.Doubling
