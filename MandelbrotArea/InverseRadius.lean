module

public import MandelbrotArea.DeepCoverage
public import MandelbrotArea.RealPullback
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coverage through a univalent inverse of a suffix

A branch over a disk centered at the origin gives source and target
charts with a prescribed target derivative. This construction does
not require any information on the little filled set.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public structure InverseRadius (c : ℂ) (n : ℕ) (R : ℝ) : Prop where
  inside : ‖critical n c‖ < R
  branch : ∃ g : ℂ → ℂ, g (critical n c) = c ∧ ∀ z ∈ ball (0:ℂ) R,
    (quad c)^[n] (g z) = z ∧ AnalyticAt ℂ g z

namespace InverseRadius
variable {c : ℂ} {n : ℕ} {R : ℝ} (h : InverseRadius c n R)
include h

public theorem charts :
    ∃ U V φ ψ, Charts c n U V φ ψ ∧ ‖deriv ψ 0‖ = R-‖critical n c‖ := by
  let d := R-‖critical n c‖
  have p : 0 < d := sub_pos.mpr h.inside
  let ψ := fun z : ℂ ↦ critical n c + (d:ℂ)*z
  have a : AnalyticOnNhd ℂ ψ disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have i : InjOn ψ disk := fun _ _ _ _ e ↦
    mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast p.ne') (add_left_cancel e)
  have v : DiskMap ψ (ψ '' disk) := DiskMap.of_bij a ⟨mapsTo_image _ _,i,surjOn_image _ _⟩
  have s : MapsTo ψ disk (ball 0 R) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    have t : d*‖z‖ < d := mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp hz)
    unfold d at t
    linarith
  obtain ⟨g,e,u⟩ := h.branch
  let f := fun z ↦ g (ψ z)-c
  have b : AnalyticOnNhd ℂ f disk := fun z hz ↦
    ((u (ψ z) (s hz)).2.comp (a _ hz)).sub analyticAt_const
  have k : InjOn f disk := by
    intro z hz w hw l
    have m : g (ψ z) = g (ψ w) := sub_left_inj.mp l
    apply i hz hw
    rw [← (u _ (s hz)).1,m,(u _ (s hw)).1]
  obtain ⟨φ,j,w,y⟩ := square_chart b k (by simp [f,ψ,e])
  refine ⟨_,_,φ,ψ,⟨j,v,w,fun z hz ↦ ?_⟩,?_⟩
  · rw [iterate_succ_apply,quad,y _ hz,show f (z^2) = _ from rfl,sub_add_cancel]
    exact (u _ (s (disk_square hz))).1
  · have t : HasDerivAt ψ d 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).const_add (critical n c)
    rw [t.deriv,Complex.norm_real,Real.norm_of_nonneg p.le]

public theorem find (l : Deep c n (R-‖critical n c‖)) (nz : critical n c ≠ 0) :
    ∃ C : ↑components, period C = n+1 ∧ dist c (central C).val ≤ Return.radius c n ∧
      score c C ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨_,_,_,_,d,e⟩ := h.charts
  exact d.deep_center (by rwa [e]) nz

end InverseRadius

namespace RealBounds.Row

variable {c k : ℝ} {q : ℕ} (r : Row c q)
include r

public lemma value : critical (q-1) (c:ℂ) = Q c q := by
  rw [← zero_start,Nat.sub_add_cancel r.pos,coe_Q]

public theorem pullback (a : 1 < k) (b : ∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i) :
    InverseRadius (c:ℂ) (q-1) (k*|Q c q|) := by
  constructor
  · rw [r.value,Complex.norm_real,Real.norm_eq_abs]
    exact lt_mul_of_one_lt_left (abs_pos.mpr (r.nonzero _ r.pos)) a
  · rw [r.value]; exact r.inverse a b

public theorem charts : ∃ U V φ ψ, Charts (c:ℂ) (q-1) U V φ ψ ∧
    ‖deriv ψ 0‖ = 3/20*|Q c q| := by
  obtain ⟨U,V,φ,ψ,h,e⟩ := (r.pullback (by norm_num : (1:ℝ) < 23/20) (fun _ ↦ r.padded)).charts
  rw [r.value,Complex.norm_real,Real.norm_eq_abs] at e
  exact ⟨U,V,φ,ψ,h,by linarith⟩

end RealBounds.Row

end
end MandelbrotArea.Periods.Renorm
