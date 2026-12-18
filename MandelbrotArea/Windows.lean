module

public import MandelbrotArea.Synthesis
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalized quadratic returns

A window records actual iterates of the original quadratic family in two
affine coordinates. Its flat coordinate u stands for the square of the
initial point. A good window comes with a separation test on the original
orbit. At this stage there are no polynomial-like or area assumptions.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public structure Window where
  a : ℂ
  t : ℂ
  r : ℂ
  q : ℕ
  tp : t ≠ 0
  rp : r ≠ 0
  qp : 0 < q

namespace Window

variable (W : Window)

@[expose] public def param (s : ℂ) := W.a + W.t*s

@[expose] public def flat (s u : ℂ) :=
  (quad (W.param s))^[W.q-1] (W.r^2*u+W.param s) / W.r

@[expose] public def F (s z : ℂ) := W.flat s (z^2)

public lemma orbit_eq (s z : ℂ) :
    (quad (W.param s))^[W.q] (W.r*z) = W.r*W.F s z := by
  rw [F,flat,mul_div_cancel₀ _ W.rp]
  conv_lhs => rw [← Nat.sub_add_cancel W.qp,iterate_succ_apply]
  rw [quad,mul_pow]

public lemma orbit_blocks (s z : ℂ) (i : ℕ) :
    (quad (W.param s))^[W.q*i] (W.r*z) = W.r*(W.F s)^[i] z := by
  have h : Semiconj (fun y ↦ W.r*y) (W.F s) ((quad (W.param s))^[W.q]) :=
    fun y ↦ (W.orbit_eq s y).symm
  rw [iterate_mul]
  exact (h.iterate_right i z).symm

public lemma flat_entire (p : ℂ × ℂ) : AnalyticAt ℂ (fun x : ℂ × ℂ ↦ W.flat x.1 x.2) p := by
  have pa : AnalyticAt ℂ (fun x : ℂ × ℂ ↦ W.param x.1) p :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_fst)
  have it (n : ℕ) : AnalyticAt ℂ (fun x : ℂ × ℂ ↦
      (quad (W.param x.1))^[n] (W.r^2*x.2+W.param x.1)) p := by
    induction n with
    | zero => exact (analyticAt_const.mul analyticAt_snd).add pa
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add pa
  exact (it _).div analyticAt_const W.rp

@[expose] public def err (x : ℂ × ℂ) := W.flat x.1 x.2 - (x.1 + x.2)

public lemma err_entire (p : ℂ × ℂ) : AnalyticAt ℂ W.err p :=
  (W.flat_entire p).sub (analyticAt_fst.add analyticAt_snd)

/-- The numerical bounds are local on the chart. The avoidance
clause prevents an earlier iterate from re-entering the working disk. -/
public structure Good : Prop where
  zero : W.flat 0 0 = 0
  approx : ∀ s u : ℂ, ‖s‖ ≤ 4 → ‖u‖ ≤ 16 → ‖W.err (s,u)‖ ≤ 1/1000
  avoid : ∀ (s z : ℂ), ‖s‖ ≤ 4 → ‖z‖ ≤ 3 → ∀ i : ℕ, 0 < i → i < W.q →
    3*‖W.r‖ < ‖(quad (W.param s))^[i] (W.r*z)‖

@[expose] public def unit : Window := ⟨0,1,1,1,one_ne_zero,one_ne_zero,by decide⟩

public theorem unit_good : unit.Good := by
  constructor
  · simp [flat,param,unit]
  · intro s u hs hu
    simp [err,flat,param,unit,add_comm]
  · intro s z hs hz i hi lt
    simp only [unit] at lt
    omega

namespace Good

variable {W} (g : W.Good)
include g

public lemma value {s z : ℂ} (hs : ‖s‖ ≤ 4) (hz : ‖z‖ ≤ 4) :
    ‖W.F s z - (s+z^2)‖ ≤ 1/1000 :=
  g.approx _ _ hs (by rw [norm_pow]; nlinarith [norm_nonneg z])

public lemma lipschitz {s w u v : ℂ} (hw : ‖w‖ ≤ 3) (hs : ‖s‖ ≤ 3)
    (hv : ‖v‖ ≤ 12) (hu : ‖u‖ ≤ 12) :
    ‖W.err (w,v) - W.err (s,u)‖ ≤ (‖w-s‖ + ‖v-u‖)/500 := by
  have m := max_le_add_of_nonneg (norm_nonneg (w-s)) (norm_nonneg (v-u))
  by_cases h : 1 ≤ max ‖w-s‖ ‖v-u‖
  · exact (norm_sub_le _ _).trans (by
      linarith [g.approx w v (by linarith) (by linarith), g.approx s u (by linarith) (by linarith)])
  have inb : (w,v) ∈ ball (s,u) 1 := by
    rw [mem_ball,dist_eq_norm,Prod.norm_def]; exact lt_of_not_ge h
  have maps : MapsTo W.err (ball (s,u) 1) (closedBall (W.err (s,u)) (1/500)) := by
    rintro ⟨a,b⟩ h
    rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at h
    change ‖a-s‖ < 1 ∧ ‖b-u‖ < 1 at h
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [g.approx a b (by linarith [norm_sub_norm_le a s]) (by linarith [norm_sub_norm_le b u]),
        g.approx s u (by linarith) (by linarith)])
  have le := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun p _ ↦ (W.err_entire p).differentiableAt.differentiableWithinAt) maps inb
  rw [dist_eq_norm,div_one,dist_eq_norm,Prod.norm_def] at le
  change ‖W.err (w,v)-W.err (s,u)‖ ≤ 1/500*max ‖w-s‖ ‖v-u‖ at le
  linarith

end Good
end Window

/-- Fixed point on a closed disk, in ordinary complex norms. -/
public lemma contract {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (maps : ∀ z, ‖z-a‖ ≤ r → ‖f z-a‖ ≤ r)
    (lip : ∀ z w, ‖z-a‖ ≤ r → ‖w-a‖ ≤ r → ‖f z-f w‖ ≤ 1/2*‖z-w‖) :
    ∃ z, ‖z-a‖ ≤ r ∧ f z = z := by
  have m : MapsTo f (closedBall a r) (closedBall a r) := fun z hz ↦ by
    simpa only [mem_closedBall,dist_eq_norm] using maps z
      (by simpa only [mem_closedBall,dist_eq_norm] using hz)
  have h : ContractingWith (⟨1/2,by norm_num⟩ : NNReal) (m.restrict _ _ _) := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (f z) (f w) ≤ 1/2*dist (z:ℂ) w
    rw [dist_eq_norm,dist_eq_norm]
    exact lip _ _ (by simpa only [mem_closedBall,dist_eq_norm] using z.2)
      (by simpa only [mem_closedBall,dist_eq_norm] using w.2)
  obtain ⟨z,hz,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    m h (mem_closedBall_self hr.le) (edist_ne_top _ _)
  exact ⟨z,by simpa only [mem_closedBall,dist_eq_norm] using hz,e⟩

end
end MandelbrotArea.Periods.Renorm
