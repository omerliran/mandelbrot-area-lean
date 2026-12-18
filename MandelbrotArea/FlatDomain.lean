module

public import MandelbrotArea.QuadraticLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two disks for a quadratic-like return

Use a round source of normalized radius three. The target is the image
of the squared disk by the univalent flat map. This choice makes the
degree and the properness transparent.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window

variable (W : Window)

@[expose] public def domain := ball (0:ℂ) (3*‖W.r‖)

@[expose] public def src (z : ℂ) := W.r*(3*z)
@[expose] public def dst (s z : ℂ) := W.r*W.flat s (9*z)
@[expose] public def target (s : ℂ) := W.dst s '' disk

public lemma domain_closure : closure W.domain = W.phase :=
  closure_ball _ (mul_pos (by norm_num : (0:ℝ) < 3) W.pos_r).ne'

public lemma mem_domain {z : ℂ} : W.r*z ∈ W.domain ↔ ‖z‖ < 3 := by
  rw [domain,mem_ball_zero_iff,norm_mul,mul_comm]
  exact mul_lt_mul_iff_of_pos_right W.pos_r

public lemma src_bij : DiskMap W.src W.domain := by
  have an (z : ℂ) : AnalyticAt ℂ W.src z :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have m (z : ℂ) : W.src z ∈ W.domain ↔ z ∈ disk := by
    rw [src,mem_domain,disk,mem_ball_zero_iff,norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    constructor <;> intro e <;> linarith
  refine DiskMap.of_entire an ⟨fun z ↦ (m z).mpr,?_,?_⟩
  · intro x hx y hy e
    exact mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) (mul_left_cancel₀ W.rp e)
  · intro x hx
    have e : W.src (x/W.r/3) = x := by
      unfold src
      rw [mul_div_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0),mul_div_cancel₀ _ W.rp]
    exact ⟨_,(m _).mp (e.symm ▸ hx),e⟩

public lemma factor_sq (s z : ℂ) :
    (quad (W.param s))^[W.q] (W.src z) = W.dst s (z^2) := by
  rw [src,W.orbit_eq,F,dst,mul_pow,show (3:ℂ)^2=9 by norm_num]

public lemma target_iff {s y : ℂ} :
    y ∈ W.target s ↔ ∃ u : ℂ, ‖u‖ < 9 ∧ W.r*W.flat s u = y := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨9*z,?_,rfl⟩
    rw [norm_mul,show ‖(9:ℂ)‖=9 by norm_num]
    linarith [show ‖z‖ < 1 from mem_ball_zero_iff.mp hz]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z/9,?_,by rw [dst,mul_div_cancel₀ _ (by norm_num : (9:ℂ) ≠ 0)]⟩
    rw [disk,mem_ball_zero_iff,norm_div,show ‖(9:ℂ)‖=9 by norm_num]
    linarith

public lemma return_maps (s : ℂ) :
    MapsTo ((quad (W.param s))^[W.q]) W.domain (W.target s) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := W.src_bij.bij.surjOn hz
  exact ⟨x^2,mem_ball_zero_iff.mpr (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx) (by decide)),
      (W.factor_sq s x).symm⟩

namespace Good
variable {W} {s : ℂ} (g : W.Good) (hs : ‖s‖ ≤ 3)
include g hs

public lemma flat_inj {u v : ℂ} (hu : ‖u‖ ≤ 9) (hv : ‖v‖ ≤ 9)
    (e : W.flat s u = W.flat s v) : u = v := by
  have a := g.lipschitz hs hs (by linarith : ‖u‖ ≤ 12) (by linarith : ‖v‖ ≤ 12)
  rw [show W.err (s,u)-W.err (s,v) = -(u-v) by simp only [err,e]; ring,
    norm_neg,sub_self,norm_zero] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

public theorem disk_target : DiskMap (W.dst s) (W.target s) := by
  have an (z : ℂ) : AnalyticAt ℂ (W.dst s) z :=
    analyticAt_const.mul ((W.flat_entire _).comp
      (analyticAt_const.prod (analyticAt_const.mul analyticAt_id)))
  refine DiskMap.of_entire an ⟨mapsTo_image _ _,?_,Subset.rfl⟩
  intro x hx y hy e
  have d {v : ℂ} (h : v ∈ disk) : ‖9*v‖ ≤ 9 := by
    rw [norm_mul,show ‖(9:ℂ)‖=9 by norm_num]
    linarith [show ‖v‖ < 1 from mem_ball_zero_iff.mp h]
  exact mul_left_cancel₀ (by norm_num : (9:ℂ) ≠ 0)
    (g.flat_inj hs (d hx) (d hy) (mul_left_cancel₀ W.rp e))

public lemma solve {y : ℂ} (hy : ‖y‖ ≤ 3) : ∃ u, ‖u‖ < 9 ∧ W.flat s u = y := by
  let f (u : ℂ) := y-s-W.err (s,u)
  have m (z : ℂ) (hz : ‖z-0‖ ≤ 7) : ‖f z-0‖ ≤ 7 := by
    rw [sub_zero] at hz ⊢
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_sub_le y s,g.approx s z (by linarith) (by linarith)]
  have l (z w : ℂ) (hz : ‖z-0‖ ≤ 7) (hw : ‖w-0‖ ≤ 7) :
      ‖f z-f w‖ ≤ 1/2*‖z-w‖ := by
    rw [sub_zero] at hz hw
    rw [show f z-f w = -(W.err (s,z)-W.err (s,w)) by unfold f; ring,norm_neg]
    have t := g.lipschitz hs hs (by linarith : ‖z‖ ≤ 12) (by linarith : ‖w‖ ≤ 12)
    rw [sub_self,norm_zero] at t
    linarith [norm_nonneg (z-w)]
  obtain ⟨u,hu,e⟩ := contract (by norm_num) m l
  rw [sub_zero] at hu
  simp only [f,err] at e
  exact ⟨u,by linarith,by linear_combination -e⟩

public theorem inside : W.phase ⊆ W.target s := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := W.phase_iff.mp hx
  obtain ⟨u,hu,e⟩ := g.solve hs hz
  exact W.target_iff.mpr ⟨u,hu,by rw [e]⟩

public lemma enters {x : ℂ} (hx : x ∈ W.phase)
    (f : (quad (W.param s))^[W.q] x ∈ W.target s) : x ∈ W.domain := by
  obtain ⟨z,hz,rfl⟩ := W.phase_iff.mp hx
  rw [W.orbit_eq,F] at f
  obtain ⟨u,hu,e⟩ := W.target_iff.mp f
  have d := g.flat_inj hs hu.le (by rw [norm_pow]; nlinarith [norm_nonneg z])
    (mul_left_cancel₀ W.rp e)
  rw [W.mem_domain]
  rw [d,norm_pow] at hu
  nlinarith

end Good
end Window

end
end MandelbrotArea.Periods.Renorm
