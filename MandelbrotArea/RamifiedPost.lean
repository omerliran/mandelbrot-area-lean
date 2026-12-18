module

public import MandelbrotArea.RamifiedRival
public import MandelbrotArea.PhysicalGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A disk avoiding critical values controls any flight to its center
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

open Expansion

public lemma offset_sq (c z : ℂ) : dist c (quad c z) = ‖z‖^2 := by
  rw [dist_comm,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]

public lemma first_weight (c z : ℂ) (i : ℕ) :
    ‖mulAt c z (i+1)‖ = ‖mulAt c (quad c z) i‖ * (2*‖z‖) := by
  rw [NeutralCycle.weight_add c z i 1,mulAt_step c z 0]
  change ‖mulAt c (quad c z) i * (2*z*1)‖ = _
  rw [mul_one,norm_mul,norm_mul,Complex.norm_two]

public lemma outside_image (h : Pullback c w i R g) (d : y ∉ g '' disk) :
    R ≤ 4 * ‖mulAt c (g 0) i‖ * dist y (g 0) := by
  have t : ‖deriv g 0‖/4 ≤ dist y (g 0) := le_of_not_gt (fun b ↦
    d (koebe_quarter h.ana h.inj (mem_ball.mpr b)))
  linarith only [h.slope Charts.center_mem,mul_le_mul_of_nonneg_left t
    (norm_nonneg (mulAt c (g 0) i))]

public lemma avoid_post (w' : 0 < ‖w‖) (e : (quad c)^[b] z = w)
    (m : ∀ i < b, ‖w‖ ≤ dist (critical i c) w) :
    ‖w‖ ≤ 2 * ‖mulAt c z b‖ * ‖z‖ := by
  cases b with
  | zero =>
    change z = w at e
    rw [e,show mulAt c w 0 = 1 from rfl,norm_one]
    linarith only [w']
  | succ b =>
    rw [iterate_succ_apply] at e
    obtain ⟨g,h,k⟩ := land w' e (fun i l ↦ m i (by omega))
    have j : c ∉ g '' disk := by
      rintro ⟨u,l,rfl⟩
      have t := m b (Nat.lt_succ_self _)
      rw [critical_eq,h.solves u l,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg w'.le] at t
      exact t.not_gt (mul_lt_of_lt_one_right w' (mem_ball_zero_iff.mp l))
    have t := outside_image h j
    rw [k,offset_sq] at t
    rw [first_weight]
    linarith only [t]

public lemma repeats (e : critical q c = 0) (i : ℕ) :
    ∃ j ≤ q, critical i c = critical j c := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i q with l|l
    · exact ⟨i,l,rfl⟩
    obtain ⟨j,k,d⟩ := ih (i-(q+1)) (by omega)
    refine ⟨j,k,Eq.trans ?_ d⟩
    conv_lhs => rw [show i = q+1+(i-(q+1)) by omega,← stage]
    rw [show critical (q+1) c = c by simp [critical,e],critical_eq]

public theorem peer_bound (e : critical q c = 0) (u : ∀ i < q, 2*‖w‖ ≤ ‖critical i c‖)
    (d : 0 < ‖w‖) (m : (quad c)^[b] z = w) (k : ‖z‖ ≤ B*‖w‖) :
    1 ≤ 2 * ‖mulAt c z b‖ * B := by
  have j : ∀ i < b, ‖w‖ ≤ dist (critical i c) w := by
    intro i _
    obtain ⟨n,a,o⟩ := repeats e i
    rw [o]
    rcases a.eq_or_lt with rfl|t
    · rw [e,dist_zero_left]
    linarith only [u _ t,dist_triangle (critical n c) w 0,dist_zero_right (critical n c),
      dist_zero_right w]
  apply le_of_mul_le_mul_right _ d
  rw [one_mul,mul_assoc]
  exact (avoid_post d m j).trans (mul_le_mul_of_nonneg_left k (by positivity))

end
end MandelbrotArea.Periods.Ramified
