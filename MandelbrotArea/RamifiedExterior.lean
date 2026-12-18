module

public import MandelbrotArea.RamifiedHarmonic
public import MandelbrotArea.CenterInradius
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
# Pullbacks through a parameter disk meeting the exterior start away from zero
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

public lemma bounded_root (w : ‖c‖ ≤ 4) (e : (quad c)^[n] z = 0) : ‖z‖ ≤ 4 := by
  induction n generalizing z with
  | zero => change z = 0 at e; simp [e]
  | succ n ih =>
    have k := ih (z := quad c z) e
    have l := (norm_sub_le (quad c z) c).trans (add_le_add k w)
    rw [quad,add_sub_cancel_right,norm_pow] at l
    nlinarith only [l]

public theorem outside_roots (w : a ∉ M) (b : ‖a‖ ≤ 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → (quad a)^[n] z = 0 → δ ≤ ‖z‖ := by
  classical
  have e : ∃ m, 4 < ‖(quad a)^[m] 0‖ := by
    obtain ⟨i,k⟩ := ((escape_large w).eventually_gt_atTop 4).exists
    exact ⟨i+1,by rwa [zero_start]⟩
  let m := Nat.find e
  have k : 4 < ‖(quad a)^[m] 0‖ := Nat.find_spec e
  have q := ((Envelope.entire a m).continuous.norm.continuousAt).eventually (lt_mem_nhds k)
  obtain ⟨δ,p,v⟩ := Metric.mem_nhds_iff.mp q
  refine ⟨δ,p,?_⟩
  intro n z l d
  by_contra! y
  have x : 4 < ‖(quad a)^[m] z‖ := v (mem_ball_zero_iff.mpr y)
  rcases le_total n m with r|r
  · rw [← Nat.sub_add_cancel r,iterate_add_apply,d] at x
    exact Nat.find_min e (show m-n < m by omega) x
  apply x.not_ge
  apply bounded_root b (n := n-m)
  rwa [← iterate_add_apply,Nat.sub_add_cancel r]

public lemma parameter_bound (s : c ∈ M) (h : R ≤ ‖c‖) (v : a ∈ ball c R) :
    ‖a‖ ≤ 4 := by
  have u : ‖c‖ ≤ 2 := critical_bound s 0
  have t := mem_ball.mp v
  rw [dist_eq_norm] at t
  linarith only [u,norm_sub_norm_le a c,t,h]

public theorem away (s : c ∈ M) (h : R ≤ ‖c‖) (v : a ∈ ball c R) (w : a ∉ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → Regular c z n R → δ ≤ ‖z‖ := by
  obtain ⟨u,p,e⟩ := outside_roots w (parameter_bound s h v)
  let C := 1 + 2*dist c a / (R - dist c a)
  have m : dist c a < R := by rwa [mem_ball,dist_comm] at v
  have j : 0 < R - dist c a := sub_pos.mpr m
  have d : 0 ≤ C := by unfold C; positivity
  refine ⟨Real.exp (Real.log 5 - C*(Real.log 5 - Real.log u)),Real.exp_pos _,?_⟩
  rintro n z l ⟨f,t,rfl⟩
  have k (x) (y : x ∈ ball c R) : f x ≠ 0 := t.simple_root l y
  have b (x) (y : x ∈ ball c R) : ‖f x‖ < 5 :=
    (bounded_root (parameter_bound s h y) (t.ends _ y)).trans_lt (by norm_num)
  have o := lower_norm t.ana k b v
  have l' := mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log p
    (e l (t.ends _ v))) (Real.log 5)) d
  rw [← Real.log_le_log_iff (Real.exp_pos _) (norm_pos_iff.mpr
    (k _ (mem_ball_self (dist_nonneg.trans_lt m)))),Real.log_exp]
  change Real.log 5 - Real.log ‖f c‖ ≤ C*_ at o
  linarith only [o,l']

end
end MandelbrotArea.Periods.Ramified
