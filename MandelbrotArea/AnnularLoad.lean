module

public import MandelbrotArea.AnnularGrowth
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
# Uniform transversality implies the intrinsic error test

The time-varying sum telescopes once the terms are compared with
the increase of the scale at consecutive iterates.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


open BlockData
namespace Annulus

variable {W : Window} {s : ℂ} {i m : ℕ} (r : Annulus W s m)
include r

private lemma telescoping (p : i < m) :
    let L := P (W.param s) W.q m
    L i ^ 2 / L (i+1) ≤ L (i+1) - L i := by
  let L := P (W.param s) W.q m
  have a : 42/25 * L i ≤ L (i+1) := by
    unfold L P
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (r.H_growth p) (sq_nonneg _)
  have b : 0 < L (i+1) := r.P_pos p
  have c : 0 < L i := r.P_pos p.le
  apply (div_le_iff₀ b).mpr
  have v := mul_le_mul (show 17/25*L i ≤ L (i+1)-L i by linarith) a
    (by positivity) (by linarith)
  linarith [sq_nonneg (L i)]

public theorem budget :
    load (P (W.param s) W.q m) (amount (W.param s) W.q m) m ≤ 1/100000000 := by
  let L := P (W.param s) W.q m
  let d := amount (W.param s) W.q m
  have p : 0 < L 0 := r.P_pos (Nat.zero_le m)
  have a : d 0 ^ 2 / L 0 ≤ 1050^2 * L 0 := by
    apply (r.charge (Nat.zero_le m) (Nat.zero_le m)).trans_eq
    change 1050^2 * (L 0^2 / L 0) = _
    rw [sq (L 0),mul_div_cancel_right₀ _ p.ne']
  have k : (∑ i ∈ Finset.range m, d i ^ 2 / L (i+1)) ≤ 1050^2 * (L m-L 0) := by
    rw [← Finset.sum_range_sub L m,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have t := Finset.mem_range.mp hi
    exact (r.charge t.le t).trans (mul_le_mul_of_nonneg_left (r.telescoping t) (by norm_num))
  have v : 1050^2 * L m ≤ 1/100000000 := by
    have z : 0 < H (W.param s) W.q m := by linarith [r.H_end]
    rw [show L m = 1 / H (W.param s) W.q m by unfold L P; field_simp,
      ← mul_div_assoc,div_le_iff₀ z]
    linarith [r.H_end]
  exact (add_le_add a k).trans (by linarith)

public theorem check (u : ∀ i < m, ‖mark (W.param s) W.q (i+1)‖ ≤ 5/2)
    (t : ‖mark (W.param s) (W.q*(m+1)) 1‖ ≤ 5/2) :
    Check (W.param s) W.q m := by
  refine ⟨⟨r.positive,u,t,fun i h ↦ zero_lt_one.trans_le (r.H_one h),?_⟩,r.J_simple,r.budget⟩
  intro i h
  rw [Window.position]
  have a := mul_le_mul (r.good.V0 r.inside).1 (r.range i h).1 (by norm_num) (norm_nonneg _)
  exact le_trans (by norm_num) (mul_le_mul a r.H_end (by norm_num) (by positivity))

end Annulus

/-- A test on the magnitudes of the original critical orbit alone. -/
public structure Band (c : ℂ) (q m : ℕ) : Prop where
  length : 64 ≤ m
  positions : ∀ i < m, 17/20 ≤ ‖mark c q (i+1)‖ ∧ ‖mark c q (i+1)‖ ≤ 5/2

namespace Band

variable {W : Window} {s c : ℂ} {m : ℕ}

public lemma annulus (b : Band (W.param s) W.q m) (g : W.Good) (a : ‖s‖ ≤ 3) :
    Annulus W s m := by
  refine ⟨g,a,b.length,fun i h ↦ ?_⟩
  have l := b.positions i h
  rw [Window.position] at l
  have v : ‖W.V s 0‖ ≤ 501/500 := by
    have t := norm_sub_norm_le (W.alpha s 0) 1
    rw [norm_one] at t
    change ‖W.alpha s 0‖ ≤ _
    linarith [g.alpha_close a]
  constructor <;> nlinarith [l.1,l.2,(g.V0 a).1,norm_nonneg (W.Z s i)]

public lemma check (b : Band c W.q m) (g : W.Good) (a : c ∈ W.box)
    (k : ‖mark c (W.q*(m+1)) 1‖ ≤ 5/2) : Check c W.q m := by
  obtain ⟨s,h,rfl⟩ := a
  exact (b.annulus g (mem_closedBall_zero_iff.mp h)).check (fun i t ↦ (b.positions _ t).2) k

end Band

end
end MandelbrotArea.Periods.Renorm
