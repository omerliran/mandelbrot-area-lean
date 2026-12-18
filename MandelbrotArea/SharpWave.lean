module

public import MandelbrotArea.SharpSnap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tuning one coordinate along a curve of increasing frequencies
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

@[expose] public def freq (i : ℕ) := 2*i+1
@[expose] public def wave (i : ℕ) (t : ℝ) := t * Real.sin (t^freq i)

public lemma crest {y : ℝ} (h : 0 ≤ y) :
    ∃ a, y ≤ a ∧ a+π ≤ y+4*π ∧ Real.sin a = 1 := by
  let j := ⌈y / (2*π)⌉₊
  have u : y ≤ j * (2*π) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have l : ((j:ℝ)-1)*(2*π) < y := by
    rw [← lt_div_iff₀ (by positivity)]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  exact ⟨π/2+j*(2*π),by linarith [Real.pi_pos],by linarith [Real.pi_pos],
    by rw [Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]⟩

public lemma tune (i : ℕ) {t b : ℝ} (h : 1 ≤ t) (k : |b| ≤ t) :
    ∃ u, t ≤ u ∧ u^freq i ≤ t^freq i + 4*π ∧ wave i u = b := by
  have t0 : 0 ≤ t := by linarith
  have f : freq i ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨a,l,q,p⟩ := crest (pow_nonneg t0 (freq i))
  have e : 0 ≤ a := (pow_nonneg t0 _).trans l
  let v := a^((freq i:ℝ)⁻¹)
  let w := (a+π)^((freq i:ℝ)⁻¹)
  have v0 : 0 ≤ v := by unfold v;positivity
  have w0 : 0 ≤ w := by unfold w;positivity
  have va : v^freq i = a := Real.rpow_inv_natCast_pow e f
  have wa : w^freq i = a+π := Real.rpow_inv_natCast_pow (by positivity) f
  have tv : t ≤ v := (pow_le_pow_iff_left₀ t0 v0 f).mp (va.symm ▸ l)
  have vw : v ≤ w := (pow_le_pow_iff_left₀ v0 w0 f).mp (by rw [va,wa];linarith [Real.pi_pos])
  have j : b ∈ Icc (wave i w) (wave i v) := by
    rw [wave,wave,wa,va,Real.sin_add_pi,p]
    constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2]
  obtain ⟨u,⟨s,m⟩,d⟩ := intermediate_value_Icc' vw (f := wave i)
    (by unfold wave;fun_prop) j
  exact ⟨u,tv.trans s,(pow_le_pow_left₀ (v0.trans s) m _).trans (wa.le.trans q),d⟩

end
end MandelbrotArea.Sharp
