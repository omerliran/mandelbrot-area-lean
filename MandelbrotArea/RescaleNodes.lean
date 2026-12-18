module

public import MandelbrotArea.RescaleTangent
public import MandelbrotArea.SurgeryBarrierInner
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Controlling the logarithmic barrier across a derivative level
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Surgery.Barrier hiding shift
open Surgery.Barrier renaming shift → moved

public lemma node_at_center (p : 0 < r) (h : Nodes Z n 0)
    (v : ∀ b, 1 < b → dist (Q b) c = r*b) :
    ‖moved Z Q c‖ ≤ (r*6)^(2^n) := by
  rw [shift_norm Z Q c p,h.count,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : Surgery.Barrier.price 1 ≤ 6 := by
    have t := unit (show (0:ℝ) ≤ 1 by norm_num)
    linarith only [sum_price (show (0:ℝ) ≤ 1 by norm_num),
      inv_nonneg.mpr (zero_le_one.trans t)]
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans (unit zero_le_one)) a _)
  apply h.minorizes _ zero_le_one
  intro b u
  refine ⟨div_nonneg dist_nonneg p.le,?_⟩
  rw [dist_comm,v b (h.large b u),mul_div_cancel_left₀ _ p.ne',mul_one]
  linarith

public lemma close_lower (p : 0 < r)
    (v : ∀ b, 1 < b → dist (Q b) c = r*b)
    (h : ∀ b ∈ Z, 1 < b) (t : dist z c ≤ r/2) :
    (r/2)^Z.length ≤ ‖moved Z Q z‖ := by
  induction Z with
  | nil => simp [moved]
  | cons b Z ih =>
    have g := h _ List.mem_cons_self
    have d := dist_triangle (Q b) z c
    rw [v b g,dist_comm (Q b) z,dist_eq_norm z (Q b)] at d
    have a : r/2 ≤ ‖z-Q b‖ := by linarith only [d,t,lt_mul_of_one_lt_right p g]
    rw [show moved (b::Z) Q z = (z-Q b)*moved Z Q z by rfl,
      norm_mul,List.length_cons,pow_succ,mul_comm _ (r/2)]
    exact mul_le_mul a (ih (fun _ i ↦ h _ (List.mem_cons_of_mem _ i)))
      (by positivity) (norm_nonneg _)

public lemma outer_lower (h : Nodes Z n 0)
    (v : ∀ b, 1 < b → dist (Q b) c = r*b)
    (k : 0 < ε) (u : ε ≤ 1) (w : ∀ b, 1 < b → ε*dist z c ≤ dist z (Q b))
    (d : 2*(2:ℝ)^n ≤ ε*2^(2^n)) (l : 0 < dist z c) :
    (dist z c/2)^(2^n) ≤ ‖moved Z Q z‖ := by
  have a := h.shift_lower v l k u w
  rw [div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ k
  linarith only [a,mul_le_mul_of_nonneg_right d (norm_nonneg (moved Z Q z))]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
