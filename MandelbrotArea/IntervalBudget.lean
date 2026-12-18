module

public import MandelbrotArea.IntervalGrowth
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
# A period-independent squared derivative estimate

The accumulated change of squared interval density bounds the
sum of squared orbit weights, including for an arbitrarily long
first return. The ratio k of collar radius to critical return
radius is left as a free parameter.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Interval

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {L R A B x y d : ℝ}

open Backward

@[expose] public def rowWeight (c z : ℂ) (j : ℕ) : ℝ :=
  ‖derivative c z j‖ / ‖stateAt c z j‖

@[expose] public def normalized (c z : ℂ) (j : ℕ) : ℝ :=
  ‖c-z‖ / 4 * rowWeight c z j

@[expose] public def margin (c : ℝ) (q : ℕ) (k : ℝ) :=
  ∀ j : ℕ, 0 < j → j < q → k * |Q c q| ≤ far c q j

variable (w : Row c q) (h : Shadow c q z)
include w h

public lemma prefix_bound (p : 0 < i) (l : i ≤ q) (b : Collar c q i A B) :
    2*∑ j ∈ Finset.range (i-1), rowWeight c z j^2 ≤
      (realWeight c z i*density A B (realMark c z i))^2 := by
  induction i,p using Nat.le_induction generalizing A B with
  | base => simp; positivity
  | succ i p ih =>
    obtain ⟨L,R,t,u⟩ := b.pull w.track p l
    have e := ih (Nat.le_of_succ_le l) t
    have a := gain u (t.contains (h.inside w p (Nat.le_of_succ_le l))) (realWeight c z i)
    have d : rowWeight c z (i-1) = realWeight c z i/|realMark c z i| := by
      rw [rowWeight,derivative,gain_state,stateAt,← h.coe p (Nat.le_of_succ_le l),
        Complex.norm_real,Real.norm_eq_abs]
      rfl
    rw [h.next p l,h.weight p l,Nat.add_sub_cancel,← Nat.sub_add_cancel p,
      Finset.sum_range_succ,Nat.sub_add_cancel p,d,mul_add]
    exact (add_le_add_left e _).trans a

omit w h in
public lemma unit (p : 0 < R) : density (-R) R 0 = 2/R := by
  simp only [density,sub_neg_eq_add,zero_add,sub_zero]
  field_simp
  ring

public theorem scaled {k : ℝ} (a : 1 < k) (b : margin c q k) :
    (k*|Q c q|)^2*(∑ j ∈ Finset.range (q-1), rowWeight c z j^2) ≤
      2*(realWeight c z q)^2 := by
  have v := abs_pos.mpr w.track.nonzero
  have e := prefix_bound w h w.pos le_rfl (w.track.symmetric a b)
  have y : 0 < k*|Q c q| := mul_pos (by linarith) v
  rw [realMark,h.ends,Complex.zero_re,unit y,mul_div_assoc',div_pow,le_div_iff₀ (by positivity)] at e
  linarith

public lemma displacement {k : ℝ} (a : 1 < k) (b : margin c q k) :
    (k-1)*realWeight c z q*‖(c:ℂ)-z‖ ≤ k*|Q c q| := by
  have u := w.track.nonzero
  have f := w.track.symmetric a b
  have v := abs_pos.mpr u
  have hz : k*Q c q = -(k*|Q c q|) ∨ k*Q c q = k*|Q c q| := by
    rcases u.lt_or_gt with e|e
    · left; rw [abs_of_neg e,mul_neg,neg_neg]
    · exact Or.inr (by rw [abs_of_pos e])
  have s := h.control w.track w.pos le_rfl f hz (Or.inl rfl : 0=0 ∨ 0=q)
  rw [realMark,h.ends,Complex.zero_re,Nat.add_zero,Nat.add_zero,
    show Q c 1 = c by simp [Q,quad]] at s
  have e := s.1 (by linarith [mul_pos (sub_pos.mpr a) (sq_pos_of_ne_zero u)] :
    0 ≤ (0-Q c q)*(Q c q-k*Q c q))
  have l : ‖(c:ℂ)-z‖ = |z.re-c| := by
    rw [norm_sub_rev,← h.value_real w,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Complex.ofReal_re]
  rw [zero_sub,abs_neg,zero_sub,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < k),
    show Q c q-k*Q c q = -((k-1)*Q c q) by ring,abs_neg,abs_mul,abs_of_pos (sub_pos.mpr a)] at e
  rw [l]
  exact (mul_le_mul_iff_left₀ v).mp (by linarith)



public theorem budget {k : ℝ} (a : 1 < k) (b : margin c q k) :
    8*(k-1)^2*(∑ j ∈ Finset.range (q-1), normalized c z j^2) ≤ 1 := by
  have o : 0 ≤ realWeight c z q := norm_nonneg _
  have p := abs_pos.mpr w.track.nonzero
  have l : 0 < k := by linarith
  have s := scaled w h a b
  have m := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (sub_pos.mpr a).le o) (norm_nonneg _)) (displacement w h a b) 2
  apply (mul_le_mul_iff_right₀ (show 0 < (k*|Q c q|)^2 by positivity)).mp
  simp only [normalized,mul_pow (‖(c:ℂ)-z‖ / 4),← Finset.mul_sum]
  linarith only [m,mul_le_mul_of_nonneg_left s (show 0 ≤ (k-1)^2 * ‖(c:ℂ)-z‖^2 from by positivity)]

public theorem uniform :
    ∑ j ∈ Finset.range (q-1), normalized c z j^2 ≤ 50/9 := by
  have t := budget w h (by norm_num : (1:ℝ) < 23/20) (fun _ ↦ w.padded)
  linarith

end Interval

end
end MandelbrotArea.Rigidity
