module

public import MandelbrotArea.RimReturnEnergy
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
# Curvature bounds from weighted absolute moments
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

private lemma algebra {d g u s m w x : ℝ} (p : 0 < |d|) (a : 0 ≤ g)
    (b : d^2*g ≤ 128) (y : 0 < u) (k : 0 ≤ K)
    (l : |s| ≤ K*|d|^2*u) (v : |w| ≤ m) (r : |x| ≤ 20*|d| * m)
    (z : m ≤ K*|d|^3*u^2) :
    |4*s*u - 8*g*s^2 - w/d - 4*g*x| ≤
      (10245*K + 1024*K^2)*d^2*u^2 := by
  rw [← sq_abs d] at b ⊢
  have f : |w| / |d| ≤ K*|d|^2*u^2 := by
    rw [div_le_iff₀ p]
    linarith only [v,z]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) l 2) a
  have e := mul_le_mul_of_nonneg_left (r.trans
    (mul_le_mul_of_nonneg_left z (by positivity))) a
  refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
  refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
  simp only [abs_mul,abs_div,abs_of_pos y,abs_of_nonneg a,abs_pow,
    abs_of_pos (show (0:ℝ)<4 by norm_num),abs_of_pos (show (0:ℝ)<8 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right l y.le,h,f,e,
    mul_le_mul_of_nonneg_right b (show 0 ≤ K^2*|d|^2*u^2 by positivity),
    mul_le_mul_of_nonneg_right b (show 0 ≤ K*|d|^2*u^2 by positivity)]

public theorem moment_bounds (s : Shadow t q z) (p : i < q) (y : 0 < H q i t)
    (e : energy q i t ≤ K*|D q i t|^3*H q i t^2) :
    |S q i t| ≤ K*|D q i t|^2*H q i t ∧
      normMoment q i t ≤ K*|D q i t|^3*H q i t^2 := by
  have d : 0 < |D q i t| := abs_pos.mpr (D_ne s p)
  have m : 0 ≤ normMoment q i t := (abs_nonneg _).trans (abs_weighted q i t)
  have a := mul_le_mul_of_nonneg_left (abs_mass s p) (mul_nonneg d.le y.le)
  rw [energy] at e
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos d y)
    linarith only [a,e,m]
  linarith only [e,a,mul_nonneg (mul_nonneg d.le y.le) (abs_nonneg (S q i t))]

public theorem curvature_bound (w : Row c q) (p : 1 < q) (a : t ∈ Icc c w.record.root)
    (k : 0 ≤ K) (y : 0 < H q (q-1) t)
    (e : energy q (q-1) t ≤ K*|D q (q-1) t|^3*H q (q-1) t^2) :
    |E q (q-1) t| ≤ (10245*K+1024*K^2)*D q (q-1) t^2*H q (q-1) t^2 := by
  obtain ⟨z,s⟩ := (along w a).exists
  obtain ⟨R,g,h⟩ := protected_chart w p a s
  have r : q-1 < q := by omega
  have d := h.weight_pos w.pos
  have b := bound w a
  rw [P] at b
  have u := moment_bounds s r y e
  rw [curvature s r]
  exact algebra d (nonneg_of_mul_nonneg_right b.1 (sq_pos_of_ne_zero (D_ne s r)))
    b.2 y k u.1 (abs_weighted _ _ _) (h.abs_correction r) u.2

end Inverse

end
end MandelbrotArea.Rigidity.Segment
