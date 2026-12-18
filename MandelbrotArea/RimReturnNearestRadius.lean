module

public import MandelbrotArea.RimReturnNearest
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
# A lower bound on the product of the inverse radius and spatial derivative
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {m x : ℝ} {g : ℂ → ℂ}

public theorem Nearest.lower (v : Nearest t q m) (w : Row c q)
    (e : t ∈ Ico c w.record.root) (s : Shadow t q z) : z.re-t ≤ m^2 := by
  have r := w.along e
  have b := pow_le_pow_left₀ (abs_nonneg _) (v.gap r).le 2
  by_contra! h
  have d := Strip.of_row w e s (b.trans h.le)
  have a : m^2+t ∈ Strip.band t z 1 := by
    rw [Strip.band,d.start_left.1,d.start_left.2]
    exact ⟨le_add_of_nonneg_left (sq_nonneg _),by linarith only [h]⟩
  have u := d.iterates one_pos (q-1) (by have := w.pos;omega) a
  rw [show 1+(q-1)=q by have := w.pos;omega] at u
  exact (v.gap r).not_ge ((v.omission r).trans (d.final_bound u))

public theorem Nearest.chart (v : Nearest t q m) (r : Track t q) :
    ∃ g, CentralInverse (t:ℂ) (q-1) m g ∧ g (Q t q) = t := by
  have a := abs_pos.mpr r.nonzero
  have b : 1 < m/|Q t q| := (one_lt_div a).mpr (v.gap r)
  obtain ⟨g,u,h⟩ := r.inverse b (fun i p l ↦ by
    rw [div_mul_cancel₀ _ a.ne']
    exact v.far p l)
  rw [div_mul_cancel₀ _ a.ne'] at h
  exact ⟨g,⟨a.trans (v.gap r),fun _ e ↦ (h _ e).2,fun _ e ↦ (h _ e).1⟩,u⟩

public lemma iterate_cast (t x : ℝ) (n : ℕ) :
    (quad (t:ℂ))^[n] (x:ℂ) = ((realMap t)^[n] x : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,realMap,quad,Complex.ofReal_add,
      Complex.ofReal_pow]

public lemma Nearest.outside (v : Nearest t q m) (r : Track t q)
    (h : CentralInverse (t:ℂ) (q-1) m g) :
    ((m^2+t:ℝ):ℂ) ∉ g '' ball 0 m := by
  rintro ⟨u,p,b⟩
  have a := h.inv _ p
  rw [b,iterate_cast] at a
  have d := mem_ball_zero_iff.mp p
  rw [← a,Complex.norm_real,Real.norm_eq_abs] at d
  exact (v.omission r).not_gt d

public theorem Nearest.product (v : Nearest t q m) (w : Row c q)
    (e : t ∈ Ico c w.record.root) (s : Shadow t q z) :
    1 ≤ 4*m*realWeight t z q := by
  have r := w.along e
  obtain ⟨g,h,a⟩ := v.chart r
  have u := s.unique (Shadow.of_inverse h a (v.gap r))
  have k : m*‖deriv g 0‖/4 ≤ dist ((m^2+t:ℝ):ℂ) (g 0) :=
    not_lt.mp fun p ↦ v.outside r h (koebe_quarter' h.ana h.inj (mem_ball.mpr p))
  have f : (z.re:ℂ) = z := s.coe one_pos w.pos
  have d : |m^2+t-z.re| ≤ m^2 := by
    have b := above_parameter w e
    rw [start s w.pos] at b
    exact abs_le.mpr ⟨by linarith only [v.lower w e s,sq_nonneg m],by linarith only [b]⟩
  rw [dist_eq_norm,← u,← f,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k
  have y := congrArg norm (h.derivative (mem_ball_self h.pos))
  rw [← u,norm_mul,norm_one,mul_comm] at y
  change ‖deriv g 0‖*realWeight t z q = 1 at y
  have p := h.pos
  have j : ‖deriv g 0‖ ≤ 4*m := by
    apply le_of_mul_le_mul_left _ p
    linarith only [k,d]
  exact y.ge.trans (mul_le_mul_of_nonneg_right j (show 0 ≤ realWeight t z q from norm_nonneg _))

end Inverse

end
end MandelbrotArea.Rigidity.Segment
