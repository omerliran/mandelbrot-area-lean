module

public import MandelbrotArea.LongBranches
public import MandelbrotArea.InfiniteReturns
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Disks with real diameter

The positive square root takes the disk of diameter [a²,b²]
into the disk of diameter [a,b]. Its analytic branch is obtained
by inverting squaring on the open right half-plane.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def round (a b : ℝ) : Set ℂ :=
  ball (((a+b)/2:ℝ):ℂ) ((b-a)/2)

variable {a b c : ℝ} {z w : ℂ}

public lemma round_iff (l : a < b) :
    z ∈ round a b ↔ z.re^2 + z.im^2 - (a+b)*z.re + a*b < 0 := by
  have p : 0 < (b-a)/2 := by linarith
  rw [round,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) p.le,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  constructor <;> intro e <;> linarith

public lemma round_real : (c:ℂ) ∈ round a b ↔ a < c ∧ c < b := by
  rw [round,mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_lt]
  constructor <;> intro e <;> constructor <;> linarith [e.1,e.2]

public lemma round_center (r : ℝ) : round (-r) r = ball 0 r := by
  rw [round,neg_add_cancel,zero_div,Complex.ofReal_zero,show (r - -r)/2 = r by ring]

public lemma round_re (h : z ∈ round a b) : a < z.re ∧ z.re < b := by
  rw [round,mem_ball,dist_eq_norm] at h
  have d := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at d
  constructor <;> linarith [d.1,d.2]

public lemma round_bound (h : z ∈ round a b) : ‖z‖ < max (-a) b := by
  rw [round,mem_ball,dist_eq_norm] at h
  have e := (norm_sub_norm_le _ _).trans_lt h
  rw [Complex.norm_real,Real.norm_eq_abs] at e
  rcases le_total 0 ((a+b)/2) with q|q
  · rw [abs_of_nonneg q] at e
    exact lt_of_lt_of_le (by linarith : ‖z‖ < b) (le_max_right _ _)
  · rw [abs_of_nonpos q] at e
    exact lt_of_lt_of_le (by linarith : ‖z‖ < -a) (le_max_left _ _)

public lemma round_reflect (h : z ∈ round (c-b) (c-a)) : (c:ℂ)-z ∈ round a b := by
  rw [round,mem_ball,dist_eq_norm] at h ⊢
  rw [show (c:ℂ)-z-↑((a+b)/2) = -(z-↑((c-b+(c-a))/2)) by push_cast; ring,norm_neg]
  rwa [show (b-a)/2 = (c-a-(c-b))/2 by ring]

public lemma round_neg (h : z ∈ round (-b) (-a)) : -z ∈ round a b := by
  simpa using round_reflect (c := 0) (a := a) (b := b) (by simpa using h : z ∈ round (0-b) (0-a))

public lemma root_inside_closed (q : 0 ≤ a) (l : a < b) (r : 0 < w.re)
    (h : w^2 ∈ round (a^2) (b^2)) : w ∈ round a b := by
  have e := (round_iff (pow_lt_pow_left₀ l q (by decide))).mp h
  rw [sq w,Complex.mul_re,Complex.mul_im] at e
  have f : (w.re^2+w.im^2+a*b)^2 < ((a+b)*w.re)^2 := by
    linarith [sq_nonneg ((a-b)*w.im)]
  have u : 0 < b := q.trans_lt l
  exact (round_iff l).mpr (by linarith [(sq_lt_sq₀ (by positivity :
    0 ≤ w.re^2+w.im^2+a*b) (by positivity : 0 ≤ (a+b)*w.re)).mp f])

public lemma root_inside (q : 0 < a) (l : a < b) (r : 0 < w.re)
    (h : w^2 ∈ round (a^2) (b^2)) : w ∈ round a b :=
  root_inside_closed q.le l r h

@[expose] public def rightHalf := {z : ℂ | 0 < z.re}
@[expose] public def rightRoot := invFunOn (fun z : ℂ ↦ z^2) rightHalf

public lemma square_inj : InjOn (fun z : ℂ ↦ z^2) rightHalf := by
  intro x hx y hy h
  change 0 < x.re at hx
  change 0 < y.re at hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  rw [e,Complex.neg_re] at hx
  linarith

public lemma right_square (p : 0 < w.re) : rightRoot (w^2) = w :=
  square_inj.leftInvOn_invFunOn p

public lemma right_choice (p : 0 < z.re) : ∃ w ∈ rightHalf, w^2 = z := by
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  rw [sq,Complex.mul_re] at p
  rcases lt_trichotomy 0 x.re with h|h|h
  · exact ⟨x,h,rfl⟩
  · nlinarith [sq_nonneg x.im]
  · exact ⟨-x,show 0 < (-x).re by rw [Complex.neg_re]; linarith,neg_sq x⟩

public lemma right_analytic (p : 0 < z.re) : AnalyticAt ℂ rightRoot z := by
  obtain ⟨x,hx,rfl⟩ := right_choice p
  have o : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  exact Renorm.inverse_analytic o square_inj hx (by fun_prop)

public lemma root_map_closed (p : 0 ≤ a) (l : a < b) (q : z ∈ round (a^2) (b^2)) :
    rightRoot z ∈ round a b ∧ (rightRoot z)^2 = z ∧ AnalyticAt ℂ rightRoot z := by
  have g := (sq_nonneg _).trans_lt (round_re q).1
  obtain ⟨x,hx,rfl⟩ := right_choice g
  exact ⟨by rw [right_square hx]; exact root_inside_closed p l hx q,
    by rw [right_square hx],right_analytic g⟩

public lemma root_map (p : 0 < a) (l : a < b) (q : z ∈ round (a^2) (b^2)) :
    rightRoot z ∈ round a b ∧ (rightRoot z)^2 = z ∧ AnalyticAt ℂ rightRoot z :=
  root_map_closed p.le l q

end
end MandelbrotArea.Periods.Doubling
