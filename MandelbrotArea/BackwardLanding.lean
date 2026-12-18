module

public import MandelbrotArea.BackwardBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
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

/-!
# Constructing a preimage with a certified derivative bound
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public lemma step (c z : ℂ) (n : ℕ) :
    mulAt c z (n+1) = 2*z*mulAt c (quad c z) n := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    rw [mulAt_step,ih,mulAt_step c (quad c z)]
    simp only [point,iterate_succ_apply]
    ring

@[expose] public def Ends (c : ℂ) (n : ℕ) (z : ℂ) (s : ℝ) :=
  (quad c)^[n] z = 0 ∧ ‖mulAt c z n‖ ≤ s

public lemma Ends.pull {c : ℂ} (p : Ends c n w s) (q : quad c z = w)
    (r : ‖z‖ ≤ a) : Ends c (n+1) z (2*a*s) := by
  constructor
  · rw [iterate_succ_apply,q,p.1]
  · rw [step,q,norm_mul,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul (by gcongr) p.2 (norm_nonneg _) (mul_nonneg (by norm_num)
      ((norm_nonneg _).trans r))

@[expose] public def Landing (t : ℝ) (n : ℕ) (l h s : ℝ) :=
  ∃ x ∈ Icc l h, Ends (t:ℂ) n (x:ℂ) s

public lemma start (t : ℝ) : Landing t 0 0 0 1 :=
  ⟨0,⟨le_rfl,le_rfl⟩,by simp [Ends,mulAt,orbit]⟩

public lemma sqrt_bounds (ht : t ∈ box) (hx : x ∈ Icc l h)
    (p : u^2 ≤ l - (-1.62439696)) (q : h - (-1.624397) ≤ v^2) (k : 0 ≤ v) :
    √(x-t) ∈ Icc u v ∧ √(x-t)^2 = x-t := by
  have m : u^2 ≤ x-t := p.trans (sub_le_sub hx.1 ht.2)
  have g : x-t ≤ v^2 := (sub_le_sub hx.2 ht.1).trans q
  exact ⟨⟨Real.le_sqrt_of_sq_le m,Real.sqrt_le_iff.mpr ⟨k,g⟩⟩,
    Real.sq_sqrt ((sq_nonneg _).trans m)⟩

public lemma Landing.minus (ht : t ∈ box) (a : Landing t n l h s)
    (p : v^2 ≤ l - (-1.62439696)) (q : h - (-1.624397) ≤ u^2) (k : u ≤ 0) :
    Landing t (n+1) u v (2*(-u)*s) := by
  obtain ⟨x,hx,e⟩ := a
  obtain ⟨⟨i,j⟩,w⟩ := sqrt_bounds (u := -v) (v := -u) ht hx
    (by rwa [neg_sq]) (by rwa [neg_sq]) (neg_nonneg.mpr k)
  refine ⟨-√(x-t),⟨by linarith only [j],by linarith only [i]⟩,e.pull ?_ ?_⟩
  · rw [quad,← Complex.ofReal_pow,neg_sq,w,← Complex.ofReal_add,sub_add_cancel]
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using j

public lemma Landing.plus (ht : t ∈ box) (a : Landing t n l h s)
    (p : u^2 ≤ l - (-1.62439696)) (q : h - (-1.624397) ≤ v^2) (k : 0 ≤ v) :
    Landing t (n+1) u v (2*v*s) := by
  obtain ⟨x,hx,e⟩ := a
  obtain ⟨m,w⟩ := sqrt_bounds ht hx p q k
  refine ⟨√(x-t),m,e.pull ?_ ?_⟩
  · rw [quad,← Complex.ofReal_pow,w,← Complex.ofReal_add,sub_add_cancel]
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using m.2

public lemma Landing.imag (ht : t ∈ box) (a : Landing t n l h s)
    (p : h ≤ -1.624397) (q : -1.62439696-l ≤ v^2) (k : 0 ≤ v) :
    ∃ z : ℂ, Ends (t:ℂ) (n+1) z (2*v*s) := by
  obtain ⟨x,hx,e⟩ := a
  have m : 0 ≤ t-x := sub_nonneg.mpr (hx.2.trans (p.trans ht.1))
  refine ⟨(√(t-x):ℂ)*Complex.I,e.pull ?_ ?_⟩
  · rw [quad,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt m,Complex.ofReal_sub]
    ring
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨k,(sub_le_sub ht.2 hx.1).trans q⟩

end
end MandelbrotArea.Periods.Backward
