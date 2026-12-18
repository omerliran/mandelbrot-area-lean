module

public import MandelbrotArea.RealJets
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
# Positive transversality for the real quadratic family

The parameter derivative of a first critical relation, multiplied by
the dynamical derivative, is strictly positive. The proof for a periodic
critical point and for a first antipodal collision is the same.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

open RealBounds

public lemma B_real (c z : ℝ) (n : ℕ) : (B c z n).im = 0 := by
  induction n with
  | zero => simp [B]
  | succ i ih =>
    rw [B,crit_Q,← Complex.ofReal_pow]
    simp [ih,-Complex.ofReal_pow]

public lemma relation_real (c z : ℝ) (n m : ℕ) : (relation c n m z).im = 0 := by
  rw [relation,← Complex.ofReal_pow]
  simp [B_real,-Complex.ofReal_pow]

namespace Post

variable {c : ℝ} {n m : ℕ} (h : Post (c:ℂ) n m)
include h

public lemma derivative_nonzero : d c (n+1) ≠ 0 := by
  intro e
  have t := coe_d c (n+1)
  rw [e,Complex.ofReal_zero,Nat.add_sub_cancel] at t
  exact dyn_before_return h.early t.symm

public lemma along (x : ℝ) (p : x ∈ Icc 0 1) :
    (relation c n m x).re * d c (n+1) ≠ 0 := by
  apply mul_ne_zero _ h.derivative_nonzero
  intro e
  have a : relation c n m x = 0 :=
    Complex.ext e (relation_real c x n m)
  rcases p.2.eq_or_lt with l|l
  · rw [l,Complex.ofReal_one] at a
    exact h.at_one a
  · exact h.nonvanishing (by rw [Complex.norm_real,Real.norm_of_nonneg p.1]; exact l) a

public theorem positive : 0 < (u c (n+1) + u c (m+1))*d c (n+1) := by
  let f : ℝ → ℝ := fun x ↦ (relation c n m x).re*d c (n+1)
  have co : Continuous f :=
    (Complex.continuous_re.comp ((relation_continuous _ _ _).comp Complex.continuous_ofReal)).mul
      continuous_const
  have p : 0 < f 0 := by
    have b := sq_pos_of_ne_zero h.derivative_nonzero
    simp only [f,Complex.ofReal_zero]
    rcases h.at_zero with l|l
    · rw [l,← show d c (n+1) = (dyn c n).re from rfl]; nlinarith
    · rw [l,two_mul,Complex.add_re,← show d c (n+1) = (dyn c n).re from rfl]; nlinarith
  have v : 0 < f 1 := by
    by_contra! b
    obtain ⟨z,t,e⟩ := intermediate_value_Icc' zero_le_one co.continuousOn
      (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨b,p.le⟩)
    exact h.along z t e
  simpa only [f,Complex.ofReal_one,relation_one,← coe_u,Complex.add_re,Complex.ofReal_re] using v

end Post

variable {n m : ℕ} {a : ℂ}

public lemma Post.of_center (z : critical n a = 0) (p : ∀ i < n, critical i a ≠ 0) :
    Post a n n := by
  refine ⟨le_rfl,p,fun i j l k e ↦ ?_,by rw [z,neg_zero],fun i _ ↦
    critical_bound (all_subset (centers_subset (show a ∈ centers from ⟨n,z⟩))) _⟩
  have eq : critical (n-j+i) a = critical n a := by
    rw [critical_eq,iterate_add_apply,← critical_eq,e,critical_eq,← iterate_add_apply,
      Nat.sub_add_cancel k,critical_eq]
  exact p _ (by omega : n-j+i < n) (eq.trans z)

public theorem center_positive {a : ℝ} (z : critical n (a:ℂ) = 0)
    (p : ∀ i < n, critical i (a:ℂ) ≠ 0) : 0 < u a (n+1)*d a (n+1) := by
  linarith [(Post.of_center z p).positive]

end Transverse

end
end MandelbrotArea.Periods.Renorm
