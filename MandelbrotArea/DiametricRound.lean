module

public import MandelbrotArea.RealPullback
public import MandelbrotArea.OptimalOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Adding and inverting disks with a real diameter
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

public lemma order (h : z ∈ round A B) : A < B :=
  (round_re h).1.trans (round_re h).2

public lemma add (h : z ∈ round A B) (k : w ∈ round L U) :
    z+w ∈ round (A+L) (B+U) := by
  rw [Doubling.round,mem_ball,dist_eq_norm] at h k ⊢
  rw [show z+w-↑((A+L+(B+U))/2) =
       (z-↑((A+B)/2))+(w-↑((L+U)/2)) by push_cast;ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

public lemma shift (h : z ∈ round A B) (x : ℝ) :
    z+(x:ℂ) ∈ round (A+x) (B+x) := by
  rw [Doubling.round,mem_ball,dist_eq_norm] at h ⊢
  rw [show z+↑x-↑((A+x+(B+x))/2)=z-↑((A+B)/2) by push_cast;ring]
  linarith

public lemma scale (h : z ∈ round A B) (p : 0 < x) :
    z/(x:ℂ) ∈ round (A/x) (B/x) := by
  rw [Doubling.round,mem_ball,dist_eq_norm] at h ⊢
  rw [show z/↑x-↑((A/x+B/x)/2)=(z-↑((A+B)/2))/↑x by push_cast; ring,
    norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p]
  exact h.trans_eq (by field_simp)

public lemma negative (h : z ∈ round A B) (p : x < 0) :
    z/(x:ℂ) ∈ round (B/x) (A/x) := by
  have j : -z ∈ round (-B) (-A) := round_neg (by simpa)
  simpa using scale j (neg_pos.mpr p)

public lemma inversion (h : z ∈ round A B) (p : 0 < A*B) :
    -z⁻¹ ∈ round (-A⁻¹) (-B⁻¹) := by
  have a := order h
  have l : -A⁻¹ < -B⁻¹ := by
    rw [neg_lt_neg_iff]
    have u := left_ne_zero_of_mul p.ne'
    have v := right_ne_zero_of_mul p.ne'
    apply (mul_lt_mul_iff_left₀ p).mp
    rw [show B⁻¹*(A*B)=A by field_simp,show A⁻¹*(A*B)=B by field_simp]
    exact a
  have k := (round_iff a).mp h
  have e : z ≠ 0 := by
    intro y
    rw [y,Complex.zero_re,Complex.zero_im] at k
    linarith
  have q := sq_pos_of_pos (norm_pos_iff.mpr e)
  rw [round_iff l,Complex.neg_re,Complex.neg_im,neg_sq,neg_sq,
    sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_inv,Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq] at k
  apply (mul_lt_mul_iff_left₀ (mul_pos p q)).mp
  rw [zero_mul,inv_pow]
  have u := left_ne_zero_of_mul p.ne'
  have v := right_ne_zero_of_mul p.ne'
  convert k using 1
  field_simp
  ring

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
