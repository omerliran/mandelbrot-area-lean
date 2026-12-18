module

public import MandelbrotArea.RecordRegion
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
# The right factor on a section with prescribed signs
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

@[expose] public def turn (q : ℕ) (t : ℝ) (j r : ℕ) :=
  total (reverse q t) j r / reverse q t j

public lemma reverse_ne (h : Shadow t q z) (s : j < q-1) : reverse q t j ≠ 0 :=
  div_ne_zero (D_ne h (by omega)) (pow_ne_zero _ (D_ne h (by omega)))

public lemma turn_one (h : Shadow t q z) (s : j < q-1) : turn q t j (j+1) = 1 := by
  rw [turn,sumFirst (by omega : j < j+1)]
  simp [total,reverse_ne h s]

public lemma turn_step (h : Shadow t q z) (s : r < q) (p : j+1 < r) :
    turn q t j r = 1 +
      mark q (j+1) t * turn q t (j+1) r / (2*mark q (j+2) t^2) := by
  have a := D_ne h (by omega : j < q)
  have b := mark_ne h (by omega : j < q-1)
  have c := mark_ne h (by omega : j+1 < q-1)
  rw [turn,sumFirst (by omega : j < r),add_div,div_self (reverse_ne h (by omega)),turn]
  congr 1
  simp only [reverse,D]
  field_simp

/-- The numerical restriction is only needed for the sign change from
a nonnegative to a negative mark followed by a third mark. -/
@[expose] public def Check (q : ℕ) (t : ℝ) (i r : ℕ) :=
  ∀ j, i ≤ j → j+2 < r → 0 ≤ mark q (j+1) t → mark q (j+2) t < 0 →
    3 * mark q (j+1) t ≤ 8 * (-mark q (j+2) t) * (-t + mark q (j+2) t)

public theorem turn_region {i : ℕ} (h : Shadow t q z) (p : 11/8 ≤ -t) (d : -t ≤ 2)
    (s : r < q) (e : i < r) (b : Check q t i r) :
    Region (-t) (mark q (i+1) t) (turn q t i r) := by
  by_cases m : i+1 < r
  · rw [turn_step h s m]
    have v := turn_region h p d s m (fun j l ↦ b j (by omega))
    apply Region.prev p d _ (abs_le.mp (mark_bound h d (by omega : i+1 < q))).2
      (mark_ne h (by omega : i+1 < q-1)) v
    · intro a k w
      by_cases y : i+2 < r
      · exact b i le_rfl y a k
      rw [show r = i+1+1 by omega,turn_one h (by omega)] at w
      norm_num at w
    linarith only [mark_step h (by omega : i+1 < q-1)]
  rw [show r = i+1 by omega,turn_one h (by omega)]
  exact unit _ _
termination_by r-i
decreasing_by omega

public lemma Check.half (h : Shadow t q z) (d : -t ≤ 2) (s : r < q)
    (f : ∀ j, i+2 ≤ j → j < r → 1/2 ≤ |mark q (j+1) t|) : Check q t i r := by
  intro j a b m u
  have k : 1/4 ≤ -t + mark q (j+2) t := by
    have w := f (j+2) (by omega) b
    rw [mark_step h (by omega : j+2 < q-1)]
    nlinarith only [w,sq_abs (mark q (j+2+1) t)]
  have v : -(7/4) ≤ mark q (j+2) t := by linarith
  have w := mark_step h (by omega : j+1 < q-1)
  nlinarith only [mul_le_mul_of_nonneg_left k (neg_nonneg.mpr u.le),w,k,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr v) u.le,u]

public theorem right_sign {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root) (b : Check q t i r) :
    0 ≤ total (reverse q t) i r * reverse q t i := by
  have h := (along w u).exists.choose_spec
  have k := parameter w a u
  have e := p.stop
  have m := turn_region h k (lower_parameter w u) s e b
  have v : 0 ≤ turn q t i r := by
    by_cases y : i+1 < r
    · refine Region.min k m ?_ (p.le_abs (w := w) s u
        (p.start.trans (Nat.le_succ i)) y) (mark_ne h (by omega))
      linarith only [mark_step h (by omega : i+1 < q-1)]
    rw [show r = i+1 by omega,turn_one h (by omega)]
    exact zero_le_one
  rw [turn,div_nonneg_iff] at v
  rcases v with ⟨g,f⟩|⟨g,f⟩
  · exact mul_nonneg g f
  exact mul_nonneg_of_nonpos_of_nonpos g f

end Records

end
end MandelbrotArea.Rigidity.Segment
