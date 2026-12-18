module

public import MandelbrotArea.KneadingRigidity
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Real parameters from complex return windows

Complex conjugation preserves the polynomial tests. Uniqueness forces
the parameter to be real, and the tests determine the signs of all
non-final multiples in the real return itinerary.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

open scoped ComplexConjugate
variable {b : ℕ → ℕ}

public lemma reflect_return (w : ℂ) (n : ℕ) :
    (quad (conj w))^[n] 0 = conj ((quad w)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',quad,quad,ih,map_add,map_pow]

public lemma reflect_dyn (w : ℂ) (n : ℕ) : dyn (conj w) n = conj (dyn w n) := by
  induction n with
  | zero => simp [dyn,orbit]
  | succ n ih => rw [dyn_succ,dyn_succ,ih,← zero_start,← zero_start,
      reflect_return,map_mul,map_mul,map_ofNat]

public lemma reflect_mark (w : ℂ) (q i : ℕ) :
    mark (conj w) q i = conj (mark w q i) := by
  rw [mark,mark,reflect_dyn,reflect_return,map_mul]

public theorem reflect {w : ℂ} (s : Pattern b w) : Pattern b (conj w) := by
  refine ⟨s.long,fun j ↦ ⟨?_,fun i v ↦ ?_⟩⟩
  · have t := (s.test j).entry
    rw [← Complex.norm_conj (mark _ _ _ - _),map_sub,map_neg,map_ofNat] at t
    rwa [reflect_mark]
  have t := (s.test j).follow i v
  rw [← Complex.norm_conj (mark _ _ _ - _),map_sub,map_ofNat] at t
  rwa [reflect_mark]

public theorem real {w : ℂ} (s : Pattern b w) : (w.re:ℂ) = w := by
  have h := congrArg Complex.im (s.unique (reflect s))
  rw [Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

public theorem real_model (v : ∀ j, 64 ≤ b j) : ∃! x : ℝ, Pattern b (x:ℂ) := by
  obtain ⟨w,s,_⟩ := pattern_exists_unique v
  exact ⟨w.re,by change Pattern b (w.re:ℂ); rwa [real s],fun _ h ↦ Complex.ofReal_injective ((h.unique s).trans (real s).symm)⟩

public lemma material (x : ℝ) (q k : ℕ) :
    mark (x:ℂ) q k = ((d x q * Q x (q*k):ℝ):ℂ) := by
  rw [mark,Complex.ofReal_mul,coe_d,coe_Q]

@[expose] public def Run (x : ℝ) (q m : ℕ) :=
  ∀ k : ℕ, 2 ≤ k → k < m+2 → Q x (q*k) * Q x q < 0

public theorem block_run (r : Row x q) (v : Block x q m) : Run x q m := by
  intro k a l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [add_comm 2]
  have h := v.follow i (by omega)
  rw [material,← Complex.ofReal_ofNat,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_le] at h
  have p : 0 < Q x (q*(i+2)) * d x q := by linarith
  exact pos_negative p (by rw [mul_comm]; exact r.orientation)

end
end MandelbrotArea.Periods.Renorm.Kneading
