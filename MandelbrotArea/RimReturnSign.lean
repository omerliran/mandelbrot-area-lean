module

public import MandelbrotArea.RimReturnDifference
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
# A right sign test by real continuation
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open Records
variable {l r m : ℕ} {u : ℕ → ℝ}

public lemma turn_at (h : Shadow t q z) (p : i < r) (s : r < q) :
    Records.turn q t i r = 1 + (2 * mark q (i+1) t * D q (i+1) t) *
      total (Records.reverse q t) (i+1) r := by
  have m := mark_ne h (show i < q-1 by omega)
  have d := D_ne h (show i < q by omega)
  rw [Records.turn,sumFirst p,add_div,div_self (reverse_ne h (by omega))]
  congr 1
  rw [Records.reverse,D]
  field_simp

/-- The branch after i+1 reaches a multiple of the starting point
without crossing a turning point. -/
@[expose] public def Reaches (q : ℕ) (t : ℝ) (i r : ℕ) (b : ℝ) :=
  ∃ u : ℕ → ℝ, Chain q t u (i+1) r ∧ u (i+1) = b * mark q (i+1) t

public theorem Reaches.bound {b : ℝ} (a : Reaches q t i r b) (h : Shadow t q z)
    (d : b ≠ 1) :
    0 < 2 + (b-1)*(Records.turn q t i r - 1) := by
  obtain ⟨u,w,e⟩ := a
  have p := w.before
  have s := w.stop
  have m := mark_ne h (show i < q-1 by omega)
  have f := D_ne h (show i+1 < q by omega)
  have v : displacement q t u (i+1) = (b-1)*mark q (i+1) t*D q (i+1) t := by
    rw [displacement,e];ring
  have k := w.positive h (v.trans_ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d) m) f))
    p le_rfl
  rw [v] at k
  rw [turn_at h (by omega) s]
  linarith only [k]

public theorem Reaches.strict (a : Reaches q t i r 3) (h : Shadow t q z) :
    0 < Records.turn q t i r := by
  linarith only [a.bound h (by norm_num)]

public theorem Reaches.right (a : Reaches q t i r 3) (h : Shadow t q z) :
    0 < total (Records.reverse q t) i r * Records.reverse q t i := by
  have k := a.strict h
  obtain ⟨u,b,_⟩ := a
  have p := b.before
  have s := b.stop
  rw [Records.turn] at k
  have d := reverse_ne h (show i < q-1 by omega)
  convert mul_pos k (sq_pos_of_ne_zero d) using 1
  field_simp

end Inverse

end
end MandelbrotArea.Rigidity.Segment
