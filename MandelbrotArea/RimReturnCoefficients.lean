module

public import MandelbrotArea.RimReturnSheets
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
# Reciprocal coefficients on every moving real orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open ReturnJet.Reciprocal
variable {R : ℝ} {g : ℂ → ℂ}

namespace Protected
variable (h : Protected t q z R g)
include h

public lemma increment (p : i < q-1) :
    ReturnJet.Reciprocal.first (inverseAt t q R g (i+1)) =
        ReturnJet.Reciprocal.first (inverseAt t q R g i) + ↑(R*Records.reverse q t i) ∧
      ReturnJet.Reciprocal.second (inverseAt t q R g (i+1)) =
        ReturnJet.Reciprocal.second (inverseAt t q R g i) - ↑((R*Records.reverse q t i)^2) := by
  have e : Sheet (quad (t:ℂ) ∘ inverseAt t q R g (i+1)) := by
    rw [follow _ _ _ p]
    exact h.sheet (by omega)
  have a := Complex.ofReal_ne_zero.mpr (mark_ne h.shadow p)
  have v : inverseAt t q R g (i+1) 0 ≠ 0 := (h.origin_at (by omega)).trans_ne a
  have b := (h.sheet (by omega : i+1 < q)).increments e v
  have d : deriv (inverseAt t q R g (i+1)) 0 / (2*inverseAt t q R g (i+1) 0) =
      ↑(R*Records.reverse q t i) := by
    rw [h.derivative (by omega),h.origin_at (by omega),Records.reverse]
    have k := Complex.ofReal_ne_zero.mpr (D_ne h.shadow (i:=i) (by omega))
    simp only [D,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
    field_simp
  rw [follow _ _ _ p,d,← Complex.ofReal_pow] at b
  exact ⟨(sub_eq_iff_eq_add'.mp b.1.symm).trans (add_comm _ _),
    eq_sub_of_add_eq b.2.symm⟩

public theorem coefficients (p : i < q) :
    ReturnJet.Reciprocal.first (inverseAt t q R g i) =
      ↑(R * ∑ j ∈ Finset.range i, Records.reverse q t j) ∧
    ReturnJet.Reciprocal.second (inverseAt t q R g i) =
      -↑(R^2 * ∑ j ∈ Finset.range i, Records.reverse q t j ^ 2) := by
  induction i with
  | zero =>
    have e := (h.sheet p).affine (b:=0) (d:=R) (by
      intro u b
      rw [zero_add,h.terminal_at u b])
    simpa using e
  | succ i ih =>
    have l := h.increment (i:=i) (by omega)
    have a := ih (by omega)
    rw [l.1,l.2,a.1,a.2,Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    constructor <;> ring

public theorem weight_sum (p : i < q) :
    R * |∑ j ∈ Finset.range i, Records.reverse q t j| ≤ 2 ∧
      R^2 * (∑ j ∈ Finset.range i, Records.reverse q t j ^ 2) ≤ 1 := by
  have v := h.coefficients p
  have y := (h.sheet p).norm_first
  have k := (h.sheet p).norm_second
  rw [v.1,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos h.chart.pos] at y
  rw [v.2,norm_neg,Complex.norm_real,Real.norm_eq_abs] at k
  exact ⟨y,(le_abs_self _).trans k⟩

end Protected

end Inverse

end
end MandelbrotArea.Rigidity.Segment
