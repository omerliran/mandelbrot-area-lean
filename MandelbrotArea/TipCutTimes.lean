module

public import MandelbrotArea.TipCutBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolating between two moving cut times
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)} {s : I}

public theorem tipTime_cont : Continuous (fun q : I × I => tipTime q.1 q.2) := by
  have c : Continuous (fun q : I × I => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  unfold tipTime leftCut rightCut
  exact Continuous.subtype_mk ((c.div_const 4).lineMap (continuous_const.sub (c.div_const 2))
    (continuous_subtype_val.comp continuous_snd)) _

public theorem tipTime_zero (s : I) : tipTime s 0 = leftCut s :=
  Subtype.ext (by simp [tipTime])

public theorem tipTime_one (s : I) : tipTime s 1 = rightCut s :=
  Subtype.ext (by simp [tipTime])

public theorem tipTime_ne (p : 0 < s) (t : I) : tipTime s t ≠ 0 ∧ tipTime s t ≠ 1 := by
  have pos : 0 < s.val := p
  have a : (leftCut s).val ∈ Ioo (0:ℝ) 1 := by
    change s.val/4 ∈ Ioo (0:ℝ) 1
    constructor <;> linarith [s.2.2]
  have b : (rightCut s).val ∈ Ioo (0:ℝ) 1 := by
    change 1-s.val/2 ∈ Ioo (0:ℝ) 1
    constructor <;> linarith [s.2.2]
  have h : (tipTime s t).val ∈ Ioo (0:ℝ) 1 :=
    (convex_Ioo (0:ℝ) 1).lineMap_mem a b t.property
  exact ⟨unitInterval.coe_ne_zero.mp h.1.ne',unitInterval.coe_ne_one.mp h.2.ne⟩

public theorem CapJoin.tipTime (h : CapJoin M U V x y γ η ρ) (t : I) :
    h.path (tipTime 1 t) = η t := by
  refine Eq.trans (congrArg h.path (Subtype.ext ?_)) (h.middle_time t)
  change AffineMap.lineMap (1/4:ℝ) (1-1/2) t.val = (1+t.val)/4
  rw [AffineMap.lineMap_apply_ring]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
