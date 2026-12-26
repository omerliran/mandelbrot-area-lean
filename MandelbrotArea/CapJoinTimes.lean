module

public import MandelbrotArea.CapJoinBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rescaled times along both caps and the middle of a joined path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)}

public theorem splice_left_time (p : γ 1 = η 0) (t : I) :
    splice γ η p ⟨t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩ = γ t := by
  have e := Path.extend_trans_of_le_half (⟨γ,rfl,rfl⟩ : Path (γ 0) (γ 1))
    (⟨η,p.symm,rfl⟩ : Path (γ 1) (η 1)) (show t.val / 2 ≤ 1 / 2 by linarith [t.2.2])
  rw [Path.extend_apply _ ⟨by linarith [t.2.1],by linarith [t.2.2]⟩,
    show 2 * (t.val / 2) = t.val by ring,Path.extend_apply _ t.2] at e
  exact e

public theorem splice_right_time (p : γ 1 = η 0) (t : I) :
    splice γ η p ⟨(1+t.val)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩ = η t := by
  have e := Path.extend_trans_of_half_le (⟨γ,rfl,rfl⟩ : Path (γ 0) (γ 1))
    (⟨η,p.symm,rfl⟩ : Path (γ 1) (η 1)) (show 1 / 2 ≤ (1+t.val) / 2 by linarith [t.2.1])
  rw [Path.extend_apply _ ⟨by linarith [t.2.1],by linarith [t.2.2]⟩,
    show 2 * ((1+t.val) / 2) - 1 = t.val by ring,Path.extend_apply _ t.2] at e
  exact e

public theorem CapJoin.left_time (h : CapJoin M U V x y γ η ρ) (t : I) :
    h.path ⟨t.val/4,by constructor <;> linarith [t.2.1,t.2.2]⟩ = γ t := by
  refine Eq.trans ?_ ((splice_left_time h.meet
    ⟨t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩).trans (splice_left_time h.start t))
  refine congrArg h.path (Subtype.ext ?_)
  change t.val/4 = t.val/2/2
  ring

public theorem CapJoin.middle_time (h : CapJoin M U V x y γ η ρ) (t : I) :
    h.path ⟨(1+t.val)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩ = η t := by
  refine Eq.trans ?_ ((splice_left_time h.meet
    ⟨(1+t.val)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩).trans (splice_right_time h.start t))
  refine congrArg h.path (Subtype.ext ?_)
  change (1+t.val)/4 = (1+t.val)/2/2
  ring

public theorem CapJoin.right_time (h : CapJoin M U V x y γ η ρ) (t : I) :
    h.path ⟨1-t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩ = ρ t := by
  refine Eq.trans ?_ ((splice_right_time h.meet (unitInterval.symm t)).trans
    (congrArg ρ (unitInterval.symm_symm t)))
  refine congrArg h.path (Subtype.ext ?_)
  change 1-t.val/2 = (1+(unitInterval.symm t).val)/2
  rw [unitInterval.coe_symm_eq]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
