module

public import MandelbrotArea.StageMassBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparison across all labels and return stages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}
variable {ε a : ℝ} {i j : Fin (m+1)}
/-- At every stage the width changes by at most a prescribed
fraction. Independent choices of the two layouts are allowed. -/
public theorem FitsStages.relative (c : FitsStages r b a ε) (e : ε < 1/4)
    (d : Windows.Block r b m n x ψ φ s G k) (p : 2 ≤ m)
    (h : AtStage S x ψ φ s G k 0) (l : u ≤ 8*(m+1))
    (t : AtStage T x ψ φ s G k u) (i : Fin (m+1)) :
    (1-2*ε)*S.width i ≤ T.width i ∧ T.width i ≤ S.width i := by
  obtain ⟨B,u₀,v⟩ := stage_exists d p (u := 0) (by omega)
  obtain ⟨D,w,j⟩ := stage_exists d p l
  have k₀ := c d p B u₀ v l D w j
  exact ⟨((mul_le_mul_of_nonneg_left (h.same u₀ i) (by linarith : 0 ≤ 1-2*ε)).trans
    (k₀.width_uniform i)).trans (w.same t i),
    ((t.same w i).trans (k₀.width i).2).trans (u₀.same h i)⟩

/-- The forward distance from any label to any other lies
within one cycle. -/
public theorem stage_distance (i j : Fin (m+1)) :
    ∃ l : ℕ, l ≤ m+1 ∧ (i.val+l)%(m+1) = j.val := by
  by_cases h : i.val ≤ j.val
  · refine ⟨j.val-i.val,by omega,?_⟩
    rw [Nat.add_sub_of_le h,Nat.mod_eq_of_lt j.isLt]
  refine ⟨m+1+j.val-i.val,by omega,?_⟩
  rw [show i.val+(m+1+j.val-i.val)=j.val+(m+1) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

/-- A marked block lets us compare any original label with any
later label via at most one inverse cycle. -/
public theorem FitsStages.spread (c : FitsStages r b a ε) (e : ε < 1/4)
    (d : MarkedBlock r b m n x ψ φ s G k P) (p : 2 ≤ m)
    (h : AtStage S x ψ φ s G k 0) (l : u ≤ 8*(m+1))
    (t : AtStage T x ψ φ s G k u) (i j : Fin (m+1)) :
    (1-2*ε)^2*S.width i ≤ 2*T.width j := by
  obtain ⟨v,v₀,q⟩ := stage_distance i j
  have lim : 0+v ≤ 8*(m+1) := by omega
  obtain ⟨B,u₀,-⟩ := stage_exists d.block p lim
  have g := u₀.turn_bound h d p lim v₀ i
  rw [show (⟨(i.val+v)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m+1)) = j from
    Fin.ext q] at g
  have z := (c.relative e d.block p h lim u₀ i).1.trans g
  have r := (c.relative e d.block p h l t j).1
  rw [sq,mul_assoc]
  apply (mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ 1-2*ε)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left r zero_le_two

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
