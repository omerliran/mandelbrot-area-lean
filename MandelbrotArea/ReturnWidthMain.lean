module

public import MandelbrotArea.ReturnWidthStage
public import MandelbrotArea.ReturnWidthBound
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
# The inverse width inequality on consecutive physical stages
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

/-- One inverse step in the actual block. The factor two occurs only
when the source is the central residue. -/
public theorem AtStage.previous (a : AtStage S x ψ φ s G k (u+1))
    (t : AtStage T x ψ φ s G k u) (d : MarkedBlock r b m n x ψ φ s G k P)
    (l : u+1 ≤ 8*(m+1)) (i : Fin (m+1)) :
    S.width i ≤ (if i.val = 0 then (2:ℝ) else 1) *
      T.width ⟨(i.val+1)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  let j : Fin (m+1) := ⟨(i.val+1)%(m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩
  have M : MapsTo (quad x) S.regionᶜ T.regionᶜ := by
    rw [a.1,t.1,compl_compl,compl_compl]
    exact d.one_step u
  have w : x ∉ T.region := by
    rw [t.1,notMem_compl_iff]
    have h : x ∈ hole m x ψ φ s G k u 1 := by
      simpa [quad] using interior_subset (d.mark (i := 1) d.pos (u₀ := u) (by omega))
    exact mem_iUnion₂.mpr ⟨1,d.pos,h⟩
  have p := Nat.le_of_lt_succ i.isLt
  have e : quad x '' S.island i = T.island j := by
    rw [a.2,t.2,d.forward_hole p u]
  split
  next v =>
    apply branched_width M w e
    rw [t.2,a.2]
    have r : j.val = 1 := by
      change (i.val+1)%(m+1) = 1
      rw [v,zero_add,Nat.mod_eq_of_lt (Nat.succ_lt_succ d.pos)]
    rw [r,v,d.pull_central]
  next v =>
    rw [one_mul]
    exact unbranched_width M w e (by rw [a.2]; exact d.opposite (Nat.pos_of_ne_zero v) p l)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
