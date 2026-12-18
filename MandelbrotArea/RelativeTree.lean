module

public import MandelbrotArea.ImaginaryDimension
public import MandelbrotArea.RelativeBands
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
# Full symbol trees inside any standard window

Every infinite word selects a parameter meeting the relative
annular conditions. First mismatches retain the parent scale.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open Imaginary

namespace Tree
variable (V : GoodWindow)

@[expose] public def node (v : Word) : ℕ → GoodWindow
  | 0 => V
  | j+1 => (v j).child (node v j)

@[expose] public def shadow (v : Word) := ⋂ j, (node V v j).val.box

public lemma nonempty (v : Word) : (shadow V v).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro j
    exact (v j).nested (node V v j)
  · exact fun j ↦ ⟨_,(node V v j).val.mem_box⟩
  · exact V.val.compact_box
  · exact fun j ↦ (node V v j).val.compact_box.isClosed

public def choose (v : Word) : ℂ := Classical.choose (nonempty V v)

public lemma inside (v : Word) (j : ℕ) : choose V v ∈ (node V v j).val.box :=
  mem_iInter.mp (Classical.choose_spec (nonempty V v)) j

public lemma root (v : Word) : choose V v ∈ V.val.box := inside V v 0

public theorem relative (v : Word) :
    Relative (choose V v) (fun j ↦ (node V v j).val.q) (fun j ↦ (v j).count) := by
  refine ⟨⟨_,V.property,root V v,rfl⟩,fun j ↦ (v j).periods (node V v j),fun j ↦ ?_⟩
  obtain ⟨_,_,_,_,_,h⟩ := (v j).coord (node V v j) (inside V v (j+1))
  exact h

variable {v w : Word} {j : ℕ}

public lemma agree (h : ∀ i < j, v i = w i) : node V v j = node V w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [node,node,h j (by omega),ih (fun i hi ↦ h i (by omega))]

public lemma apart (h : ∀ i < j, v i = w i) (e : v j ≠ w j)
    {m : ℕ} (l : (v j).count ≤ m) (k : (w j).count ≤ m) :
    ‖(node V v j).val.t‖ * (1/8^(m+2)) ≤ dist (choose V v) (choose V w) := by
  have a := inside V w (j+1)
  rw [node,← agree V h] at a
  exact Symbol.separate _ e (inside V v (j+1)) a l k

public theorem injective : Injective (choose V) := by
  intro v w h
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra e
    have t := apart V ih e (le_max_left _ _) (le_max_right _ _)
    rw [h,dist_self] at t
    exact t.not_gt (mul_pos (node V v j).val.pos_t (by positivity))

end Tree

end
end MandelbrotArea.Periods.Renorm.Landing
