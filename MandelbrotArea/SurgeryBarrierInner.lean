module

public import MandelbrotArea.SurgeryBarrierDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform separation from an interior level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

@[expose] public def lower (S : Set ℂ) (F : ℂ → ℂ) (b : ℝ) :=
  S ∩ {z | ‖F z‖ < b}

public lemma reduce (h : Region S F B) (d : AnalyticOnNhd ℂ F univ)
    (p : 0 < b) (t : b < B) :
    Region (lower S F b) F b ∧ closure (lower S F b) ⊆ S := by
  have g : Continuous (fun z ↦ ‖F z‖) := continuous_iff_continuousAt.mpr fun z ↦
    (d z (mem_univ z)).continuousAt.norm
  have o : IsOpen (lower S F b) := h.op.inter (isOpen_lt g continuous_const)
  have k : closure (lower S F b) ⊆ {z | ‖F z‖ ≤ b} :=
    closure_minimal (fun z m ↦ (show ‖F z‖ < b from m.2).le) (isClosed_le g continuous_const)
  have y : closure (lower S F b) ⊆ S := fun _ m ↦ h.interior
    (closure_mono inter_subset_left m) ((show ‖F _‖ ≤ b from k m).trans_lt t)
  refine ⟨⟨p,o,h.bounded.subset inter_subset_left,d.mono (subset_univ _),?_⟩,y⟩
  intro z m
  refine le_antisymm (k m.1) (le_of_not_gt fun w ↦ m.2 ?_)
  rw [o.interior_eq]
  exact ⟨y m.1,w⟩

public lemma buffer (j : Bornology.IsBounded S) (h : IsOpen S)
    (v : IsCompact E) (t : E ⊆ S) (u : a ∈ E) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ Sᶜ, ∀ z ∈ E,
      0 < dist z x ∧ ε*dist z a ≤ dist z x := by
  obtain ⟨w,b,r⟩ := v.exists_isMinOn ⟨a,u⟩ (continuous_infDist_pt Sᶜ).continuousOn
  have p := radius_pos h j (t b)
  obtain ⟨D,_,d⟩ := v.exists_isMaxOn ⟨a,u⟩ (continuous_id.dist (continuous_const (y:=a))).continuousOn
  have q : 0 < dist D a + 1 := by positivity
  have g : 0 < radius S w / (dist D a + 1) := div_pos p q
  refine ⟨min 1 _,lt_min one_pos g,min_le_left _ _,fun x y z l ↦ ?_⟩
  have m : radius S w ≤ dist z x := (r l).trans (infDist_le_dist_of_mem y)
  have k : dist z a ≤ dist D a + 1 := (show dist z a ≤ dist D a from d l).trans (by linarith)
  exact ⟨p.trans_le m,(mul_le_mul (min_le_right _ _) k dist_nonneg g.le).trans
    ((div_mul_cancel₀ _ q.ne').trans_le m)⟩

end Barrier

end
end MandelbrotArea.Periods.Surgery
