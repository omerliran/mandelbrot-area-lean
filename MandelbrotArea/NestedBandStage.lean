module

public import MandelbrotArea.NestedBandMain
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
# One accuracy for the full family of centered stages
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
variable {ε : ℝ}


/-- Fix one accuracy for the full family of centered stage
comparisons, with the initial system held fixed. -/
public theorem choose_thin_ends (b : Sizes) (h : 0 < ε) (e : ε < 1/4) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r ≤ 1/2 ∧
      ∀ {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ},
      Windows.Block r b m n x ψ φ s G k → 2 ≤ m →
      ∀ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k 0 →
      (∀ i, S.chart i 0 = (quad x)^[i.val] 0) →
      ∀ {u : ℕ}, u ≤ 8*(m+1) → ∀ T : Layout (Fin (m+1)), AtStage T x ψ φ s G k u →
      (∀ i, T.chart i 0 = (quad x)^[i.val] 0) →
      ThinEnds S T (fun i => a*T.width i) ε := by
  obtain ⟨a,r,v,w,l,t⟩ := choose_clearance b h
  refine ⟨a,r,v,w,l,?_⟩
  intro m n k x ψ φ s G d p S b₀ c₀ u q T j c
  have k₀ := t d p q T j
  refine ⟨b₀.nested j d p q c₀ c,e,fun i => mul_pos v (T.width_pos i),
    fun i => (k₀ i).1,fun i => ?_⟩
  rw [b₀.2 i,Windows.hole,turns_zero (Nat.le_of_lt_succ i.isLt)]
  exact (k₀ i).2.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
