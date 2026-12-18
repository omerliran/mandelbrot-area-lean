module

public import MandelbrotArea.UniformGap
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
# Sparse one-sided renormalizations suffice for coverage

The preceding and intervening return types are arbitrary. The
threshold at a single transition is allowed to depend on its starting
period. It is independent of the parameter and its earlier itinerary.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

@[expose] public def cutoff (q : ℕ) :=
  if p : 0 < q then (long_gap p).choose else 0

public theorem gap_at (r : Row x q) (v : Row x (q*(m+2)))
    (a : cutoff q ≤ m) (s : Run x q m) : Gap x (q*(m+2)) := by
  rw [cutoff,dite_eq_left r.pos] at a
  exact (long_gap r.pos).choose_spec _ _ a r v s

public theorem single (r : Row x q) (v : Row x (q*(m+2))) (a : cutoff q ≤ m)
    (s : Run x q m) : ∃ C : ↑components, period C = q*(m+2) ∧
      score x C ≤ 16512^2 ∧ dist (x:ℂ) (central C).val^2*π ≤ 16512^2 * volume.real C.val := by
  obtain ⟨C,u,t⟩ := v.gap_center (gap_at r v a s)
  refine ⟨C,u,t,(mul_le_mul_of_nonneg_left (center_estimate C).2 (sq_nonneg _)).trans ?_⟩
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right t measureReal_nonneg

@[expose] public def Occurs (x : ℝ) (q : ℕ) :=
  Row x q ∧ ∃ m, cutoff q ≤ m ∧ HasLevel x (q*(m+2)) ∧ Run x q m

public theorem sparse (h : ∃ᶠ q in atTop, Occurs x q) :
    (x:ℂ) ∈ exceptional ∧ Ample x := by
  apply RealBounds.coverage
  apply frequently_atTop.mpr
  intro N
  obtain ⟨q,b,r,m,v,a,s⟩ := frequently_atTop.mp h N
  exact ⟨q*(m+2),b.trans (Nat.le_mul_of_pos_right _ (by omega)),a,
    Or.inr (gap_at r ⟨r.infinite,Or.inr a⟩ v s)⟩

public theorem criterion_sparse
    (h : ∀ N : ℕ, ∃ q m, N ≤ q ∧ cutoff q ≤ m ∧ HasLevel x q ∧
      HasLevel x (q*(m+2)) ∧
      ∀ k : ℕ, 2 ≤ k → k < m+2 → Q x (q*k)*Q x q < 0) :
    Ample x := by
  have u : UnboundedLevels (x:ℂ) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨q,m,b,_,t,_⟩ := h N
    exact ⟨q,b,t⟩
  apply (sparse _).2
  apply frequently_atTop.mpr
  intro N
  obtain ⟨q,m,b,v,t,a,s⟩ := h N
  exact ⟨q,b,⟨u,Or.inr t⟩,m,v,a,s⟩

end
end MandelbrotArea.Periods.Renorm.Kneading
