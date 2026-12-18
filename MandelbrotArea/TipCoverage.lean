module

public import MandelbrotArea.TipRadii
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
# Uniform coverage near minus two

The small size of the little filled set now follows from the level
itself. The remaining hypothesis uses only the first critical visits
and is automatic for a long initial excursion in the right half-plane.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

public lemma tip : ReturnJet.finiteCritical (-2) ∧ (-2:ℂ) ∈ exceptional := by
  apply ReturnJet.opposite (i:=1) (j:=1)
  · norm_num [point,iterate_succ_apply,quad]
  · exact one_pos
  · norm_num [point,quad]

public theorem uniform (a : 0 < δ) :
    ∃ N, ∀ᶠ c in 𝓝 (-2:ℂ), c ∈ exceptional →
      ∀ n ≥ N, HasLevel c (n+1) → (∀ i < n, δ ≤ ‖critical i c‖) → Close c n := by
  have v : (-2:ℂ) ∉ centers := fun t ↦ tip.2.2 (centers_subset t)
  have w : 0 < δ/5 := by positivity
  obtain ⟨N,k⟩ := near tip.1 v w
  obtain ⟨T,l⟩ := shrink w
  refine ⟨max N T,?_⟩
  filter_upwards [k,l] with c h g m n d u t
  obtain ⟨U,V,s⟩ := u
  apply h m n (by omega) _ (Clear.of_level s w _ _)
  · exact fun z hz ↦ (g _ (by omega) U V s z hz).le
  · intro i hi
    linarith [t i hi]

@[expose] public def right (c : ℂ) (n : ℕ) :=
  ∀ j, 0 < j → j < n → -1 ≤ (critical j c).re

public lemma separated (v : Narrow c) (h : right c n) (k : ‖critical n c‖ ≤ 1) :
    ∀ i < n, 1/2 ≤ ‖critical i c‖ := by
  intro i l
  have a : -1 ≤ (critical (i+1) c).re := by
    rcases (show i+1 ≤ n from l).eq_or_lt with e|e
    · rw [show i+1=n from e]
      linarith [neg_le_abs (critical n c).re,Complex.abs_re_le_norm (critical n c)]
    · exact h _ (by omega) e
  have b : critical (i+1) c = (critical i c)^2 + c := rfl
  rw [b,Complex.add_re] at a
  have d := (le_abs_self ((critical i c)^2).re).trans (Complex.abs_re_le_norm _)
  rw [norm_pow] at d
  nlinarith [abs_lt.mp v.near,norm_nonneg (critical i c)]

public theorem excursion :
    ∃ N, ∀ᶠ c in 𝓝 (-2:ℂ), c ∈ exceptional →
      ∀ n ≥ N, HasLevel c (n+1) → right c n →
        ∃ C : ↑components, period C = n+1 ∧
          dist c (central C).val^2*π ≤ 4608^2 * volume.real C.val := by
  obtain ⟨N,k⟩ := uniform (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨T,l⟩ := shrink one_pos
  refine ⟨max N T,?_⟩
  filter_upwards [k,l,narrow] with c h g y e n d u r
  refine Expansion.area (h e n (by omega) u (separated y r ?_))
  obtain ⟨U,V,s⟩ := u
  rw [← zero_start]
  exact (g (n+1) (by omega) U V s _ (Level.advance s.critical)).le

public theorem obstruction (a : 0 < δ) :
    ∃ N, ∀ᶠ c in 𝓝 (-2:ℂ), c ∈ exceptional →
      ∀ n ≥ N, HasLevel c (n+1) → ¬ Close c n →
        ∃ i < n, ‖critical i c‖ < δ := by
  obtain ⟨N,u⟩ := uniform a
  refine ⟨N,?_⟩
  filter_upwards [u] with c k e n d h t
  by_contra! v
  exact t (k e n d h v)

end
end MandelbrotArea.Periods.Renorm.Tip
