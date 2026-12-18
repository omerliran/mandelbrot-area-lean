module

public import MandelbrotArea.RescaleSpacing
public import MandelbrotArea.FoldFamilies
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Coverage from an exclusion of long chains at clusters of centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts Contacts.Folds Cluster

/-- Centers exhibiting a chain of k transitions at a common base point. -/
@[expose] public def region (c : ℂ) (H : ↑components) (δ B : ℝ) (k : ℕ) :=
  {x ∈ ball c ((1+δ/2)*dist c (central H).val) |
    FirstHit x (period H-1) ∧ Pattern x (period H-1) B k}

public theorem grouped (b : 144 ≤ B) (k : ℕ) (e : 0 < ε) (p : 0 < δ) (q : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting → Gap c H δ →
      Grouped (Concentrated c H δ 0 0 0) (η*dist c (central H).val) (q+1) →
        Grouped (region c H δ B k) (ε*dist c (central H).val) q := by
  have w : 0 < Preimages.cost (factor B k) := one_pos.trans_le (cost_large (factor_one b k))
  let η := min ε (δ/2 / Preimages.cost (factor B k))
  refine ⟨η,by unfold η; positivity,?_⟩
  rintro c H u s ⟨I,t,h,g⟩
  let d := dist c (central H).val
  have o : 0 < d := center_dist_pos u H
  refine ⟨I,by omega,?_,fun _ i _ j ↦ (g _ i _ j).trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) o.le)⟩
  intro x i
  have a := h x i
  refine ⟨a.1,a.2.1,?_⟩
  obtain ⟨y,j,f⟩ := companion (by omega : 1 < I.card) x
  have l : ball x (δ/2*d) ⊆ ball c ((1+δ)*d) := ball_subset_ball' (by
    have y : dist x c < (1+δ/2)*d := mem_ball.mp a.1
    linarith only [y])
  have r := (g _ j _ i).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) o.le)
  rw [div_mul_eq_mul_div,lt_div_iff₀' w] at r
  exact close_pair (by positivity : 0 < δ/2*d) (fun _ e ↦ s.2 _ (l e)) a.2.1.hit
    (h y j).2.1.hit f b r

public theorem coverage (o : c ∉ attracting) (p : 0 < δ) (e : 0 < ε)
    (b : 144 ≤ B) (h : 0 < A) (q k : ℕ)
    (u : ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ Gap c H δ ∧
      ‖dyn c (period H)‖ ≤ A ∧ ¬Grouped (region c H δ B k)
        (ε*dist c (central H).val) q) :
    Ample c := by
  obtain ⟨η,m,t⟩ := grouped b k e p q
  apply many_coverage o p m (le_refl 0) h 0 (q+1) 0
  exact u.mono fun _ ⟨H,z,s,d,w⟩ ↦ ⟨H,z,s,d,fun v ↦ w (t o s v)⟩

public theorem records :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      (Ample c ∨ ∀ δ ε B : ℝ, 0 < δ → 0 < ε → 144 ≤ B → ∀ q k : ℕ,
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Gap c H δ →
          Grouped (region c H δ B k) (ε*dist c (central H).val) q) := by
  obtain ⟨A,v,h⟩ := frequent_low
  refine ⟨A,v,fun c s ↦ ⟨h c s,or_iff_not_imp_left.mpr ?_⟩⟩
  intro z δ ε B p e b q k
  by_contra! t
  apply z
  exact coverage s.exceptional_mem.2 p e b (one_pos.trans_le v) q k
    (t.mono fun _ ⟨r,H,w,u,j⟩ ↦ ⟨H,w.ge,u,by rw [w]; exact r.bounded,j⟩)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
