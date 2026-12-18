module

public import MandelbrotArea.RescaleRetreatCutoff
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
# Fixed-multiple gains require chains at arbitrarily earlier cutoffs
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- The need for a chain persists even when all precritical points
from the last m generations are omitted. -/
public theorem prior (m : ℕ) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ) {φ : ℝ → ℝ}
    (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B → L*‖critical n c‖ ≤ 1 →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ A, 1 ≤ A ∧ A ≤ L ∧ Wall c n (n-m) B A (φ A) := by
  let P := fun (c : ℂ) (n : ℕ) (L : ℝ) ↦ c ∉ MandelbrotArea.M ∨ n ≤ m ∨
    1 < L*‖critical n c‖ ∨ ∃ A, 1 ≤ A ∧ A ≤ L ∧ Wall c n (n-m) B A (φ A)
  have Y : Crowd.Criterion B P := by
    constructor
    · rintro c n L K (w|w|w|⟨A,a,g,f⟩) v
      · exact Or.inl w
      · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inr (Or.inl (w.trans_le (mul_le_mul_of_nonneg_right v (norm_nonneg _)))))
      exact Or.inr (Or.inr (Or.inr ⟨A,a,g.trans v,f⟩))
    intro A a
    obtain ⟨C,R,t,d,H⟩ := cutoff m b a (q _ a) (u _ a)
    have v := one_pos.trans_le scale_one
    refine ⟨max A (1/R),1+C*(256*scaleCost*B^2),a.trans (le_max_left _ _),
      le_add_of_nonneg_right (by positivity),?_⟩
    intro c n s h f z e
    unfold P at f
    push Not at f
    obtain ⟨g,l',w,j⟩ := f
    have W : ‖critical n c‖ ≤ R := by
      have G := (mul_le_mul_of_nonneg_right (le_max_right A (1/R)) (norm_nonneg _)).trans w
      rwa [one_div,inv_mul_le_iff₀ d,mul_one] at G
    have D := H ⟨g,s⟩ h l' W (j A a (le_max_left _ _)) z e
    have J := PhaseTube.shielded_slope s b h
    rw [critical_step] at J
    have X := dist_triangle ((quad c)^[n] z) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at X
    have K := mul_le_mul_of_nonneg_left J (show 0 ≤ C*‖critical n c‖ by positivity)
    linarith only [X,D,K,show 0 ≤ C*‖critical n c‖^2*‖dyn c n‖ by positivity]
  obtain ⟨L,v,G⟩ := Y.multiples l b p
  refine ⟨L,v,?_⟩
  intro c s f
  filter_upwards [G s f,eventually_gt_atTop m] with n H y
  intro h w z
  exact (((H h z).resolve_left (not_not.mpr s.1)).resolve_left y.not_ge).resolve_left w.not_gt

public theorem prior_ir (s : InfiniteReturns c) (f : ¬Ample c) (m : ℕ) (l : 0 < k)
    (b : 1 ≤ B) (p : 0 < δ) {φ : ℝ → ℝ}
    (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n in atTop, Shielded c n B →
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
      ∃ A, 1 ≤ A ∧ A ≤ L ∧ Wall c n (n-m) B A (φ A) := by
  obtain ⟨L,v,H⟩ := prior m l b p q u
  refine ⟨L,v,?_⟩
  filter_upwards [H s.exceptional_mem f,shrinking s b (show 0 < 1/L by positivity)] with n y z
  exact fun h ↦ y h ((le_div_iff₀' (one_pos.trans_le v)).mp (z h))

public theorem prior_coverage (s : InfiniteReturns c) (m : ℕ) (l : 0 < k) (b : 1 ≤ B)
    (p : 0 < δ) {φ : ℝ → ℝ} (q : ∀ A, 1 ≤ A → 0 < φ A) (u : ∀ A, 1 ≤ A → φ A ≤ 1)
    (h : ∀ L : ℝ, 1 ≤ L → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ A, 1 ≤ A → A ≤ L → ¬Wall c n (n-m) B A (φ A)) : Ample c := by
  by_contra f
  obtain ⟨L,t,F⟩ := prior_ir s f m l b p q u
  obtain ⟨_,⟨v,y,w⟩,z⟩ := ((h L t).and_eventually F).exists
  obtain ⟨A,a,g,e⟩ := z v y
  exact w _ a g e

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
