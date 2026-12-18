module

public import MandelbrotArea.RescaleRetreatCount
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
# A fixed phase radius with unbounded images on every sequence of improvements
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- A test subsequence of shielded improvements may be specified in
advance. One fixed radius suffices for all levels of growth. -/
public theorem large (s : c ∈ exceptional) (f : ¬Ample c) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ)
    {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n)
    (a : ∀ n, P n → Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop, P n ∧ ¬Bounded c n n A C := by
  by_contra F
  have U (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, P n → Bounded c n n ((j:ℝ)+1) C := by
    by_contra W
    apply F
    refine ⟨(j:ℝ)+1,le_add_of_nonneg_left (Nat.cast_nonneg _),?_⟩
    intro C t
    by_contra g
    apply W
    refine ⟨C,t,?_⟩
    filter_upwards [not_frequently.mp g] with n e u
    exact Classical.byContradiction fun m ↦ e ⟨u,m⟩
  choose V v H using U
  let Q := fun (z : ℂ) (n : ℕ) (L : ℝ) ↦
    ∃ j : ℕ, (j:ℝ) ≤ L ∧ ¬Bounded z n n ((j:ℝ)+1) (V j)
  have Z : Criterion B Q := by
    constructor
    · rintro _ _ _ _ ⟨j,d,w⟩ i
      exact ⟨j,d.trans i,w⟩
    intro A E
    obtain ⟨j,r⟩ := exists_nat_gt A
    refine ⟨j,V j,E.trans r.le,v j,?_⟩
    intro z n _ _ w y g
    have X : Bounded z n n ((j:ℝ)+1) (V j) :=
      Classical.byContradiction fun t ↦ w ⟨j,le_rfl,t⟩
    exact X _ (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (by linarith only [r]) (sq_nonneg _)) g)
  obtain ⟨L,_,G⟩ := Z.multiples l b p
  obtain ⟨m,r⟩ := exists_nat_gt L
  obtain ⟨n,e,Y,J⟩ := (h.and_eventually ((G s f).and
    ((eventually_all_finite (finite_Iic m)).mpr fun i _ ↦ H i))).exists
  obtain ⟨j,d,w⟩ := Y (a _ e).1 (a _ e).2
  have o : j ≤ m := by exact_mod_cast (d.trans r.le)
  exact w (J j o e)

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
