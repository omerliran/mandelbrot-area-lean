module

public import MandelbrotArea.RescaleRetreatPrior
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
# A separated count at a cutoff before the return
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

/-- Separated precritical points of orders strictly less than j. -/
@[expose] public def Count (c : ℂ) (n j N : ℕ) (B A : ℝ) :=
  ∃ F : Fin N → ℂ, (∀ i, Earlier c j (F i) ∧ dist (F i) c ≤ (2*A+1)*‖critical n c‖^2) ∧
    ∀ i k, i ≠ k → ‖critical n c‖^2/B/((N:ℝ)+1)/2 < dist (F i) (F k)

public lemma count (s : c ∉ attracting) (b : 1 ≤ B)
    (h : Wall c n j B A (1/(4*((m:ℝ)+1)))) : Count c n j m B A := by
  obtain ⟨y,v,w⟩ := h
  have r := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))
  let d := ‖critical n c‖^2/B
  have p : 0 < d := div_pos r (one_pos.trans_le b)
  have a : ((m:ℝ)+1)*(d/((m:ℝ)+1)) ≤ d := le_of_eq (mul_div_cancel₀ _ (by positivity))
  have u : 4*(1/(4*((m:ℝ)+1))*d) ≤ d/((m:ℝ)+1) := le_of_eq (by field_simp)
  obtain ⟨F,f,g⟩ := Crowd.spread (by positivity) a u w
  refine ⟨F,fun i ↦ ⟨(f i).1,?_⟩,g⟩
  linarith only [mem_closedBall.mp (f i).2,dist_triangle (F i) y c,dist_comm c y,
    div_le_self r.le b,v]

/-- The requested count may grow arbitrarily fast with the radius.
The radius guaranteed by the conclusion can depend on that function. -/
public theorem counts (s : InfiniteReturns c) (f : ¬Ample c)
    (m : ℕ) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ) (N : ℝ → ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n in atTop, Shielded c n B →
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
      ∃ A, 1 ≤ A ∧ A ≤ L ∧ Count c n (n-m) (N A) B A := by
  obtain ⟨L,v,H⟩ := prior_ir s f m l b p (φ:=fun A ↦ 1/(4*((N A:ℝ)+1)))
    (fun _ _ ↦ by positivity) (fun A _ ↦ (div_le_one (by positivity)).mpr
      (by linarith only [Nat.cast_nonneg (α:=ℝ) (N A)]))
  refine ⟨L,v,?_⟩
  filter_upwards [H] with n h
  intro t g
  obtain ⟨A,a,k,j⟩ := h t g
  exact ⟨A,a,k,count s.exceptional_mem.2 b j⟩

public theorem count_coverage (s : InfiniteReturns c) (m : ℕ) (l : 0 < k)
    (b : 1 ≤ B) (p : 0 < δ) (N : ℝ → ℕ)
    (h : ∀ L : ℝ, 1 ≤ L → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ∀ A, 1 ≤ A → A ≤ L → ¬Count c n (n-m) (N A) B A) : Ample c := by
  by_contra f
  obtain ⟨L,t,F⟩ := counts s f m l b p N
  obtain ⟨_,⟨v,y,w⟩,z⟩ := ((h L t).and_eventually F).exists
  obtain ⟨A,a,g,e⟩ := z v y
  exact w _ a g e

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
