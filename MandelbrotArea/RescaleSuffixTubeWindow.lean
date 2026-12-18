module

public import MandelbrotArea.RescaleSuffixTubeCommon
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
# Early precritical chains at the radius of the original return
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

open ClusterPath

/-- Any prescribed relative gap can be used for the discarded part
if the terminal derivative is sufficiently small. -/
public theorem weak (b : 1 ≤ B) (q : 0 < ε) (u : ε ≤ 1) (p : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ‖dyn c (n+1)‖ ≤ K → ∃ y : ℂ, dist y c = 8*‖critical n c‖^2 ∧
        LinkedRoots c y n B ε ∧ ∀ j ≤ n,
          (∀ i, j ≤ i → i < n → (1+δ)*‖critical n c‖ ≤ ‖critical i c‖) →
            Retreat.Linked c y n j B ε := by
  obtain ⟨C,M,_,o,H⟩ := common b (by norm_num : (1:ℝ) ≤ 8) q u
  obtain ⟨K,k,W⟩ := Retreat.escape b C
  refine ⟨min K (δ/M),by positivity,?_⟩
  intro c n s h e
  obtain ⟨y,Y,X⟩ := Retreat.outer s (by norm_num : (1:ℝ) ≤ 8)
    (W s h (e.trans (min_le_left _ _)))
  obtain ⟨a,J⟩ := H s h Y X
  refine ⟨y,Y,a,?_⟩
  intro j i f
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have v := (le_div_iff₀' o).mp (e.trans (min_le_right _ _))
  rw [critical_step] at v
  apply J _ (δ*‖critical n c‖) _ ⟨i,fun m l g ↦ by simpa only [add_mul,one_mul] using f m l g⟩
  linarith only [mul_le_mul_of_nonneg_right v r.le,mul_pos p r]

/-- The radius A is fixed before the mesh is chosen. The excursion
factor depends on the mesh and stays uniform over all the visits. -/
public theorem gains (s : c ∈ exceptional) (f : ¬Ample c) (l : 0 < k)
    (b : 1 ≤ B) (p : 0 < δ) {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n)
    (a : ∀ n, P n → Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ T : ℝ, 1 ≤ T ∧
      ∃ᶠ n in atTop, P n ∧ ∃ y : ℂ, dist y c = A*‖critical n c‖^2 ∧
        LinkedRoots c y n B ε ∧ ∀ j ≤ n,
          (∀ i, j ≤ i → i < n → T*‖critical n c‖ ≤ ‖critical i c‖) →
            Retreat.Linked c y n j B ε := by
  obtain ⟨A,t,G⟩ := Crowd.large s f l b p h a
  obtain ⟨L,d,W⟩ := FoldScale.uniform b
  refine ⟨A,t,?_⟩
  intro ε q u
  obtain ⟨C,M,o,e,H⟩ := common b t q u
  refine ⟨1+2*M*L,le_add_of_nonneg_right (by positivity),?_⟩
  apply (G C o).mono
  rintro n ⟨v,w⟩
  obtain ⟨y,Y,X⟩ := Retreat.outer s.2 t w
  have Z := (a _ v).1
  obtain ⟨Q,J⟩ := H s.2 Z Y X
  refine ⟨v,y,Y,Q,?_⟩
  intro j i F
  have r := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  apply J _ (2*M*L*‖critical n c‖) _ ⟨i,fun m l g ↦ by simpa only [add_mul,one_mul] using F m l g⟩
  linarith only [mul_le_mul_of_nonneg_left (W s.2 Z).2
    (show 0 ≤ M*‖critical n c‖ by positivity),show 0 < M*L*‖critical n c‖ by positivity]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
