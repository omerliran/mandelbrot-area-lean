module

public import MandelbrotArea.RescaleSuffixTubeRange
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
# A chain before arbitrary final excursions under the derivative test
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

/-- Where normalized growth is large, earlier chains can be forced
simultaneously through every truncation with the stated final gap. -/
public theorem common (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C M : ℝ, 1 ≤ C ∧ 0 < M ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → Shielded c n B →
      dist y c = A*‖critical n c‖^2 → C*‖critical n c‖ < ‖(quad c)^[n] y‖ →
      LinkedRoots c y n B ε ∧ ∀ k d, M*‖critical n c‖^2*‖dyn c n‖ < d →
        Excursion c n k d → Retreat.Linked c y n k B ε := by
  obtain ⟨K,_,W⟩ := Retreat.terminal b a q u
  have t : 1 ≤ 3*A := by linarith only [a]
  obtain ⟨C,o,H⟩ := range b t (by positivity : 0 < ε/(4*B))
    ((div_le_one (by positivity)).mpr (by linarith only [u,b]))
  have v := one_pos.trans_le scale_one
  let L := 1+C*(256*scaleCost*B^2)
  have l : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have w := Gap.price_pos
  refine ⟨max K L,16*Gap.price*C,l.trans (le_max_right _ _),by positivity,?_⟩
  intro c y n s h V X
  have r := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))
  refine ⟨W s h V ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt X),?_⟩
  intro k D e a'
  by_contra f
  obtain ⟨S,J,w⟩ := Retreat.bypass b q u s h (a'.1.trans (Nat.le_succ _))
    ((div_le_self r.le b).trans ((le_mul_of_one_le_left r.le a).trans V.ge)) V.le f
  have D := H s h rfl (by linarith only [e] : 16*Gap.price*(C*‖critical n c‖^2*‖dyn c n‖) < D) a' J w
  have Y := PhaseTube.shielded_slope s b h
  rw [critical_step] at Y
  have P := dist_triangle ((quad c)^[n] y) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at P
  apply X.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  unfold L
  linarith only [P,D,mul_le_mul_of_nonneg_left Y (show 0 ≤ C*‖critical n c‖ by positivity),
    show 0 ≤ C*‖critical n c‖^2*‖dyn c n‖ by positivity]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
