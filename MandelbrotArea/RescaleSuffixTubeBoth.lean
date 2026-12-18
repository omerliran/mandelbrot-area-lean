module

public import MandelbrotArea.RescaleSuffixTubeHull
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
# Two chains, one with variable cutoff, at the same point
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

/-- The circle, the required growth and the threshold on the return
distance are independent of k. In particular, one point works for
every qualifying final excursion at once. -/
public theorem both (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C R : ℝ, 1 ≤ C ∧ 0 < R ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∈ exceptional → Shielded c n B → ‖critical n c‖ ≤ R →
      dist y c = A*‖critical n c‖^2 → C*‖critical n c‖ < ‖(quad c)^[n] y‖ →
      LinkedRoots c y n B ε ∧ ∀ k d, 0 < d → ‖critical n c‖ ≤ d^2 →
        Excursion c n k d → Retreat.Linked c y n k B ε := by
  obtain ⟨K,_,W⟩ := Retreat.terminal b a q u
  have t : 1 ≤ 3*A := by linarith only [a]
  obtain ⟨C,R,o,d,H⟩ := reached b t (by positivity : 0 < ε/(4*B))
    ((div_le_one (by positivity)).mpr (by linarith only [u,b]))
  have v := one_pos.trans_le scale_one
  let L := 1+C*(256*scaleCost*B^2)
  have l : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨max K L,R,l.trans (le_max_right _ _),d,?_⟩
  intro c y n s h p V X
  have r := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s.2 n))
  refine ⟨W s.2 h V ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt X),?_⟩
  intro k D e i a'
  by_contra f
  obtain ⟨S,J,w⟩ := Retreat.bypass b q u s.2 h (a'.1.trans (Nat.le_succ _))
    ((div_le_self r.le b).trans ((le_mul_of_one_le_left r.le a).trans V.ge)) V.le f
  have D := H s h rfl e i a' p J w
  have Y := PhaseTube.shielded_slope s.2 b h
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
