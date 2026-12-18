module

public import MandelbrotArea.RescaleRetreatShield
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
# A precritical chain below a prescribed cutoff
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

/-- A chain of roots of strictly smaller order than k. The length scale
and step bound are set at the possibly later time n. -/
@[expose] public def Linked (c y : ℂ) (n k : ℕ) (B ε : ℝ) :=
  Crosses {z | Earlier c k z} y (dist c y - ‖critical n c‖^2/B)
    (dist c y + ‖critical n c‖^2/B) (ε * (‖critical n c‖^2/B))

public lemma bypass (b : 1 ≤ B) (q : 0 < ε) (u : ε ≤ 1) (s : c ∉ attracting)
    (h : Shielded c n B) (o : k ≤ n+1)
    (z : ‖critical n c‖^2/B ≤ dist y c) (m : dist y c ≤ A*‖critical n c‖^2)
    (f : ¬Linked c y n k B ε) :
    ∃ S, Clear c k ‖critical n c‖ (3*A) (ε/(4*B)) S ∧ y ∈ solid S := by
  have g := one_pos.trans_le b
  have D := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))) g
  rw [dist_comm] at z
  by_contra! X
  apply f
  unfold Linked
  rw [show dist c y + ‖critical n c‖^2/B = 2*dist c y - (dist c y - ‖critical n c‖^2/B) by ring]
  refine far (mul_pos q D) (sub_nonneg.mpr z)
    (by linarith only [mul_le_mul_of_nonneg_right u D.le]) rfl ?_ ?_
  · rintro v ⟨i,l,j⟩
    rw [sub_sub_cancel,div_le_iff₀' g]
    exact h i (by omega) v j
  intro S _ x P J M
  apply X S
  refine ⟨P,x,?_⟩
  intro a e
  refine ⟨by linarith only [dist_comm c y,m,mem_closedBall.mp (J e)],?_⟩
  intro v V
  rw [show ε/(4*B) * ‖critical n c‖^2 = ε*(‖critical n c‖^2/B)/4 by ring]
  exact M a e v V

/-- Every point without an earlier chain satisfies a normalized
first-derivative estimate, even if it is a terminal root. -/
public theorem offset (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ‖critical n c‖^2/B ≤ dist y c → dist y c ≤ A*‖critical n c‖^2 →
      ¬Linked c y n n B ε →
      dist ((quad c)^[n] y) (critical n c) ≤ C*‖critical n c‖^2*‖dyn c n‖ := by
  obtain ⟨C,t,H⟩ := reached b (by linarith only [a] : 1 ≤ 3*A)
    (show 0 < ε/(4*B) by positivity) ((div_le_one (by positivity)).mpr (by linarith only [u,b]))
  refine ⟨C,t,?_⟩
  intro c y n s h v w f
  obtain ⟨S,g,e⟩ := bypass b q u s h (Nat.le_succ _) v w f
  exact H s h rfl g e

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
