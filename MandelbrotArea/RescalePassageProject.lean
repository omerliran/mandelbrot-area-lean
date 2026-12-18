module

public import MandelbrotArea.RescalePassageLine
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
# All linear projections of the earlier parameter centers after inversion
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

@[expose] public def Projects (c y : ℂ) (n : ℕ) (ε : ℝ) :=
  ∀ (u : ℂ) (τ : ℝ), ‖u‖ ≤ 1 → ε ≤ τ → τ ≤ u.re →
    ∃ z : ℂ, (∃ j < n, critical j z = 0) ∧ |(u*(y-c)/(z-c)).re - τ| < ε

public theorem projections (s : c ∈ exceptional) (f : ¬Ample c) (v : c ∈ closure centers)
    (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (t : ε ≤ 1) :
    ∀ᶠ n in atTop, Shielded c n B → ∀ y : ℂ, (∃ i ≤ n, critical i y = 0) →
      dist y c ≤ A*proximity c (n-1) → Projects c y n ε := by
  let η := ε/(2*A)
  have X := one_pos.trans_le a
  have g : 0 < η := by unfold η;positivity
  have k : 2*η ≤ 1 := by
    have H : η ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*A)).mpr (by linarith only [a,t])
    linarith
  let L := A/ε/η
  have l : 1 ≤ L := (one_le_div g).mpr ((show η ≤ 1 by linarith).trans
    ((one_le_div q).mpr (t.trans a)))
  filter_upwards [shorter s f v b l,eventually_gt_atTop (0:ℕ)] with n H hn
  intro h y e w u τ d i j
  let r := proximity c (n-1)
  have p : 0 < r := proximity_pos s.2 _
  have E : y ≠ c := by
    rintro rfl
    obtain ⟨i,_,x⟩ := e
    exact LocalSize.no_zero s.2 i x
  have J : ‖u‖ * dist y c ≤ A*r := (mul_le_of_le_one_left dist_nonneg d).trans w
  have M : A*r ≤ L*(η*r)*τ := by
    unfold L
    rw [← mul_assoc,div_mul_cancel₀ _ g.ne']
    exact (show A*r = A/ε*r*ε by field_simp).le.trans
      (mul_le_mul_of_nonneg_left i (by positivity))
  obtain ⟨x,z,⟨l,t',e'⟩,m,o⟩ := line (q.trans_le i) j E J M e (fun _ ↦ H h (mul_pos g p))
  have w' : r ≤ 1*dist z c := by
    rw [one_mul]
    exact le_of_not_gt fun g ↦ gap_clear c (n-1) z (mem_ball.mpr g) _ (by omega) e'
  have W : dist (u*(y-c)+c) c ≤ A*r := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,← dist_eq_norm];exact J
  obtain ⟨x₀,D⟩ := PhaseHull.close p a le_rfl g W w' m (by simpa using k)
  rw [add_sub_cancel_right,o x₀,abs_sub_comm] at D
  exact ⟨z,⟨l,t',e'⟩,D.trans_le (le_of_eq (by unfold η;field_simp))⟩

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
