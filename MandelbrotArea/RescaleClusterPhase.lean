module

public import MandelbrotArea.RescaleClusterEarlier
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
# A single generation of preimages crosses an annulus after a cumulative gain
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

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

@[expose] public def LinkedRoots (c y : ℂ) (n : ℕ) (B ε : ℝ) :=
  Crosses {z | (quad c)^[n] z = 0} y (dist c y - ‖critical n c‖^2/B)
    (dist c y + ‖critical n c‖^2/B) (ε * (‖critical n c‖^2/B))

public theorem roots (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) ∧ dist y c ≤ A*‖critical n c‖^2 ∧
            LinkedRoots c y n B ε := by
  obtain ⟨A,a,F⟩ := PhaseHull.window p b
  refine ⟨A,a,?_⟩
  intro c s f ε q t
  have g := one_pos.trans_le b
  let η := ε/(4*B)
  have o : 0 < η := by unfold η;positivity
  have u : η ≤ 1 := (div_le_one (by positivity : 0 < 4*B)).mpr (by linarith only [b,t])
  filter_upwards [F s f (by linarith only [a] : 1 ≤ 3*A) o u] with n H
  intro m h l w
  obtain ⟨y,⟨j,i,z⟩,v,G⟩ := H h l w
  have k : 0 < ‖critical n c‖^2/B :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))) g
  have r : ‖critical n c‖^2/B ≤ dist c y := by
    rw [dist_comm,div_le_iff₀' g]
    exact h j (i.trans l) y z
  refine ⟨y,⟨j,i,z⟩,v,?_⟩
  unfold LinkedRoots
  rw [show dist c y + ‖critical n c‖^2/B = 2*dist c y - (dist c y - ‖critical n c‖^2/B) by ring]
  refine far (mul_pos q k) (sub_nonneg.mpr r)
    (by linarith only [mul_le_mul_of_nonneg_right t k.le]) rfl ?_ ?_
  · intro z e
    rw [sub_sub_cancel,div_le_iff₀' g]
    exact h n le_rfl z e
  intro S _ x m J N
  refine G S ⟨m,x,J.trans (closedBall_subset_closedBall ?_),?_⟩
  · linarith only [dist_comm c y,v]
  intro x e z E
  rw [show η * ‖critical n c‖^2 = ε*(‖critical n c‖^2/B)/4 by unfold η;ring]
  exact N x e z E

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
