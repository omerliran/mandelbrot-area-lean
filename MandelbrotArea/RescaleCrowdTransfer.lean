module

public import MandelbrotArea.RescaleCrowdFast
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
# A chain consisting entirely of roots with large derivative and all their target disks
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

@[expose] public def Chain (c y : ℂ) (n : ℕ) (B ε : ℝ) :=
  Crosses {z | Fast c z n B ε} y (dist c y - unit c n B)
    (dist c y + unit c n B) (ε*unit c n B)

public theorem transfer (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B)
    (q : 0 < ε) (u : ε ≤ 1) (w : LinkedRoots c y n B ε) :
    Chain c y n B ε := by
  have t := (positive s b n).2
  exact retain (by linarith only [mul_le_mul_of_nonneg_right u t.le])
    (mul_pos q t).le (fun _ j ↦ fast s b h j) w

public theorem forced (p : 0 < δ) (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ y : ℂ, (∃ j ≤ m, (quad c)^[j] y = 0) ∧ dist y c ≤ A*‖critical n c‖^2 ∧
            Chain c y n B ε := by
  obtain ⟨A,a,G⟩ := roots p b
  refine ⟨A,a,?_⟩
  intro c s f ε q u
  filter_upwards [G s f q u] with n w
  intro m h l e
  obtain ⟨y,j,g,v⟩ := w h l e
  exact ⟨y,j,g,transfer s b h q u v⟩

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
