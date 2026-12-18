module

public import MandelbrotArea.RescaleRetreatEscape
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
# Precritical branch families from weak derivatives at protected returns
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

/-- A derivative threshold alone forces as many branches as prescribed.
All centers remain within eighteen times the squared return distance. -/
public theorem low_disks (b : 1 ≤ B) (N : ℕ) :
    ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → Shielded c n B → ‖dyn c (n+1)‖ ≤ K →
      ∃ F : Fin N → ℂ, Crowd.Disks c n N (σ*‖critical n c‖^2) (18*‖critical n c‖^2) F := by
  obtain ⟨σ,ε,o,j,q,u,v,w,d⟩ := Crowd.choice N b (by norm_num : (1:ℝ) ≤ 2*8+2)
  obtain ⟨C,_,H⟩ := terminal b (by norm_num : (1:ℝ) ≤ 8) q u
  obtain ⟨K,k,W⟩ := escape b C
  refine ⟨σ,K,o,k,?_⟩
  intro c n s h i
  obtain ⟨y,Y,X⟩ := outer s (by norm_num : (1:ℝ) ≤ 8) (W s h i)
  have V := Crowd.transfer s b h q u (H s h Y X)
  have G := Crowd.select s b (by norm_num : (1:ℝ) ≤ 8) le_rfl q o j v w d h V Y.le
  norm_num at G
  exact G

/-- One location works simultaneously for the terminal roots and the
roots remaining after deleting the specified number of final generations. -/
public theorem low_both (m : ℕ) (b : 1 ≤ B) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ exceptional → Shielded c n B → m < n → ‖critical n c‖ ≤ R →
      ‖dyn c (n+1)‖ ≤ K → ∃ y : ℂ, dist y c = 8*‖critical n c‖^2 ∧
        LinkedRoots c y n B ε ∧ Linked c y n (n-m) B ε := by
  obtain ⟨C,R,_,d,H⟩ := both m b (by norm_num : (1:ℝ) ≤ 8) q u
  obtain ⟨K,k,W⟩ := escape b C
  refine ⟨R,K,d,k,?_⟩
  intro c n s h i p e
  obtain ⟨y,Y,X⟩ := outer s.2 (by norm_num : (1:ℝ) ≤ 8) (W s.2 h e)
  exact ⟨y,Y,H s h i p Y X⟩

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
