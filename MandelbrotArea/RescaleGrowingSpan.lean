module

public import MandelbrotArea.RescaleShieldTransport
public import MandelbrotArea.RescaleGuidedBlock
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
# A relative center distance estimate up to the first nearby preimage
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

open Ramified.Landing.FullPull.Gap

/-- A drop of fixed relative size after a shielded return implies
a precritical point in the complementary number of steps.
The statement includes the entire product of intervening ratios. -/
public theorem drop (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting → Shielded c n B →
      m ≤ n → (1+δ)*proximity c (n+1+m) ≤ proximity c n →
      ∃ z ∈ zeros c m, ∀ y ∈ zeros c n, dist z c ≤ C * dist y c := by
  obtain ⟨C,v,G⟩ := split_close p b
  refine ⟨C,v,?_⟩
  intro c n m s h q d
  let H := closest c (n+1+m)
  have e : period H ≤ n+1+m+1 := (closest_spec c _).1
  have r : n+1 < period H := by
    by_contra! u
    have j : proximity c n ≤ proximity c (n+1+m) := (closest_spec c n).2 H u
    linarith only [d,j,mul_pos p (proximity_pos s (n+1+m))]
  let i := period H-(n+2)
  have l : i ≤ m := by unfold i;omega
  have T : critical (n+1+i) (central H).val = 0 := by
    rw [show n+1+i = period H-1 by unfold i;omega]
    exact (central_hit H).hit
  have k : (1+δ)*dist (central H).val c ≤ proximity c n := by rw [dist_comm];exact d
  obtain ⟨z,t,y⟩ := G s (proximity_pos s n) (gap_clear c n) le_rfl (l.trans q)
    (by rintro z ⟨i,u,j⟩;exact h i u z j) k T
  exact ⟨z,⟨i,l,t⟩,y⟩

/-- A test on the original dynamical plane. The width m is arbitrary
and need not be fixed before selecting the return. -/
public theorem before (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting → Shielded c n B →
      m ≤ n → (∃ y ∈ zeros c n, ∀ z ∈ zeros c m, C * dist y c < dist z c) →
      proximity c n < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨C,v,u⟩ := drop p b
  refine ⟨C,v,?_⟩
  rintro c n m s h q ⟨y,t,g⟩
  by_contra! r
  obtain ⟨z,w,j⟩ := u s h q r
  exact (g z w).not_ge (j y t)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
