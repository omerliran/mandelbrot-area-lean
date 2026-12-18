module

public import MandelbrotArea.RescalePassagePrepend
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
# Transport a terminal event back along any bounded chain of earlier-clear disks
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

public theorem chain (m : ℕ) (k : 1 ≤ K) (M : ℝ) (e : 0 < ε) :
    ∃ C T δ : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ 0 < δ ∧
      ∀ {c x : ℂ} {n j : ℕ} {D : ℝ} {S : Set ℂ}, 0 < D →
        (∀ y ∈ S, clear y (Circuit.width D) n) → x ∈ S → Circuit.linked S D c m x →
        Event x n D j K M ε → Event c n D (j+m) C T δ := by
  induction m generalizing K M ε with
  | zero =>
    refine ⟨K,max M 1,ε,k,le_max_right _ _,e,?_⟩
    intro c x n j D S _ _ _ l h
    change x = c at l
    subst x
    rcases h with h|⟨w,H,r,t,v⟩
    · exact Or.inl h
    exact Or.inr ⟨w,weaken H le_rfl (le_max_left _ _) le_rfl,r,t,v⟩
  | succ m ih =>
    obtain ⟨U,V,η,u,_,i,P⟩ := prepend k M e
    obtain ⟨C,T,δ,r,t,a,H⟩ := ih u V i
    refine ⟨C,T,δ,r,t,a,?_⟩
    intro c x n j D S p g b l h
    obtain ⟨y,d,q,w⟩ : ∃ y ∈ S, dist y x ≤ D ∧ Circuit.linked S D c m y := by
      rcases l with l|l
      · exact ⟨x,b,by simpa using p.le,l⟩
      exact l
    rw [show j + (m+1) = j+1+m by omega]
    exact H p g d w (P p (g _ d) q h)

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
