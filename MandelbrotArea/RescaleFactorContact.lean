module

public import MandelbrotArea.RescaleFactorMultiple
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
# Uniform center estimate independent of all earlier derivatives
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

/-- No lower bound on a derivative, no depth separation, and no
assumption that c fails coverage. -/
public theorem contact (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a : ℂ} {n q : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (4*D) (n+1)) → Shielded c n B →
      a ∈ solid (band S D) → q ≤ n → critical q a = 0 →
      (∀ x ∈ solid (band S D), ∀ i < q, critical i x ≠ 0) →
      dist a c * ‖centerDerivative a q‖ ≤ M := by
  have f : 1 ≤ L+1 := by linarith only [l]
  obtain ⟨A,d,F⟩ := multiple l b
  obtain ⟨T,t,G⟩ := reach f d
  have r := d.trans t
  let C := 1+256*(1+T*(32*(L+1+1)*10^121))*T
  have u : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨(L+1)*(C*1),by positivity,?_⟩
  intro c a n q D S s p z g m y R h o j e X
  obtain ⟨i,k,W,_,Z⟩ := F s p z g m y R h o j e X
  have M := band_connected g D
  have P := band_clear R
  have Y := Circuit.room p (band_compact m D) o (fun x q ↦ by
    by_contra! w
    exact P x q a (mem_ball.mpr (by rw [dist_comm];linarith only [p,w])) _
      (Nat.lt_succ_of_le j) e)
  have V : q+1 ∣ i+1 := ⟨_,W⟩
  have Q := Nat.le_of_dvd (Nat.succ_pos i) V
  have J : 1 ≤ 1*‖dyn a ((i+1)%(q+1))‖ := by
    rw [Nat.mod_eq_zero_of_dvd V,show dyn a 0 = 1 from rfl,norm_one,one_mul]
  apply Span.Barrier.cost p f le_rfl u (Circuit.centered p (band_radius z) f o)
    ⟨e,X a o⟩ (Nat.le_of_succ_le_succ Q) J
  intro x w
  refine Y (sphere_subset_closedBall w) (fun a ↦ dyn a (i+1))
    (fun y ↦ (dyn_analytic y _).differentiableAt) _ (zero_le_one.trans u) ?_
  intro a q
  have E := G s p (band_radius z) M P k (contains p y) q Z
  have U : clear a D (n+1) := fun x t ↦ P a q x (ball_subset_ball (by linarith only [p]) t)
  exact (Span.Barrier.slope s p f (by rw [dist_comm];exact mem_closedBall.mp (band_radius z q))
    U r E k).trans (le_add_of_nonneg_left zero_le_one)

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
