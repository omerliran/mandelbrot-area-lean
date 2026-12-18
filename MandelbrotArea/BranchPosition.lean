module

public import MandelbrotArea.SparseTravel
public import MandelbrotArea.ContactLocation
public import MandelbrotArea.CuspMultiplier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform location of a moving preimage relative to all earlier preimages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages

@[expose] public def Near (c x : ℂ) (n : ℕ) (B : ℝ) :=
  ∀ y, Earlier c n y → dist x y ≤ B * dist c y

public lemma Near.contact (c : ℂ) (n : ℕ) : Near c c n 1 := fun _ _ ↦ by rw [one_mul]

public theorem near_travel (L : ℝ) (u : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x y : ℂ} {R D r : ℝ} {n : ℕ} {g : ℂ → ℂ},
    0 < D → r + 6*D ≤ R → r ≤ D*L → clear a R n → Pull a R n g →
    x ∈ closedBall a r → y ∈ closedBall a r → Near x (g x) n B → Near y (g y) n K := by
  obtain ⟨q,s⟩ := capacity (L+5) width_pos
  obtain ⟨K,b,j⟩ := FewHits.across (q+q) L u
  refine ⟨K,b,?_⟩
  rintro a x y R D r n g p l m h t v w e z ⟨i,k,o⟩
  have sub : closedBall a r ⊆ ball a R := closedBall_subset_ball (by linarith)
  obtain ⟨Y,d,rfl⟩ := Punctures.extend h (sub w) k.le o
  have f (z) (v : z ∈ ball a R) : g z ≠ Y z :=
    fun u ↦ depth_lt h v k le_rfl (d.ends _ v) (by rw [← u]; exact t.ends _ v)
  have q' := ratio_hits s p (r:=r+5*D) (by linarith) (by linarith) h k.le d t f
  have nz (z) (v : z ∈ ball a (r+5*D)) : Graphs.relative id Y g z ≠ 0 := by
    have i := ball_subset_ball (by linarith : r+5*D ≤ R) v
    exact div_ne_zero (sub_ne_zero.mpr (d.ne h k z i).symm) (sub_ne_zero.mpr (f z i))
  have base : 1 ≤ B * ‖Graphs.relative id Y g x‖ := by
    rw [Graphs.relative,id_eq,norm_div,← mul_div_assoc,le_div_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr (f x (sub v)))),one_mul,← dist_eq_norm,
      ← dist_eq_norm]
    exact e _ ⟨i,k,d.ends _ (sub v)⟩
  have a' := j q' nz p le_rfl m v w base
  rwa [Graphs.relative,id_eq,norm_div,← mul_div_assoc,le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (f y (sub w)))),one_mul,← dist_eq_norm,
    ← dist_eq_norm] at a'

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
