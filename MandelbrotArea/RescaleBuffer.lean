module

public import MandelbrotArea.RescaleCoverage
public import MandelbrotArea.BranchPosition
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
# A uniform neighborhood of contacting preimages in the dynamical plane
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky Contacts

public lemma invert_hits (w : FewHits f a R n) (p : ∀ z ∈ ball a R, f z ≠ 0) :
    FewHits (fun z ↦ (f z)⁻¹) a R n := by
  obtain ⟨I,l,h⟩ := w.hits
  refine ⟨fun z m ↦ (w.ana z m).inv (p z m),I,l,fun z m u ↦ h z m ?_⟩
  simpa using u

/-- A preimage which contacts the diagonal in the interior of the
parameter disk stays a definite distance from all earlier preimages,
measured at the original parameter. -/
public theorem buffer (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a x y : ℂ} {R D r : ℝ} {n : ℕ} {g : ℂ → ℂ},
    0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*K → clear a R n → Pull a R n g →
    x ∈ closedBall a r → g x = x → Earlier a n y → dist a y ≤ C * dist (g a) y := by
  obtain ⟨q,s⟩ := capacity (K+5) Contacts.width_pos
  obtain ⟨C,b,j⟩ := FewHits.across (q+q) K (le_refl 1)
  refine ⟨C,b,?_⟩
  rintro a x y R D r n g p o l m h t v e ⟨i,k,u⟩
  have w : a ∈ closedBall a r := mem_closedBall_self o.le
  have sub : closedBall a r ⊆ ball a R := closedBall_subset_ball (by linarith)
  obtain ⟨Y,d,rfl⟩ := Punctures.extend h (sub w) k.le u
  have f (z) (v : z ∈ ball a R) : g z ≠ Y z :=
    fun u ↦ depth_lt h v k le_rfl (d.ends _ v) (by rw [← u]; exact t.ends _ v)
  have q' := ratio_hits s p (r:=r+5*D) (by linarith) (by linarith) h k.le d t f
  have nz (z) (v : z ∈ ball a (r+5*D)) : Graphs.relative id Y g z ≠ 0 := by
    have i := ball_subset_ball (by linarith : r+5*D ≤ R) v
    exact div_ne_zero (sub_ne_zero.mpr (d.ne h k z i).symm) (sub_ne_zero.mpr (f z i))
  have base : 1 ≤ 1 * ‖(Graphs.relative id Y g x)⁻¹‖ := by
    have i := sub_ne_zero.mpr (f x (sub v))
    rw [e] at i
    rw [Graphs.relative,id_eq,e,div_self i,inv_one,norm_one,one_mul]
  have a' := j (invert_hits q' nz) (fun z v ↦ inv_ne_zero (nz z v)) p le_rfl m v w base
  rwa [Graphs.relative,id_eq,inv_div,norm_div,← mul_div_assoc,le_div_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (d.ne h k a (sub w)).symm)),one_mul,← dist_eq_norm,
    ← dist_eq_norm] at a'

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
