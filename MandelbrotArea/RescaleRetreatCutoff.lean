module

public import MandelbrotArea.RescaleRetreatAdvance
public import MandelbrotArea.RamifiedSmall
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# A normalized motion estimate after discarding any fixed terminal interval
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

public theorem cutoff (m : ℕ) (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ exceptional → Shielded c n B → m < n → ‖critical n c‖ ≤ R →
      ¬Wall c n (n-m) B A ε →
      ∀ z ∈ closedBall c (A*‖critical n c‖^2),
        dist ((quad c)^[n] z) (critical n c) ≤ C*‖critical n c‖^2*‖dyn c n‖ := by
  have t : 1 ≤ 3*A := by linarith only [a]
  obtain ⟨γ,R,g,k,d,F⟩ := advance_set m b t (by positivity : 0 < ε/(4*B))
  obtain ⟨C,o,H⟩ := reached b t g k
  refine ⟨C,R,o,d,?_⟩
  intro c n s h l y f z e
  have r := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  have p := sq_pos_of_pos r
  have G : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  rw [dist_eq_norm]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (G.sub (differentiable_const (critical n c))).diffContOnCl _
    (by rw [closure_ball c (mul_pos (one_pos.trans_le a) p).ne'];exact e :
      z ∈ closure (ball c (A*‖critical n c‖^2)))
  intro x i
  have V := mem_sphere.mp (frontier_ball_subset_sphere i)
  obtain ⟨S,J,w⟩ := bypass b q u s.2 h (by omega : n-m ≤ n+1)
    ((div_le_self p.le b).trans ((le_mul_of_one_le_left p.le a).trans V.ge)) V.le
    (fun w ↦ f ⟨x,V,w⟩)
  rw [Pi.sub_apply,← dist_eq_norm]
  exact H s.2 h rfl (F s h rfl y (by omega) (by omega) J) w

public lemma shrinking (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < R) :
    ∀ᶠ n in atTop, Shielded c n B → ‖critical n c‖ ≤ R := by
  obtain ⟨i,l,z,v,h⟩ := Ramified.small s (show 0 < Real.sqrt (R^2/B) by positivity)
  filter_upwards [eventually_ge_atTop i] with n y
  intro e
  have u := e (i-1) (by omega) (quad c z) (by
    rw [← iterate_succ_apply,show (i-1).succ = i by omega,h])
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at u
  have V := pow_le_pow_left₀ (norm_nonneg _) v.le 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀' (one_pos.trans_le b)] at V
  exact le_of_sq_le_sq (u.trans V) p.le

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
