module

public import MandelbrotArea.RimReturnGapHullLast
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform bounds on a thickening of the filled phase set
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Last.enlarge (g : Last c n r T η S) (e : z ∈ S) (p : 0 < η) (u : η ≤ 1) :
    Last c n r (T+1) (η/2) (S ∪ closedBall z (η/2*r^2)) := by
  have a := mul_le_mul_of_nonneg_right u (sq_nonneg r)
  refine ⟨Or.inl g.base,g.conn.union z e (mem_closedBall_self (by positivity))
    Metric.isPreconnected_closedBall,?_,?_⟩
  · rintro y (m|m)
    · exact closedBall_subset_closedBall (by linarith only [sq_nonneg r]) (g.size m)
    rw [mem_closedBall]
    linarith only [mem_closedBall.mp m,mem_closedBall.mp (g.size e),dist_triangle y z c,a,sq_nonneg r]
  rintro y (m|m) v E
  · linarith only [g.clear _ m v E, mul_nonneg p.le (sq_nonneg r)]
  linarith only [g.clear _ e v E,dist_triangle_left z v y,dist_comm y z,dist_comm y v,
    mem_closedBall.mp m]

public theorem inside (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      Last c n r T η S → x ∈ solid S →
      ∀ y ∈ ball x (η/2*r^2), ‖(quad c)^[n] y‖ ≤ C*r := by
  obtain ⟨C,o,H⟩ := last b (show 1 ≤ T+1 by linarith only [t])
    (half_pos q) (by linarith only [u])
  refine ⟨C,o,?_⟩
  intro c x n r S s h v g a y m
  have p : 0 < r := v.symm ▸ norm_pos_iff.mpr (LocalSize.no_zero s n)
  let F := fun z ↦ (quad c)^[n] (y-x+z)
  have D : Differentiable ℂ F :=
    fun z ↦ (state c (y-x+z) n).2.differentiableAt.comp z
      ((hasDerivAt_id' z).const_add (y-x)).differentiableAt
  have E : (quad c)^[n] y = F x := by unfold F;rw [sub_add_cancel]
  rw [E]
  apply a F D _ (by positivity)
  intro z l
  apply H s h v (g.enlarge l q u)
  right
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,← dist_eq_norm]
  exact (mem_ball.mp m).le

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
