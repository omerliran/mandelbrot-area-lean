module

public import MandelbrotArea.RimReturnGapHullWindow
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
# Every circle through the critical value enclosing an inaccessible point meets the last roots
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

public lemma ring_hit (p : 0 < R) (t : 2*R ≤ T*r^2) (o : dist c a = R)
    (m : dist y a ≤ R) (h : ∀ S : Set ℂ, Last c n r T η S → y ∉ solid S) :
    ∃ x ∈ sphere a R, ∃ z : ℂ, (quad c)^[n] z = 0 ∧ dist x z < η*r^2 := by
  by_contra! J
  apply h (sphere a R) ⟨mem_sphere.mpr o,isPreconnected_sphere (by simp) a R,?_,J⟩
  · intro f d M _ v
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      d.diffContOnCl (fun _ b ↦ v _ (frontier_ball_subset_sphere b))
      (by rw [closure_ball a p.ne'];exact mem_closedBall.mpr m)
  intro z v
  rw [mem_closedBall]
  linarith only [dist_triangle_right z c a,mem_sphere.mp v,o,t]

public lemma projection (v : ℂ) (e : x ≠ c)
    (o : dist x (c+v) = dist c (c+v)) : (v/(x-c)).re = 1/2 := by
  rw [dist_eq_norm,dist_eq_norm,← sub_sub,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg] at o
  have E : ‖1 - v/(x-c)‖ = ‖v/(x-c)‖ := by
    rw [← div_self (sub_ne_zero.mpr e),← sub_div,norm_div,norm_div,o]
  have a := congrArg (· ^ 2) E
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,map_one,one_mul,Complex.conj_re] at a
  linarith only [a]

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
