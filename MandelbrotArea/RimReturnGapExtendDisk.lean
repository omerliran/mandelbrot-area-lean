module

public import MandelbrotArea.RimReturnGapExtendDouble
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Boundary control and derivative for a small displacement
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Disk (c z : ℂ) (q : ℕ) (L a ε : ℝ) :=
  ∀ w ∈ closedBall z (a*L^2), dist ((quad c)^[q] w) w ≤ ε*L^2

public lemma Disk.center (d : Disk c z q L α ε) (a : 0 < α) :
    dist ((quad c)^[q] z) z ≤ ε*L^2 :=
  d _ (mem_closedBall_self (by positivity))

public lemma Disk.mono (d : Disk c z q L α ε) (b : ε ≤ θ)
    (r : β ≤ α) : Disk c z q L β θ := by
  intro w u
  exact (d _ (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right r (sq_nonneg L)) u)).trans
    (mul_le_mul_of_nonneg_right b (sq_nonneg _))

public lemma Disk.slope (d : Disk c z q L α θ) (p : 0 < L) (a : 0 < α)
    (t : 2*θ ≤ α) : ‖mulAt c z q‖ ≤ 2 := by
  let f := fun w ↦ (quad c)^[q] w-w
  have V : ∀ w ∈ closedBall z (α*L^2), ‖f w‖ ≤ θ*L^2 := by
    intro w h
    unfold f
    rw [← dist_eq_norm]
    exact d w h
  have M : MapsTo f (ball z (α*L^2)) (closedBall (f z) (2*θ*L^2)) := by
    intro w h
    rw [mem_closedBall,dist_eq_norm]
    linarith only [V _ (ball_subset_closedBall h),V _ (mem_closedBall_self (by positivity)),
      norm_sub_le (f w) (f z)]
  have W : AnalyticOnNhd ℂ f (ball z (α*L^2)) :=
    ((iterate_entire c q).sub analyticOnNhd_id).mono (subset_univ _)
  have X := Complex.norm_deriv_le_div_of_mapsTo_ball W.differentiableOn M (by positivity)
  have B : ‖deriv f z‖ ≤ 1 := X.trans ((div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg L)]))
  have E : deriv f z = mulAt c z q-1 :=
    ((state c z q).2.sub (hasDerivAt_id z)).deriv
  rw [E] at B
  linarith only [B,norm_sub_norm_le (mulAt c z q) 1,norm_one (α:=ℂ)]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
