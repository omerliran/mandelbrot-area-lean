module

public import MandelbrotArea.RimReturnGapHullChain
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
# Enclosed preimages and the no-attractor disk estimate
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

public theorem height (s : c ∉ attracting) (p : 0 < R) (l : j ≤ n)
    (v : x ∈ solid S) (e : (quad c)^[j] x = 0)
    (b : ∀ z ∈ S, ‖(quad c)^[n] z‖ ≤ R) :
    ∃ z ∈ S, ‖(quad c)^[j] z‖ ≤ 12*R := by
  by_contra! t
  have Q : 0 ∈ solid ((quad c)^[j] '' S) := by
    rw [← e]
    exact Envelope.image (fun _ ↦ (state c _ j).2.differentiableAt) (mapsTo_image _ _) v
  have w : ∀ z ∈ (quad c)^[j] '' S, 12*R ≤ dist z 0 := by
    rintro _ ⟨z,h,rfl⟩
    rw [dist_zero_right];exact (t _ h).le
  have H : ∀ z ∈ (quad c)^[j] '' S, ‖(quad c)^[n-j] z‖ ≤ R := by
    rintro _ ⟨z,h,rfl⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel l];exact b _ h
  apply s (mem_iUnion.mpr ⟨n-j,disk_attracts (z:=0) (r:=2*R) (R:=3*R)
    (by positivity) (by linarith only [p]) ?_⟩)
  intro y h
  exact mem_closedBall_zero_iff.mpr (Envelope.local_bound Q w (by positivity)
    (by linarith only [mem_ball.mp h]) (fun _ ↦ (state c _ _).2.differentiableAt) p.le H)

public lemma derivative_bound (v : x ∈ solid S) (e : (quad c)^[j] x = 0)
    (b : ∀ z ∈ S, ‖(quad c)^[j] z‖ ≤ R) (p : 0 < r) (q : 0 < R)
    (w : ∀ z ∈ S, r ≤ dist z x) :
    ‖mulAt c x j‖ ≤ R/r := by
  have F : Differentiable ℂ ((quad c)^[j]) := fun _ ↦ (state c _ j).2.differentiableAt
  have U : Differentiable ℂ (dslope ((quad c)^[j]) x) :=
    fun z ↦ (F.analyticAt z).dslope.differentiableAt
  rw [mulAt,← (state c x j).2.deriv,← dslope_same]
  apply v _ U _ (by positivity)
  intro z h
  rw [le_div_iff₀ p]
  apply le_trans (mul_le_mul_of_nonneg_left (w _ h) (norm_nonneg _))
  rw [Envelope.slope_norm,e,sub_zero]
  exact b _ h

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
