module

public import MandelbrotArea.RimReturnGapVisitWeak
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# A contraction test on the common disk of injectivity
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem compare (s : c ∉ attracting) (p : 0 < ρ)
    (u : InjOn ((quad c)^[i]) (ball c ρ)) (v : InjOn ((quad c)^[j]) (ball c ρ))
    (l : i < j) :
    ρ * ‖dyn c i‖ ≤ 32 * dist (critical i c) (critical j c) + 8*ρ*‖dyn c j‖ := by
  have q : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (no_short_of_out s i).nonzero
  by_contra! h
  let R := (ρ/8)*‖dyn c i‖/4
  let r := dist (critical i c) (critical j c) + 2*(ρ/8)*‖dyn c j‖
  have z : 0 < r := by
    have w : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (no_short_of_out s j).nonzero
    unfold r; positivity
  have e : r < R := by unfold r R; linarith only [h]
  apply s (mem_iUnion.mpr ⟨j-i,disk_attracts (z:=critical i c) z e ?_⟩)
  intro x m
  have W : x ∈ ball ((quad c)^[i] c) ((ρ/8)*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [← critical_eq,(state c c i).2.deriv]
    exact m
  obtain ⟨y,Y,rfl⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    (u.mono (ball_subset_ball (by linarith only [p]))) W
  have E : 8*dist y c < ρ := by linarith only [mem_ball.mp Y]
  have G := (physical_growth ((iterate_entire c j).mono (subset_univ _)) v E).1
  rw [(state c c j).2.deriv,← critical_eq] at G
  change _ ≤ 2 * dist y c * ‖dyn c j‖ at G
  rw [mem_closedBall,← iterate_add_apply,Nat.sub_add_cancel l.le]
  unfold r
  linarith only [G,dist_triangle_right ((quad c)^[j] y) (critical i c) (critical j c),
    mul_le_mul_of_nonneg_right E.le (norm_nonneg (dyn c j))]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
