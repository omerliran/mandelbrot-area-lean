module

public import MandelbrotArea.RimReturnGapFactorUniform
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
# Exclusion of arbitrarily accurate identity patches at a bounded distance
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

/-- Returns to a disk around a critical image cannot be arbitrarily
close to the identity on the whole disk in units of the phase scale. -/
public theorem no_disk (s : 1 ≤ T) (a : 0 < α) (e : α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c x : ℂ} {k q : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        0 < q → q ≤ k+1 → L^2 ≤ dist x c → dist x c ≤ T*L^2 →
          ¬ Disk c x q L (α/32) θ := by
  let κ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have q : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [s]
  have v : 1024*κ*(T+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨δ,d,u,K⟩ := not_rich s p q v (show 0 < α/256 by positivity)
  obtain ⟨θ,t,C⟩ := circle T d u (show 0 < α/64 by positivity)
  refine ⟨θ,t,?_⟩
  intro c x k q L H S q₀ J V X D
  have P₀ := sq_pos_of_pos H.pos
  let ξ := dist x c/L^2-4*(α/256)
  have B : (ξ+4*(α/256))*L^2 = dist x c := by
    unfold ξ
    rw [sub_add_cancel,div_mul_cancel₀ _ P₀.ne']
  have F : ξ+2*(α/256) ≤ T := by
    apply le_of_mul_le_mul_right _ P₀
    linarith only [B,X,mul_pos a P₀]
  apply K H S le_rfl (by linarith only [e,s]) F
  intro z i
  let R := (ξ+z*(α/256))*L^2
  have Z := mul_le_mul_of_nonneg_right i.1 (mul_pos a P₀).le
  have Y := mul_le_mul_of_nonneg_right i.2 (mul_pos a P₀).le
  have R₀ : 0 < R := by
    unfold R
    linarith only [Z,B,V,mul_le_mul_of_nonneg_right e P₀.le,P₀]
  have R₁ : R ≤ T*L^2 := by
    unfold R
    linarith only [Y,mul_le_mul_of_nonneg_right F P₀.le]
  obtain ⟨y,o,g⟩ := Extension.inside R₀ (by unfold R;linarith only [Y,B,mul_pos a P₀] : R ≤ dist x c)
  have D' : Disk c y q L (α/64) θ := by
    intro w' l
    apply D _ (mem_closedBall.mpr ?_)
    unfold R at g
    linarith only [dist_triangle w' y x,g,Z,B,mem_closedBall.mp l,mul_pos a P₀]
  obtain ⟨j,l,O⟩ := C H q₀ J R₀ R₁ o D'
  exact ⟨j,l.le.trans J,O,∅,by simp⟩

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
