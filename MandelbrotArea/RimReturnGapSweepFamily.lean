module

public import MandelbrotArea.RimReturnGapSweepSingle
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
# Finite sampling of bounded analytic families at arbitrary scales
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

public theorem coincident (N : ℕ) (a : 0 < θ) :
    ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] {X : ι → Fin (N+1) → ℂ} {c : ℂ} {h : ℝ},
      M < Fintype.card ι → 0 < h → (∀ i j, dist (X i j) c ≤ 2*h) →
        ∃ i j, i ≠ j ∧ ∀ k, dist (X i k) (X j k) ≤ θ*h := by
  classical
  obtain ⟨V,v,W⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℂ) 2).totallyBounded _ (half_pos a)
  let _ := v.fintype
  refine ⟨Fintype.card (Fin (N+1) → V),?_⟩
  intro ι _ X c h m p b
  let Y := fun i j ↦ (X i j-c)/(h:ℂ)
  have H (i j) : ∃ y : V, dist (Y i j) y < θ/2 := by
    have k : Y i j ∈ closedBall (0:ℂ) 2 := by
      rw [mem_closedBall,dist_zero_right]
      unfold Y
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,div_le_iff₀ p]
      exact b i j
    obtain ⟨y,l⟩ := mem_iUnion.mp (W k)
    obtain ⟨u,o⟩ := mem_iUnion.mp l
    exact ⟨⟨y,u⟩,mem_ball.mp o⟩
  choose Z r using H
  obtain ⟨i,j,e,f⟩ := Fintype.exists_ne_map_eq_of_card_lt Z m
  refine ⟨i,j,e,?_⟩
  intro k
  have J := r i k
  rw [f] at J
  have t : dist (Y i k) (Y j k) ≤ θ := by
    linarith only [dist_triangle_right (Y i k) (Y j k) (Z j k),J,r j k]
  unfold Y at t
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,← dist_eq_norm,
    Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p] at t
  exact t

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
