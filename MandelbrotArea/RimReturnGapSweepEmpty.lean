module

public import MandelbrotArea.RimReturnGapSweepStrong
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
# Uniform empty intervals for all projections of the nearby critical orbit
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

public theorem empty (t : 1 ≤ T) (r : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        ∀ (f : ℂ → ℝ), Test f → ∀ τ : ℝ,
        ∃ i ∈ Icc (1:ℝ) 2, ∀ j ≤ k, ‖critical j c‖ ≤ T*L →
          θ*L < |f (critical j c)-(τ+i*R)*L| := by
  obtain ⟨ε,e,_,G⟩ := sparse t r
  obtain ⟨M,V⟩ := strong t e
  let ρ := min 1 (ε/(2*R))
  have u : 0 < ρ := by unfold ρ; positivity
  have b : ρ*R ≤ ε/2 := by
    linarith only [(le_div_iff₀ (by positivity)).mp (show ρ ≤ ε/(2*R) from min_le_right _ _)]
  obtain ⟨d,a,W⟩ := grid u (min_le_left _ _) M
  let θ := min (ε/2) (d*R/4)
  have q : 0 < θ := by unfold θ; positivity
  have z : θ ≤ ε/2 := min_le_left _ _
  have w : θ ≤ d*R/4 := min_le_right _ _
  refine ⟨θ,q,?_⟩
  intro c k L H S f F τ
  have P := H.pos
  obtain ⟨x,i,Z⟩ := G H S f F τ
  obtain ⟨Y,o,l⟩ := W x i
  by_contra! N
  choose J K X B using fun i ↦ N (Y i) (o i).1
  have E (i) : ε ≤ ‖dyn c (J i+1)‖ := by
    by_contra! A
    apply (Z _ (K i) (X i) A.le).not_ge
    have D : |(Y i-x)*R| ≤ ε/2 := by
      rw [abs_mul,abs_of_pos r]
      exact (mul_le_mul_of_nonneg_right (o i).2 r.le).trans b
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (B i)).1,(abs_le.mp (B i)).2,
      mul_le_mul_of_nonneg_right (abs_le.mp D).1 P.le,
      mul_le_mul_of_nonneg_right (abs_le.mp D).2 P.le,mul_le_mul_of_nonneg_right z P.le]
  have D (i j) (m : i < j) : J i ≠ J j := by
    intro O
    have A := (abs_le.mp (B i)).2
    rw [O] at A
    linarith only [A,(abs_le.mp (B j)).1,mul_le_mul_of_nonneg_right (l i j m) (mul_pos r P).le,
      mul_le_mul_of_nonneg_right w P.le,mul_pos a (mul_pos r P)]
  have C : Injective J := by
    intro i j h
    rcases lt_trichotomy i j with g|g|g
    · exact (D i j g h).elim
    · exact g
    exact (D j i g h.symm).elim
  have A : (Finset.univ.image J).card ≤ M := by
    apply V H S
    intro j t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact ⟨K i,X i,E i⟩
  rw [Finset.card_image_of_injective _ C,Finset.card_univ,Fintype.card_fin] at A
  omega

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
