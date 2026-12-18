module

public import MandelbrotArea.RimReturnGapRigidPatch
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
# Radial spacing gives planar separation at the chart scale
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

public lemma grid (p : 0 < ρ) (v : ρ ≤ 1) (N : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Icc (1:ℝ) 2, ∃ F : Fin (N+1) → ℝ,
      (∀ i, F i ∈ Icc (1:ℝ) 2 ∧ |F i-y| ≤ ρ) ∧ (∀ i j, i < j → F i+d ≤ F j) := by
  obtain ⟨d,a,B⟩ := ContactsAtScale.mesh (half_pos p) N
  refine ⟨d,a,?_⟩
  intro y t
  obtain ⟨F,C,D⟩ := B (max y (1+ρ/2))
  refine ⟨F,?_,D⟩
  intro i
  obtain ⟨h,g⟩ := C i
  rw [mem_Icc,abs_le]
  rcases le_total y (1+ρ/2) with k|k
  · rw [max_eq_right k] at h g
    constructor <;> constructor <;> linarith only [a,v,p,h,g,t.1,k]
  rw [max_eq_left k] at h g
  constructor <;> constructor <;> linarith only [a,p,h,g,t.2,k]

public lemma close (p : 0 < L) (l : L ≤ 2*r) (u : r ≤ T*L)
    (a : ξ ≤ 2) (v : θ ≤ 1) (b : |dist x c - ξ*r^2| ≤ θ*L^2) :
    dist x c ≤ (2*T^2+1)*L^2 := by
  have e := pow_le_pow_left₀ (show 0 ≤ r by linarith only [p,l]) u 2
  linarith only [(abs_le.mp b).2,e,mul_le_mul_of_nonneg_right a (sq_nonneg r),
    mul_le_mul_of_nonneg_right v (sq_nonneg L)]

public lemma spacing (p : 0 < L) (l : L ≤ 2*r) (w : α ≤ 1)
    (b : 0 < d) (v : θ ≤ d/16)
    (a : |dist x c-ξ*r^2| ≤ θ*L^2)
    (h : |dist y c-τ*r^2| ≤ θ*L^2) (s : ξ+d ≤ τ) :
    d/8*(α*L^2) ≤ dist x y := by
  have r₁ := pow_le_pow_left₀ p.le l 2
  linarith only [dist_triangle_left y c x,(abs_le.mp h).1,(abs_le.mp a).2,
    mul_le_mul_of_nonneg_right s (sq_nonneg r),
    mul_le_mul_of_nonneg_left r₁ b.le,
    mul_le_mul_of_nonneg_right v (sq_nonneg L),
    mul_le_mul_of_nonneg_right w (show 0 ≤ d*L^2 by positivity)]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
