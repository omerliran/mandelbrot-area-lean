module

public import MandelbrotArea.RimReturnGapPowerContactMark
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
# Finite packing of marked inverses on an arbitrarily wide compact subdisk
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public theorem finite (d : 0 < δ) (e : δ ≤ 1) (p : 0 < ε) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] {F : ι → ℂ → ℂ} {x : ℂ} {R : ℝ},
      N < Fintype.card ι → 0 < R → (∀ i, Mark (F i) x R) →
        ∃ i j, i ≠ j ∧ ∀ z ∈ closedBall (0:ℂ) (1-δ), dist (F i z) (F j z) ≤ ε*R := by
  classical
  let D := 2048/δ^3
  have a : 0 < D := by unfold D; positivity
  obtain ⟨U,b,c,K⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:ℂ) (1-δ)).totallyBounded (ε/(4*D)) (by positivity)
  let _ := c.fintype
  obtain ⟨V,v,W⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:U → ℂ) (D+2048)).totallyBounded (ε/4) (by positivity)
  let _ := v.fintype
  refine ⟨Fintype.card V,?_⟩
  intro ι _ F x R g r Y
  let X := fun i (z : U) ↦ (F i z-x)/(R:ℂ)
  have h (i) : ∃ y : V, dist (X i) y < ε/4 := by
    have w : X i ∈ closedBall (0:U → ℂ) (D+2048) := by
      apply mem_closedBall.mpr
      apply (dist_pi_le_iff (by positivity)).mpr
      intro z
      change dist ((F i z-x)/(R:ℂ)) 0 ≤ _
      rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg r.le,← dist_eq_norm,div_le_iff₀ r]
      have k : dist (F i z) (F i 0) ≤ D*R*dist z.val 0 :=
        (Y i).lip d (b z.property) (mem_closedBall_self (sub_nonneg.mpr e))
      linarith only [k,(Y i).center.1,dist_triangle (F i z) (F i 0) x,
        mul_le_mul_of_nonneg_left (show dist z.val 0 ≤ 1 by
          linarith only [mem_closedBall.mp (b z.property),d]) (mul_pos a r).le]
    obtain ⟨y,l⟩ := mem_iUnion.mp (W w)
    obtain ⟨u,o⟩ := mem_iUnion.mp l
    exact ⟨⟨y,u⟩,mem_ball.mp o⟩
  choose Z m using h
  obtain ⟨i,j,l,u⟩ := Fintype.exists_ne_map_eq_of_card_lt Z g
  have t : dist (X i) (X j) ≤ ε/2 := by
    have f := m i
    rw [u] at f
    linarith only [f,m j,dist_triangle_right (X i) (X j) (Z j)]
  refine ⟨i,j,l,?_⟩
  intro z o
  obtain ⟨y,w⟩ := mem_iUnion.mp (K o)
  obtain ⟨f,s⟩ := mem_iUnion.mp w
  have q := (dist_le_pi_dist (X i) (X j) ⟨y,f⟩).trans t
  change dist ((F i y-x)/(R:ℂ)) ((F j y-x)/(R:ℂ)) ≤ _ at q
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,← dist_eq_norm,Complex.norm_real,
    Real.norm_of_nonneg r.le,div_le_iff₀ r] at q
  have A := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp s)
  have B : dist (F i z) (F i y) ≤ D*R*dist z y := (Y i).lip d o (b f)
  have C : dist (F j z) (F j y) ≤ D*R*dist z y := (Y j).lip d o (b f)
  linarith only [B,C,q,mul_le_mul_of_nonneg_right A.le r.le,
    dist_triangle (F i z) (F i y) (F j z),dist_triangle_right (F i y) (F j z) (F j y)]

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
