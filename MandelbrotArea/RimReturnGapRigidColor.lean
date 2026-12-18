module

public import MandelbrotArea.RimReturnGapRigidSmall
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
# Clustering samples with the same certified iterate length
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

public theorem group (D : ℝ) (a : 0 < α) (M N : ℕ) :
    ∃ J : ℕ, ∀ {X : Fin (J+1) → ℂ} {q : Fin (J+1) → ℕ} {c : ℂ} {R : ℝ},
      0 < R → (∀ i, dist (X i) c ≤ D*R) → (Finset.univ.image q).card ≤ M →
        ∃ S : Finset (Fin (J+1)), N < S.card ∧ S.card ≤ J+1 ∧
          ∃ i ∈ S, ∀ j ∈ S, q j = q i ∧ dist (X j) (X i) ≤ α*R := by
  classical
  obtain ⟨V,v,W⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℂ) D).totallyBounded _ (half_pos a)
  let J := (M*v.toFinset.card)*N
  let I := Fin (J+1)
  refine ⟨J,?_⟩
  intro X q c R p d e
  let Y := fun i : I ↦ (X i-c)/(R:ℂ)
  have H (i) : ∃ y ∈ V, dist (Y i) y < α/2 := by
    have h : Y i ∈ closedBall (0:ℂ) D := by
      rw [mem_closedBall,dist_zero_right]
      unfold Y
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,div_le_iff₀ p]
      exact d i
    obtain ⟨y,l⟩ := mem_iUnion.mp (W h)
    obtain ⟨u,o⟩ := mem_iUnion.mp l
    exact ⟨y,u,mem_ball.mp o⟩
  choose U b l using H
  let Z := (Finset.univ.image q) ×ˢ v.toFinset
  have G (i) (_ : i ∈ Finset.univ) : (q i,U i) ∈ Z :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      v.mem_toFinset.mpr (b i)⟩
  have o : Z.card*N < (Finset.univ (α:=I)).card := by
    rw [Finset.card_univ]
    unfold I Z
    rw [Fintype.card_fin,Finset.card_product]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))
  obtain ⟨y,_,k⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=fun i ↦ (q i,U i)) G o
  let S := Finset.univ.filter (fun i ↦ (q i,U i) = y)
  obtain ⟨i,u⟩ := Finset.card_pos.mp ((Nat.zero_le N).trans_lt (show N < S.card from k))
  refine ⟨S,k,by simpa [I] using (Finset.card_le_univ S),i,u,?_⟩
  intro j r
  have f := (Finset.mem_filter.mp r).2.trans (Finset.mem_filter.mp u).2.symm
  obtain ⟨g,h⟩ := Prod.mk.inj f
  refine ⟨g,?_⟩
  have w := l j
  rw [h] at w
  have t : dist (Y j) (Y i) ≤ α := by
    linarith only [dist_triangle_right (Y j) (Y i) (U i),w,l i]
  unfold Y at t
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,← dist_eq_norm,
    Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p] at t
  exact t

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
