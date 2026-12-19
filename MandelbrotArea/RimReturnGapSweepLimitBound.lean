module

public import MandelbrotArea.RimReturnGapSweepHole
public import MandelbrotArea.RimReturnGapNearSpacing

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
# A bound on separated regular returns independent of the separation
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

namespace LimitPosts
variable {ι : Type} {𝒰 : Ultrafilter ι} {κ₀ : ι → ℕ} {u₀ : ι → ℂ}
  {N J : ℕ} {Q : ι → ℂ → ℝ → Prop}
open scoped Classical

/-- At fixed inverse radius, the number of separated approximate
returns is bounded independently of the separation. Only the allowed
error depends on the separation. -/
public theorem regular_bound (t : 1 ≤ T) (p : 0 < κ) (q : κ < 1)
    (a : 0 < α) (b : 16*α ≤ 1) :
    ∃ J : ℕ, ∀ R : ℝ, 0 < R → ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k l : ℕ} {L : ℝ} {Y : Fin (J+1) → ℂ},
        Base c k L → InfiniteReturns c →
        (∀ i, L ≤ ‖Y i‖ ∧ ‖Y i‖ ≤ T*L) →
        (∀ i j, i ≠ j → R*L ≤ dist (Y i) (Y j)) →
        (∀ i, Nearby c (quad c (Y i)) k L κ l α θ) → False := by
  have t₀ := one_pos.trans_le t
  have e : α ≤ 1 := by linarith only [b]
  obtain ⟨ε,m,K₀⟩ := no_disk (show 1 ≤ T^2+1 by linarith only [sq_nonneg T]) a e
  obtain ⟨M,V⟩ := Base.label_ceiling p q
  obtain ⟨N,W⟩ := many_small m
  obtain ⟨J,H⟩ := group T (show 0 < α/(256*T) by positivity) M N
  refine ⟨J,?_⟩
  intro R r
  obtain ⟨δ,y,K⟩ := W (J+1) (R/2) (by positivity)
  let θ := min (α/256) (min δ (R/16))
  have R' : 0 < θ := by unfold θ; positivity
  have h' : θ ≤ α/256 := min_le_left _ _
  have h : θ ≤ 1 := by linarith only [h',e]
  have v : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have v' : θ ≤ R/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,R',?_⟩
  intro c k l L Y A B E D U
  have P := A.pos
  choose Q X O U' _ using U
  have I : (Finset.univ.image Q).card ≤ M := by
    apply le_of_lt
    apply V A B
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (O i).label
  obtain ⟨S,s,w,i,o,j⟩ := H (c:=0) P
    (fun x ↦ by rw [dist_zero_right];exact (E x).2) I
  have L₀ : L^2 ≤ dist (X i) c := by
    obtain ⟨m,k',_,G,u,v,_⟩ := (O i).point
    have l := v.short
    have r := v.pos
    rw [G,← Nat.sub_add_cancel r,square_distance]
    exact pow_le_pow_left₀ P.le (A.earlier _ (by omega)) 2
  have L₁ : dist (X i) c ≤ (T^2+1)*L^2 := by
    linarith only [dist_triangle (X i) (quad c (Y i)) c,U' i,
      bound (c:=c) (E i).2,mul_le_mul_of_nonneg_right h (sq_nonneg L)]
  have Y₀ (x) (x' : x ∈ S) : dist (Y x) (Y i) ≤ L/2 := by
    have M : α/(256*T) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith only [t,e])
    linarith only [(j x x').2,mul_le_mul_of_nonneg_right M P.le]
  apply K₀ A B (O i).label.1 (O i).label.2.1 L₀ L₁
  intro z d₁
  rw [dist_eq_norm]
  let g := fun w ↦ (quad c)^[Q i] w - w
  refine K (X:=X) (f:=g) (x:=X i) (R:=α*L^2) (by positivity) (by positivity)
    s w ((iterate_entire c (Q i)).sub analyticOnNhd_id) ?_ ?_ ?_ ?_ ?_
  · intro z u
    unfold g
    rw [← dist_eq_norm]
    exact (O i).window B P a b h u
  · intro x u
    exact near t P a h' (j x u).2 (E x).2 (E i).2 (U' x) (U' i)
  · intro x x' y y' v₀
    have s : dist (Y x) (Y y) ≤ L := by
      linarith only [dist_triangle_right (Y x) (Y y) (Y i),Y₀ x x',Y₀ y y']
    apply far P (E x).1 s e r v' _ (U' x) (U' y)
    linarith only [D x y v₀,mul_pos R' P]
  · intro x d
    unfold g
    rw [← (j x d).1,← dist_eq_norm]
    exact (O x).moves.trans (mul_le_mul_of_nonneg_right v (sq_nonneg L))
  linarith only [mem_closedBall.mp d₁]

end LimitPosts

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
