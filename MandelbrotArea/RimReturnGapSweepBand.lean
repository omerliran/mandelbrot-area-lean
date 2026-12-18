module

public import MandelbrotArea.RimReturnGapSweepSpace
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
# Approximate return patches cannot cover a fixed interval of a Lipschitz projection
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

@[expose] public def Test (g : ℂ → ℝ) := ∀ z w, g z-g w ≤ dist z w

@[expose] public def Sample (g : ℂ → ℝ) (z : ℂ) (L T ξ θ : ℝ) :=
  L ≤ ‖z‖ ∧ ‖z‖ ≤ T*L ∧ |g z-ξ*L| ≤ θ*L

public theorem no_band (t : 1 ≤ T) (r : 0 < R) (p : 0 < κ) (q : κ < 1)
    (a : 0 < α) (b : 16*α ≤ 1) (g : 0 < ρ) (u : ρ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k l : ℕ} {L τ ξ : ℝ} {f : ℂ → ℝ},
        Base c k L → InfiniteReturns c → Test f → ξ ∈ Icc (1:ℝ) 2 →
        ¬ (∀ i ∈ Icc (1:ℝ) 2, |i-ξ| ≤ ρ → ∃ z,
          Sample f z L T (τ+i*R) θ ∧ Nearby c (quad c z) k L κ l α θ) := by
  classical
  have t₀ := one_pos.trans_le t
  have e : α ≤ 1 := by linarith only [b]
  obtain ⟨ε,m,K₀⟩ := no_disk (show 1 ≤ T^2+1 by linarith only [sq_nonneg T]) a e
  obtain ⟨M,V⟩ := Base.label_ceiling p q
  obtain ⟨N,W⟩ := many_small m
  obtain ⟨J,H⟩ := group T (show 0 < α/(256*T) by positivity) M N
  obtain ⟨d,d₀,G⟩ := grid g u J
  obtain ⟨δ,y,K⟩ := W (J+1) (d*R/2) (by positivity)
  let θ := min (α/256) (min δ (d*R/16))
  have R' : 0 < θ := by unfold θ; positivity
  have h' : θ ≤ α/256 := min_le_left _ _
  have h : θ ≤ 1 := by linarith only [h',e]
  have v : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have v' : θ ≤ d*R/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,R',h,?_⟩
  intro c k l L τ ξ f A B C o U
  have P := A.pos
  obtain ⟨F,Z,D⟩ := G ξ o
  choose Y E Q X O U' _ using fun i ↦ U (F i) (Z i).1 (Z i).2
  have I : (Finset.univ.image Q).card ≤ M := by
    apply le_of_lt
    apply V A B
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (O i).label
  obtain ⟨S,s,w,i,o,j⟩ := H (c:=0) P
    (fun x ↦ by rw [dist_zero_right];exact (E x).2.1) I
  have L₀ : L^2 ≤ dist (X i) c := by
    obtain ⟨m,k',_,G,u,v,_⟩ := (O i).point
    have l := v.short
    have r := v.pos
    rw [G,← Nat.sub_add_cancel r,square_distance]
    exact pow_le_pow_left₀ P.le (A.earlier _ (by omega)) 2
  have L₁ : dist (X i) c ≤ (T^2+1)*L^2 := by
    linarith only [dist_triangle (X i) (quad c (Y i)) c,U' i,
      bound (c:=c) (E i).2.1,mul_le_mul_of_nonneg_right h (sq_nonneg L)]
  have Y₀ (x) (x' : x ∈ S) : dist (Y x) (Y i) ≤ L/2 := by
    have M : α/(256*T) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith only [t,e])
    linarith only [(j x x').2,mul_le_mul_of_nonneg_right M P.le]
  have Y₁ (x y) (u : x < y) : d*R*L ≤ dist (Y y) (Y x)+2*θ*L := by
    linarith only [C (Y y) (Y x),(abs_le.mp (E x).2.2).2,(abs_le.mp (E y).2.2).1,
      mul_le_mul_of_nonneg_right (D x y u) (mul_pos r P).le]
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
    exact near t P a h' (j x u).2 (E x).2.1 (E i).2.1 (U' x) (U' i)
  · intro x x' y y' v₀
    have s : dist (Y x) (Y y) ≤ L := by
      linarith only [dist_triangle_right (Y x) (Y y) (Y i),Y₀ x x',Y₀ y y']
    apply far P (E x).1 s e (mul_pos d₀ r) v' _ (U' x) (U' y)
    rcases lt_or_gt_of_ne v₀ with i|i
    · rw [dist_comm];exact Y₁ x y i
    exact Y₁ y x i
  · intro x d
    unfold g
    rw [← (j x d).1,← dist_eq_norm]
    exact (O x).moves.trans (mul_le_mul_of_nonneg_right v (sq_nonneg L))
  linarith only [mem_closedBall.mp d₁]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
