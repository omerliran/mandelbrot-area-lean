module

public import MandelbrotArea.RimReturnGapExtendEarlier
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
# Interpolation on a radial subinterval retaining all longer labels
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem band (T : ℝ) (r : 0 < R) (p : 0 < κ) (q : κ < 1)
    (a : 0 < α) (b : 16*α ≤ 1) (g : 0 < ρ) (u : ρ ≤ 1) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k l : ℕ} {L η τ μ ξ : ℝ}, Guided c n k L η →
        InfiniteReturns c → R ≤ μ → τ+2*μ ≤ T → ξ ∈ Icc (1:ℝ) 2 →
        (∀ t ∈ Icc (1:ℝ) 2, |t-ξ| ≤ ρ → Fixed c k L κ l α θ ((τ+t*μ)*L^2)) →
          Regular c k L κ l T α ε := by
  classical
  obtain ⟨M,V⟩ := label_ceiling p q
  obtain ⟨N,W⟩ := many_small e
  obtain ⟨J,H⟩ := group (T+1) (show 0 < α/32 by positivity) M N
  obtain ⟨d,t,G⟩ := grid g u J
  obtain ⟨δ,y,K⟩ := W (J+1) (d*R/8) (by positivity)
  let θ := min (min 1 ε) (min δ (d*R/16))
  have R' : 0 < θ := by unfold θ; positivity
  have h : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h' : θ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have v : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have v' : θ ≤ d*R/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,R',h,?_⟩
  intro c n k l L η τ μ ξ A B o' C m U
  have P := A.pos
  have r₀ := r
  obtain ⟨F,Z,D⟩ := G ξ m
  choose Q X Y O U' using fun i ↦ U (F i) (Z i).1 (Z i).2
  have E {z : ℝ} (i) (m : θ ≤ z) : dist (X i) c ≤ (T+z)*L^2 := by
    have J := (mul_le_mul_of_nonneg_right (Z i).1.2 (r.le.trans o'))
    linarith only [(abs_le.mp (O i)).2,mul_le_mul_of_nonneg_right m (sq_nonneg L),
      mul_le_mul_of_nonneg_right C (sq_nonneg L),mul_le_mul_of_nonneg_right J (sq_nonneg L)]
  have D' (i j) (k : i < j) : τ+F i*μ+d*R ≤ τ+F j*μ := by
    linarith only [mul_le_mul_of_nonneg_right (D _ _ k) (r.le.trans o'),
      mul_le_mul_of_nonneg_left o' t.le]
  have I : (Finset.univ.image Q).card ≤ M := by
    apply le_of_lt
    apply V A B
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (Y i).label
  obtain ⟨S,s,w,i,o,j⟩ := H (by positivity) (fun i ↦ E i h) I
  refine ⟨Q i,X i,(Y i).mono h',E i h',?_,U' i⟩
  intro z d₀
  rw [dist_eq_norm]
  let f := fun w ↦ (quad c)^[Q i] w - w
  refine K (X:=X) (f:=f) (x:=X i) (R:=α*L^2) (by positivity) (by positivity)
    s w ((iterate_entire c (Q i)).sub analyticOnNhd_id) ?_ ?_ ?_ ?_ ?_
  · intro z r
    unfold f
    rw [← dist_eq_norm]
    exact (Y i).window B P a b h r
  · intro x d
    linarith only [(j x d).2]
  · intro x _ y _ r
    rcases lt_or_gt_of_ne r with r|r
    · exact spacing P (by linarith only [P]) (by linarith only [b]) (mul_pos t r₀) v' (O x) (O y) (D' _ _ r)
    rw [dist_comm]
    exact spacing P (by linarith only [P]) (by linarith only [b]) (mul_pos t r₀) v' (O y) (O x) (D' _ _ r)
  · intro x d
    unfold f
    rw [← (j x d).1,← dist_eq_norm]
    exact (Y x).moves.trans (mul_le_mul_of_nonneg_right v (sq_nonneg L))
  linarith only [mem_closedBall.mp d₀]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
