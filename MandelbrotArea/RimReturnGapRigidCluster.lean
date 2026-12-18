module

public import MandelbrotArea.RimReturnGapRigidGrid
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
# A band of approximate fixed points supplies a disk with uniform accuracy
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

public theorem cluster (T : ℝ) (p : 0 < κ) (q : κ < 1)
    (a : 0 < α) (b : 16*α ≤ 1) (g : 0 < ρ) (u : ρ ≤ 1) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k : ℕ} {L η r ξ : ℝ}, Guided c n k L η →
        InfiniteReturns c → L ≤ 2*r → r ≤ T*L → ξ ∈ Icc (1:ℝ) 2 →
        (∀ t ∈ Icc (1:ℝ) 2, |t-ξ| ≤ ρ → NearFix c k L κ α θ (t*r^2)) →
          Stationary c k L κ T (α/32) ε := by
  classical
  obtain ⟨M,V⟩ := label_ceiling p q
  obtain ⟨N,W⟩ := many_small e
  obtain ⟨J,H⟩ := group (2*T^2+1) (show 0 < α/32 by positivity) M N
  obtain ⟨d,t,G⟩ := grid g u J
  obtain ⟨δ,y,K⟩ := W (J+1) (d/8) (by positivity)
  let θ := min (min 1 ε) (min δ (d/16))
  have R : 0 < θ := by unfold θ; positivity
  have h : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h' : θ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have v : θ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have v' : θ ≤ d/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,R,h,?_⟩
  intro c n k L η r ξ A B l C m U
  have P := A.pos
  obtain ⟨F,Z,D⟩ := G ξ m
  choose Q X Y O using fun i ↦ U (F i) (Z i).1 (Z i).2
  have E (i) : dist (X i) c ≤ (2*T^2+1)*L^2 :=
    close P l C (Z i).1.2 h (O i)
  have I : (Finset.univ.image Q).card ≤ M := by
    apply le_of_lt
    apply V A B
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (Y i).label
  obtain ⟨S,s,w,i,o,j⟩ := H (by positivity) E I
  refine ⟨Q i,X i,by rw [show 32*(α/32)=α by ring];exact (Y i).mono h',E i,?_⟩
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
    · exact spacing P l (by linarith only [b]) t v' (O x) (O y) (D _ _ r)
    rw [dist_comm]
    exact spacing P l (by linarith only [b]) t v' (O y) (O x) (D _ _ r)
  · intro x d
    unfold f
    rw [← (j x d).1,← dist_eq_norm]
    exact (Y x).moves.trans (mul_le_mul_of_nonneg_right v (sq_nonneg L))
  linarith only [mem_closedBall.mp d₀]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
