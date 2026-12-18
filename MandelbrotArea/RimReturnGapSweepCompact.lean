module

public import MandelbrotArea.RimReturnGapSweepFamily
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
# Uniform finite packing of entire functions on a smaller disk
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

public theorem compact (e : 0 < ε) :
    ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} {x c : ℂ} {R h : ℝ},
      M < Fintype.card ι → 0 < R → 0 < h →
      (∀ i, AnalyticOnNhd ℂ (f i) univ) →
      (∀ i, ∀ z ∈ closedBall x (64*R), dist (f i z) c ≤ 2*h) →
        ∃ i j, i ≠ j ∧ ∀ z ∈ closedBall x (2*R), dist (f i z) (f j z) ≤ ε*h := by
  obtain ⟨N,V⟩ := many_small e
  obtain ⟨d,p,G⟩ := ContactsAtScale.mesh one_pos N
  obtain ⟨F,H,D⟩ := G 0
  obtain ⟨θ,t,W⟩ := V (N+1) (d/64) (by positivity)
  obtain ⟨M,O⟩ := coincident N t
  refine ⟨M,?_⟩
  intro ι _ f x c R h m a b A C
  let X := fun i ↦ x+((F i*R:ℝ):ℂ)
  have u (i) : dist (X i) x ≤ R := by
    unfold X
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right (H i).1 a.le,
      mul_le_mul_of_nonneg_right (H i).2 a.le,a,mul_pos p a]
  have v (i j) (r : i < j) : d/64*(64*R) ≤ dist (X i) (X j) := by
    unfold X
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right (D i j r) a.le])
      (neg_le_abs _)

  obtain ⟨i,j,k,E⟩ := O (X:=fun i j ↦ f i (X j)) m b (c:=c)
    (fun i j ↦ C i _ (mem_closedBall.mpr (by linarith only [u j,a])))
  refine ⟨i,j,k,?_⟩
  intro z l
  rw [dist_eq_norm]
  refine W (f:=f i-f j) (z:=z) (X:=X) (S:=Finset.univ) (x:=x) (R:=64*R) (by positivity) b
    (by simp) (by simp) ((A i).sub (A j)) ?_ (fun i _ ↦ by linarith only [u i,a]) ?_
    ?_ (by linarith only [mem_closedBall.mp l])
  · intro y q
    rw [Pi.sub_apply,← dist_eq_norm]
    linarith only [C i y q,C j y q,dist_triangle_right (f i y) (f j y) c]
  · intro i _ j _ o
    rcases lt_or_gt_of_ne o with r|r
    · exact v i j r
    rw [dist_comm]
    exact v j i r
  intro i h
  rw [Pi.sub_apply,← dist_eq_norm]
  exact E i

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
