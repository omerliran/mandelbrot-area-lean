module

public import MandelbrotArea.RimReturnGapNearAtomic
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
# A test by local gain near single nearly neutral periodic points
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

namespace NearlyNeutral
variable {N : ℕ}

public lemma Marked.disk {y : ℕ × ℂ} (h : Marked c k L T κ m y) (a : 0 < m) :
    Disk c y.2 y.1 L (1/(2*(m:ℝ))) 4 := by
  obtain ⟨σ,p,_,w,_,_,x,_,_,D,R⟩ := h
  have g : 1/(2*(m:ℝ)) ≤ σ/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [w]
  intro v l
  apply D
  rw [mem_closedBall] at l ⊢
  linarith only [R,l,dist_triangle v y.2 x,mul_le_mul_of_nonneg_right g (sq_nonneg L),
    mul_nonneg p.le (sq_nonneg L)]

/-- A local alternative at the original scale. The integer m simultaneously
bounds the lost gain and controls the return disk. -/
public theorem cluster (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) {P : ℕ → Finset ℕ → Prop}
    (h : ∃ᶠ k in atTop, ∃ I, Sample c k I B T δ P) :
    ∃ α κ : ℝ, ∃ m : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < m ∧
      ∀ ε : ℝ, 0 < ε → ∀ u N : ℕ, ∃ᶠ k in atTop, ∃ I,
        Sample c k I B T δ P ∧
        ∃ q ∈ periods c k (α*‖critical k c‖) κ, ∃ z : ℂ, Cycle c z q ε ∧
        Disk c z q (α*‖critical k c‖) (1/(2*(m:ℝ))) 4 ∧
        ∃ V : Finset ℕ, V ⊆ I ∧ N < V.card ∧
          δ/(2*((m:ℝ)+1)) ≤ (∑ i ∈ V, Contacts.gain c i) ∧
          ∀ i ∈ V, q ≤ i ∧ u*q ≤ i+1 ∧ ‖dyn c (i+1)‖ ≤ ε ∧
            dist z (critical (i+1) c) < ε*‖critical k c‖^2 := by
  obtain ⟨α,κ,m,p,v,r,w,a,_,F⟩ := atomic s f b t d h
  refine ⟨α,κ,m,p,v,r,w,a,fun ε e u N ↦ ?_⟩
  apply (F ε e u N).mono
  rintro k ⟨I,A,y,V,W,Q,R,U,H⟩
  obtain ⟨i,j⟩ := Finset.card_pos.mp ((Nat.zero_le N).trans_lt Q)
  obtain ⟨_,z,_,_,C,_,_⟩ := H i j
  refine ⟨I,A,y.1,mem_periods.mpr z,y.2,C,U.disk a,V,W,Q,R,fun i j ↦ ?_⟩
  obtain ⟨g,_,l,a,_,D,_⟩ := H i j
  exact ⟨l,a,g,D.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) v) 2) e.le)⟩

public theorem atomic_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) {P : ℕ → Finset ℕ → Prop}
    (h : ∃ᶠ k in atTop, ∃ I, Sample c k I B T δ P)
    (x : ∀ σ : ℝ, 0 < σ → ∃ ε : ℝ, 0 < ε ∧ ∃ u N : ℕ, ∀ᶠ k in atTop,
      ∀ I, Sample c k I B T δ P →
        ∀ q z, Cycle c z q ε → ∀ V : Finset ℕ, V ⊆ I → N < V.card →
        (∀ i ∈ V, q ≤ i ∧ u*q ≤ i+1 ∧ ‖dyn c (i+1)‖ ≤ ε ∧
          dist z (critical (i+1) c) < ε*‖critical k c‖^2) →
        (∑ i ∈ V, Contacts.gain c i) < σ) :
    Ample c := by
  by_contra f
  obtain ⟨_,_,m,_,_,_,_,_,F⟩ := cluster s f b t d h
  obtain ⟨ε,e,u,N,G⟩ := x (δ/(2*((m:ℝ)+1))) (by positivity)
  obtain ⟨k,⟨I,A,q,_,z,C,_,V,W,Q,R,D⟩,Y⟩ := ((F ε e u N).and_eventually G).exists
  exact R.not_gt (Y I A q z C V W Q D)

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
