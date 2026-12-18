module

public import MandelbrotArea.RimReturnGapNearCycle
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
# A fixed finite list of possible periods at every protected scale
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

open scoped Classical

@[expose] public def periods (c : ℂ) (k : ℕ) (L κ : ℝ) : Finset ℕ :=
  (Finset.range (k+2)).filter (Label c k L κ)

public lemma mem_periods : q ∈ periods c k L κ ↔ Label c k L κ q := by
  rw [periods,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun w ↦ ⟨Nat.lt_succ_of_le w.2.1,w⟩⟩

public lemma bounds (h : q ∈ periods c k L κ) :
    0 < q ∧ q ≤ k+1 ∧ κ^3 ≤ 256*‖dyn c q‖ ∧
      ‖dyn c q‖ ≤ 4*stretch (1-κ)^2 ∧ ‖critical (q-1) c‖ ≤ stretch (1-κ)*L := by
  obtain ⟨p,l,n,W,w,H⟩ := mem_periods.mp h
  have U := H.upper
  have V := H.lower
  rw [Nat.sub_add_cancel p] at U V
  exact ⟨p,l,V,U,H.size.trans (mul_le_mul_of_nonneg_left w (sq_nonneg _))⟩

public theorem finite (t : 1 ≤ T) :
    ∃ κ : ℝ, ∃ N : ℕ, 0 < κ ∧ κ < 1 ∧
      (∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        (periods c k L κ).card < N) ∧
      ∀ (η : ℝ) (b : ℕ) (ε : ℝ), 0 < ε → ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {k i : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
          0 < i → i ≤ k+1 → ‖dyn c i‖ ≤ θ → dist (critical i c) c ≤ T*L^2 →
          ∃ q ∈ periods c k L κ, q < i ∧ b*q ≤ i ∧
            ∃ z : ℂ, Cycle c z q ε ∧ dist z (critical i c) < ε*L^2 ∧
              ∀ n, Guided c n k L η → dist (mulAt c z q) 1 < ε := by
  obtain ⟨κ,p,u,F⟩ := short t
  obtain ⟨N,G⟩ := Base.label_ceiling p u
  refine ⟨κ,N,p,u,fun H s ↦ G H s (fun q m ↦ mem_periods.mp m),?_⟩
  intro η b ε e
  obtain ⟨θ,a,Y⟩ := F η b ε e
  refine ⟨θ,a,?_⟩
  intro c k i L B s m l g W
  obtain ⟨q,j,w,h,z⟩ := Y B s m l g W
  exact ⟨q,mem_periods.mpr h,j,w,z⟩

@[expose] public def Hit (c : ℂ) (i k q b : ℕ) (ε : ℝ) : Prop :=
  q ≤ i ∧ b*q ≤ i+1 ∧ ∃ z : ℂ, Cycle c z q ε ∧
     dist z (critical (i+1) c) < ε*‖critical k c‖^2

public theorem shielded (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ N : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
        (periods c k (α*‖critical k c‖) κ).card < N) ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {k i : ℕ}, InfiniteReturns c → Shielded c k B →
          i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
          ∃ q ∈ periods c k (α*‖critical k c‖) κ, Hit c i k q m ε := by
  obtain ⟨α,p,v,H⟩ := Extension.base b
  obtain ⟨κ,N,a,u,K,Y⟩ := finite (one_le_pow₀
    (show 1 ≤ T/α from (one_le_div p).mpr (v.trans t)) (n:=2))
  refine ⟨α,κ,N,p,v,a,u,fun s l ↦ K (H s.exceptional_mem.2 l) s,?_⟩
  intro m ε e
  obtain ⟨θ,z,F⟩ := Y 1 m ε e
  refine ⟨θ,z,?_⟩
  intro c k i s h l w g
  have V : dist (critical (i+1) c) c ≤ (T/α)^2*(α*‖critical k c‖)^2 := by
    rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) w 2
  obtain ⟨q,Q,X,Z,x,R,U,_⟩ := F (H s.exceptional_mem.2 h) s (Nat.succ_pos _)
    (Nat.succ_le_succ l) g V
  exact ⟨q,Q,Nat.le_of_lt_succ X,Z,x,R,U.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) v) 2) e.le)⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
