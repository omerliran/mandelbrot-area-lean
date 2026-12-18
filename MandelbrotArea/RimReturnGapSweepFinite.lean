module

public import MandelbrotArea.RimReturnGapSweepWindow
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
# Finitely many short prefix lengths for all but finitely many nearby visits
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

public lemma inherited (h : Shielded c k B) (l : n ≤ k)
    (e : ‖critical n c‖ ≤ C*‖critical k c‖) :
    Shielded c n (C^2*B) := by
  intro i v z w
  have u := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow] at u
  rw [mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left (h i (v.trans l) z w) (sq_nonneg C))

public theorem finite (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T δ : ℝ, ∃ M : ℕ, 1 ≤ T ∧ 0 < δ ∧ ∀ q : ℕ, ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧
      ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
        ∃ I J : Finset ℕ, I.card ≤ M ∧ J.card ≤ N ∧
          (∀ m ∈ I, m ≤ k ∧ ‖critical m c‖ ≤ T*C*‖critical k c‖ ∧ δ ≤ ‖dyn c (m+1)‖) ∧
          (∀ n ∈ J, n ≤ k ∧ ‖critical n c‖ ≤ C*‖critical k c‖ ∧ θ ≤ ‖dyn c (n+1)‖) ∧
          ∀ n ≤ k, ‖critical n c‖ ≤ C*‖critical k c‖ → n ∉ J →
            ∃ m ∈ I, q*(m+1) ≤ n+1 ∧ ∃ i, Split c n m i T δ := by
  classical
  obtain ⟨T,δ,t,d,F⟩ := weak_split (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a (n:=2)) b)
  obtain ⟨M,W⟩ := count b (one_le_mul_of_one_le_of_one_le t a) d
  refine ⟨T,δ,M,t,d,?_⟩
  intro q
  obtain ⟨θ,r,H⟩ := F q
  obtain ⟨N,G⟩ := count b a r
  refine ⟨θ,N,r,?_⟩
  intro c k S h
  let I := (Finset.range (k+1)).filter fun m ↦ ‖critical m c‖ ≤ T*C*‖critical k c‖ ∧
      δ ≤ ‖dyn c (m+1)‖
  let J := (Finset.range (k+1)).filter fun n ↦ ‖critical n c‖ ≤ C*‖critical k c‖ ∧
      θ ≤ ‖dyn c (n+1)‖
  have U (i) (v : i ∈ I) : i ≤ k ∧ ‖critical i c‖ ≤ T*C*‖critical k c‖ ∧
      δ ≤ ‖dyn c (i+1)‖ := by
    simpa only [I,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using v
  have V (i) (v : i ∈ J) : i ≤ k ∧ ‖critical i c‖ ≤ C*‖critical k c‖ ∧
      θ ≤ ‖dyn c (i+1)‖ := by
    simpa only [J,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using v
  refine ⟨I,J,W S h U,G S h V,U,V,?_⟩
  intro n l y e
  have R : ‖dyn c (n+1)‖ ≤ θ :=
    le_of_not_gt (fun v ↦ e (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),y,v.le⟩))
  obtain ⟨m,L,i,X⟩ := H S (inherited h l y) R
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (X.prior.le.trans l)),?_,X.strong⟩,L,i,X⟩
  rw [mul_assoc]
  exact X.early.trans (mul_le_mul_of_nonneg_left y (zero_le_one.trans t))

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
