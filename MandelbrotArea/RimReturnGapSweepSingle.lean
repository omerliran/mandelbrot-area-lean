module

public import MandelbrotArea.RimReturnGapSweepShielded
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
# A single large reflected term for every earlier visit at a shielded scale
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

public theorem large (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T K : ℝ, 1 ≤ T ∧ 0 < K ∧
      ∀ {c : ℂ} {n j : ℕ}, InfiniteReturns c → Shielded c n B → j < n →
        ‖critical j c‖ ≤ C*‖critical n c‖ → Large c n j T K := by
  obtain ⟨T,t,H⟩ := ContactsAtScale.weak b a
  obtain ⟨d,ε,p,q,Z⟩ := shielded b t
  obtain ⟨K,r,V⟩ := H d ε p q
  refine ⟨2*T,K,by linarith only [t],r,?_⟩
  intro c n j s h l e
  by_contra f
  obtain ⟨z,w,D⟩ := Z s h
  obtain ⟨m,_,R,g,v,A,u,o,E⟩ := V s.exceptional_mem.2 h l e f z w
  exact E.not_ge (D m A.prior.le u (A.interior.le.trans o))

public theorem single (b : 1 ≤ B) (p : 0 < δ) (m : ℕ) (v : 0 < k) :
    ∃ T K : ℝ, 1 ≤ T ∧ 0 < K ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → ∀ᶠ n in atTop,
        Shielded c n B → (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ContactsAtScale.Single c n m T K := by
  obtain ⟨C,a,H⟩ := Subperiod.witness m b p v
  obtain ⟨T,K,t,q,F⟩ := large b a
  refine ⟨T,K,t,q,?_⟩
  intro c s f
  filter_upwards [H s.exceptional_mem.2 f] with n W
  intro h z
  obtain ⟨j,l,u,x,_⟩ := W h z
  obtain ⟨i,g,A,Z⟩ := F s h u x
  exact ⟨i,g,(Nat.mul_le_mul_left m (Nat.succ_le_succ A)).trans l,Z⟩

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < δ) (m : ℕ) (v : 0 < k)
    (h : ∀ T : ℝ, 1 ≤ T → ∀ K : ℝ, 0 < K →
      ∃ᶠ n in atTop, Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ¬ContactsAtScale.Single c n m T K) : Ample c := by
  by_contra f
  obtain ⟨T,K,t,q,G⟩ := single b p m v
  obtain ⟨_,⟨w,g,x⟩,a⟩ := ((h T t K q).and_eventually (G s f)).exists
  exact x (a w g)

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
