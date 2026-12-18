module

public import MandelbrotArea.RimReturnGapNearAdapted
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
# A persistent positive fraction near one periodic point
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

/-- A family of subsets with a common lower bound on cumulative gain.
Extra restrictions may be imposed through P. -/
@[expose] public def Sample (c : ℂ) (k : ℕ) (I : Finset ℕ) (B T δ : ℝ)
    (P : ℕ → Finset ℕ → Prop) : Prop :=
  Shielded c k B ∧ P k I ∧ (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) ∧
    δ ≤ ∑ i ∈ I, Contacts.gain c i

/-- A fixed positive fraction of the gains must concentrate at a single
repelling periodic point, on a subsequence. Neither the fraction nor the
return disk degenerates as the accuracy and period ratio are improved. -/
public theorem atomic (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ)
    {P : ℕ → Finset ℕ → Prop}
    (h : ∃ᶠ k in atTop, ∃ I, Sample c k I B T δ P) :
    ∃ α κ : ℝ, ∃ m : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < m ∧
      (∀ {k : ℕ}, Shielded c k B → Base c k (α*‖critical k c‖)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ u N : ℕ, ∃ᶠ k in atTop, ∃ I,
        Sample c k I B T δ P ∧ Spot c k I u N m α T κ ε δ := by
  obtain ⟨α,κ,p,v,r,w,H,F⟩ := adapted b t
  refine ⟨α,κ,?_⟩
  have K {k : ℕ} := @H c k s.exceptional_mem.2
  by_contra J
  have bad (m : ℕ) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ u N : ℕ, ∀ᶠ k in atTop, ∀ I : Finset ℕ,
        Sample c k I B T δ P → 0 < m → ¬Spot c k I u N m α T κ ε δ := by
    by_cases z : 0 < m
    · have A : ¬∀ ε : ℝ, 0 < ε → ∀ u N : ℕ, ∃ᶠ k in atTop, ∃ I,
          Sample c k I B T δ P ∧ Spot c k I u N m α T κ ε δ :=
        fun a ↦ J ⟨m,p,v,r,w,z,K,a⟩
      push Not at A
      obtain ⟨ε,e,u,N,G⟩ := A
      refine ⟨ε,e,u,N,?_⟩
      filter_upwards [G] with k l I i _
      exact l I i
    exact ⟨1,one_pos,0,0,Eventually.of_forall (fun _ _ _ v ↦ (z v).elim)⟩
  choose e o u N G using bad
  obtain ⟨M,U⟩ := F s f d e o
  have Y : (Finset.range (M+1)).Nonempty := ⟨0,by simp⟩
  obtain ⟨i,_,L⟩ := Finset.exists_max_image _ u Y
  obtain ⟨j,_,R⟩ := Finset.exists_max_image _ N Y
  obtain ⟨k,⟨⟨I,A⟩,Z⟩,W⟩ := ((h.and_eventually (U (u i) (N j))).and_eventually
    ((eventually_all_finset (Finset.range (M+1))).mpr (fun m _ ↦ G m))).exists
  obtain ⟨m,x,a,T₀⟩ := Z A.1 I A.2.2.1 A.2.2.2
  have D := Finset.mem_range.mpr (Nat.lt_succ_of_le x)
  exact W m D I A a (T₀.mono (L m D) (R m D))

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
