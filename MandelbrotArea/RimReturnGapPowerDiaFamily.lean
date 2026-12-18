module

public import MandelbrotArea.RimReturnGapPowerDiaEarly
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
# One finite family of times for all nearby visits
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

public structure Family (c : ℂ) (n j : ℕ) (K R δ θ A : ℝ) (I : Finset ℕ) : Prop where
  selected : ∀ m ∈ I, m ≤ j ∧ θ < ‖dyn c (m+1)‖ ∧
    ‖critical m c‖ ≤ A*‖critical n c‖ ∧ ∃ g, Window c 0 m m R δ g
  assigned : ∀ i ≤ n, ‖critical i c‖ ≤ K*‖critical n c‖ →
    ∃! m, m ∈ I ∧ Arrow c i m R δ ∧
      θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
      (∀ g, Window c 0 m m R δ g → Window c 0 i m R δ g) ∧
      (m = i ∨ ∃ l, l+m+1=i ∧ ReturnPair c n i l A)

public lemma ReturnPair.mono (h : ReturnPair c n i l C) (u : C ≤ A) :
    ReturnPair c n i l A :=
  ⟨h.close.trans (mul_le_mul_of_nonneg_right u (sq_nonneg _)),
    h.back.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _)),
    h.forward.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))⟩

public theorem family (b : 1 ≤ B) (v : 1 ≤ C) (w : 1 ≤ K) :
    ∃ T δ θ A : ℝ, ∃ N : ℕ, K < T ∧ 0 < δ ∧ 0 < θ ∧ 1 ≤ A ∧
      ∀ {c : ℂ} {n j : ℕ}, InfiniteReturns c → Shielded c n B →
      ‖critical j c‖ ≤ C*‖critical n c‖ →
      ∃ R : ℝ, ∃ I : Finset ℕ, T*‖critical n c‖ ≤ R ∧ R ≤ 2*T*‖critical n c‖ ∧
        I.card ≤ N ∧ Family c n j K R δ θ A I := by
  classical
  obtain ⟨T,t,F⟩ := first_visit b v w
  obtain ⟨δ,θ,A,N,d,y,a,G⟩ := catalogue b (w.trans t.le)
  refine ⟨T,δ,θ,max A (2*T),N,t,d,y,a.trans (le_max_left _ _),?_⟩
  intro c n j s h q
  obtain ⟨R,Y⟩ := G s h
  let I := (anchors c n R δ).filter (fun m ↦ m ≤ j)
  refine ⟨R,I,Y.field.lower,Y.field.upper,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans Y.count,?_,?_⟩
  · intro m u
    obtain ⟨M,L⟩ := Finset.mem_filter.mp u
    obtain ⟨_,g,H⟩ := mem_anchors.mp M
    exact ⟨L,Y.strong m M,(Y.field.bound H).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),g,H⟩
  intro i l u
  have X := u.trans_lt (mul_lt_mul_of_pos_right t (norm_pos_iff.mpr (s.no_center n)))
  obtain ⟨m,⟨M,H,E,U⟩,_⟩ := Y.assigned l (X.trans_le Y.field.lower)
  have r := F s h l u q Y.field.lower H
  refine ⟨m,⟨Finset.mem_filter.mpr ⟨M,r⟩,H,E,U,?_⟩,fun _ k ↦ k.2.1.unique H d⟩
  rcases H.1.eq_or_lt with z|z
  · exact Or.inl z
  exact Or.inr ⟨i-m-1,by omega,(Y.reflected l H (by omega)).mono (le_max_left _ _)⟩

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
