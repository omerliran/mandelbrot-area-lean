module

public import MandelbrotArea.RimReturnGapPowerDiaSwitch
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
# A common stopping time for every disk at a failed gain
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

variable {V₀ : ℝ}

@[expose] public def Locked (c : ℂ) (n i j k q : ℕ) (δ A ε V₀ : ℝ) : Prop :=
  ∀ {x : ℂ} {R : ℝ}, 0 < R → ‖x‖ ≤ (1-2*δ)*R →
    dist (critical n c) x ≤ (1-2*δ)*R →
    ∃ m < i, q*(m+1) < i+1 ∧ critical m c ∈ ball x R ∧
      ∃ g, Window c x i m R δ g ∧ c ∈ g '' Renorm.disk ∧
      ((m < k ∧ Window c x n m R δ g ∧ Along c n i j m A ε V₀) ∨
      (k ≤ m ∧ Window c x i k R δ (cut c g m k) ∧
        Window c x n k R δ (-(cut c g m k)) ∧
        -critical (m-k) c ∈ (-(cut c g m k)) '' Renorm.disk ∧
        Along c n i j (k-1) A ε V₀ ∧ Control c n i j k (-critical (n-k) c) A ε V₀))

public theorem lock (s : InfiniteReturns c) (e : ε < 1)
    (a : Switch c n i k ε) (f : Disks c n i j q δ A ε V₀) :
    Locked c n i j k q δ A ε V₀ := by
  intro x R p h y
  obtain ⟨m,l,u,b,g,G,F,H⟩ := f p h y
  refine ⟨m,l,u,b,g,G,F,?_⟩
  rcases a.decide s e l.le H with B|⟨t,X,Y,T,Z⟩
  · exact Or.inl B
  obtain ⟨v,V,D⟩ := F
  refine Or.inr ⟨t,X,Y,⟨v,V,?_⟩,T,Z⟩
  rw [Pi.neg_apply,cut,comp_apply,D,← critical_eq]

@[expose] public def Schedule (c : ℂ) (n p q : ℕ) (H₀ δ A ε V₀ : ℝ) : Prop :=
  p ∣ n+1 ∧ ∃ i j k : ℕ, p ∣ i+1 ∧ p ∣ k ∧ Switch c n i k ε ∧
    2*i+j < n ∧ (∀ m ≤ n, Visits.Low c H₀ m → i+j+m < n) ∧
    dist (critical i c) (critical n c) ≤ ε*‖critical n c‖ ∧
    A*‖dyn c (i+1)‖ < ‖dyn c (n+1)‖ ∧ Locked c n i j k q δ A ε V₀

public theorem schedule (s : InfiniteReturns c) (t : Level c p U V)
    (y : 0 < τ) (b : 0 < B) (w : 2 ≤ H₀)
    (d : 0 < δ) (a : 0 < A) (e : 0 < ε) (q : ℕ) :
    ∃ η V₀ : ℝ, 0 < η ∧ η ≤ ε ∧ η < 1 ∧ 0 < V₀ ∧ (¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → τ ≤ Contacts.gain c n →
        Schedule c n p q H₀ δ A η V₀) := by
  obtain ⟨α,h,F⟩ := residues s t
  let η := min ε (min α (1/2))
  have E : 0 < η := by unfold η;positivity
  have J : η ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have T : η < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨V₀,v,G⟩ := gain y b w d a E q
  refine ⟨η,V₀,E,min_le_left _ _,T,v,?_⟩
  intro u
  filter_upwards [G s u,Rescaling.divides s u t b y] with n L Z
  intro D Y
  obtain ⟨i,j,L₁,L₂,L₃,L₄,H⟩ := L D Y
  have z := Z D Y
  have o : p ∣ i+1 := Nat.dvd_of_mod_eq_zero
    (((F i n).1 (L₃.trans (mul_le_mul_of_nonneg_right J (norm_nonneg _)))).trans
      (Nat.mod_eq_zero_of_dvd z))
  obtain ⟨k,X⟩ := select_switch c n i η
  refine ⟨z,i,j,k,o,X.period o ?_,X,L₁,L₂,L₃,L₄,lock s T X H⟩
  intro r
  exact ((F _ _).2 (r.trans (mul_le_mul_of_nonneg_right J (norm_nonneg _)))).1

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
