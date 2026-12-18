module

public import MandelbrotArea.RimReturnGapPowerDiaResidues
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
# An orbit-determined first sign change shared by all directional disks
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

public structure Switch (c : ℂ) (n i k : ℕ) (ε : ℝ) : Prop where
  pos : 0 < k
  cap : k ≤ i+1
  negative : k ≤ i → dist (critical (i-k) c) (-critical (n-k) c) ≤ ε*‖critical (n-k) c‖
  earlier : ∀ j : ℕ, 0 < j → j < k →
    ε*‖critical (n-j) c‖ < dist (critical (i-j) c) (-critical (n-j) c)

public theorem select_switch (c : ℂ) (n i : ℕ) (ε : ℝ) :
    ∃ k : ℕ, Switch c n i k ε := by
  classical
  let P := fun k ↦ 0 < k ∧ k ≤ i+1 ∧
    (k ≤ i → dist (critical (i-k) c) (-critical (n-k) c) ≤ ε*‖critical (n-k) c‖)
  have a : ∃ k, P k := ⟨i+1,by omega,le_rfl,by omega⟩
  obtain ⟨p,b,e⟩ := Nat.find_spec a
  refine ⟨_,p,b,e,?_⟩
  intro j u l
  by_contra! h
  exact Nat.find_min a l ⟨u,by omega,fun _ ↦ h⟩

public lemma Switch.period (a : Switch c n i k ε) (p₀ : p ∣ i+1)
    (u : dist (critical (i-k) c) (-critical (n-k) c) ≤ ε*‖critical (n-k) c‖ →
      p ∣ i-k+1) :
    p ∣ k := by
  by_cases e : k ≤ i
  · have H := Nat.dvd_sub p₀ (u (a.negative e))
    rwa [show i+1-(i-k+1)=k by omega] at H
  rwa [show k = i+1 by have := a.cap;omega]

public lemma Switch.later (a : Switch c n i k ε) (s : InfiniteReturns c) (e : ε < 1)
    (b : m ≤ i) (Y : Along c n i j m A ε V₀) : m < k := by
  by_contra! h
  have B := (Y k a.pos h).near
  have R := a.negative (h.trans b)
  have u := norm_pos_iff.mpr (s.no_center (n-k))
  have d : dist (critical (n-k) c) (-critical (n-k) c) = 2*‖critical (n-k) c‖ := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_two]
  linarith only [B,R,d,mul_lt_mul_of_pos_right e u,
    dist_triangle_left (critical (n-k) c) (-critical (n-k) c) (critical (i-k) c)]

public theorem Switch.decide (a : Switch c n i k ε) (s : InfiniteReturns c) (e : ε < 1)
    (b : m ≤ i) (Y : Across c x n i j m R δ A ε V₀ g) :
    (m < k ∧ Window c x n m R δ g ∧ Along c n i j m A ε V₀) ∨
    (k ≤ m ∧ Window c x i k R δ (cut c g m k) ∧
      Window c x n k R δ (-(cut c g m k)) ∧
      Along c n i j (k-1) A ε V₀ ∧ Control c n i j k (-critical (n-k) c) A ε V₀) := by
  rcases Y with ⟨G,T⟩|⟨l,o,t,F,G,T,H⟩
  · exact Or.inl ⟨a.later s e b T,G,T⟩
  have D : k ≤ l := le_of_not_gt (fun p ↦ (a.earlier l o p).not_ge H.near)
  have N := a.later s e (by omega) T
  rw [show k=l by omega]
  exact Or.inr ⟨t,F,G,T,H⟩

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
