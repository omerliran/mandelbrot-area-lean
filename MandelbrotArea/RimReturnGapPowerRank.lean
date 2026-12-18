module

public import MandelbrotArea.RimReturnGapPowerNear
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
# Selecting a separated position by the rank among carried visits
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

public lemma rank_gap {I : Finset ℕ} (d : ℕ → ℝ) (p : 0 < r) (h : n ∈ I) (z : d n = 0) :
    ∃ i ∈ I, d i ≤ 2*I.card*r ∧ ∀ j ∈ I, j < i → d i+r < d j := by
  let rank := fun i ↦ (I.filter (· < i)).card
  obtain ⟨i,v,H⟩ := Finset.exists_min_image I (fun j ↦ d j+2*(rank j:ℝ)*r) ⟨n,h⟩
  refine ⟨i,v,?_,?_⟩
  · have a : (rank n:ℝ) ≤ I.card := by
      exact_mod_cast Finset.card_filter_le I (· < n)
    linarith only [H n h,z,mul_le_mul_of_nonneg_right a p.le,
      show 0 ≤ (rank i:ℝ)*r by positivity]
  intro j w u
  have a : rank j < rank i := by
    apply Finset.card_lt_card
    constructor
    · intro l b
      obtain ⟨q,f⟩ := Finset.mem_filter.mp b
      exact Finset.mem_filter.mpr ⟨q,f.trans u⟩
    intro k
    exact lt_irrefl j (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨w,u⟩))).2
  have b : (rank j:ℝ)+1 ≤ rank i := by exact_mod_cast Nat.succ_le_of_lt a
  linarith only [H j w,mul_le_mul_of_nonneg_right b p.le,p]

namespace Record
variable {N : ℕ}

@[expose] public def PacketBound (T ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {c : ℂ} {k j : ℕ} {L : ℝ} {I : Finset ℕ}, Base c k L → InfiniteReturns c → 0 < j →
    (∀ i ∈ I, i ≤ k+1 ∧ dist (critical i c) c ≤ (T+2)*L^2 ∧ Forward c j i (2*ρ*L^2)) →
    I.card ≤ N

@[expose] public def Controlled (c : ℂ) (g : ℂ → ℂ) (m n : ℕ) (K L : ℝ) (N : ℕ) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty → (∀ i ∈ I, Near c g m n i K L) → I.card ≤ N

public theorem controlled (M : Record c x g k m n L R K T ρ) (B : Base c k L)
    (Y : PacketBound T ρ N) : Controlled c g m n K L N := by
  intro I h t
  obtain ⟨q,l,A⟩ := M.common h t
  exact Y B M.returns l A

public theorem gap (M : Record c x g k m n L R K T ρ) (Y : Controlled c g m n K L N)
    (p : 0 < C) (z : (2*N+1)*C ≤ K) :
    ∃ i, Near c g m n i K L ∧ ∀ j < i, Carried c g m j →
      dist (critical j c) (critical i c) ≤ C*‖dyn c n‖*L^2 →
      j+m ≤ n ∧ dist (critical j c) (critical n c) ≤ K*‖dyn c n‖*L^2 := by
  classical
  let I := (Finset.Iic n).filter (fun i ↦ Near c g m n i K L)
  have J (i) : i ∈ I ↔ Near c g m n i K L := by
    rw [Finset.mem_filter,Finset.mem_Iic]
    exact ⟨fun t ↦ t.2,fun t ↦ ⟨t.early,t⟩⟩
  have v := (J n).mpr M.initial
  have u : (I.card:ℝ) ≤ N := by exact_mod_cast Y I ⟨n,v⟩ (fun i ↦ (J i).mp)
  have b := M.positive
  have h := M.scale
  obtain ⟨i,w,f,G⟩ := rank_gap (fun i ↦ dist (critical i c) (critical n c))
    (show 0 < C*‖dyn c n‖*L^2 by positivity) v (dist_self _)
  have B := (J i).mp w
  refine ⟨i,B,?_⟩
  intro j e D y
  have X : dist (critical j c) (critical n c) ≤ K*‖dyn c n‖*L^2 := by
    linarith only [f,y,dist_triangle (critical j c) (critical i c) (critical n c),
      mul_le_mul_of_nonneg_right u (show 0 ≤ C*‖dyn c n‖*L^2 by positivity),
      mul_le_mul_of_nonneg_right z (show 0 ≤ ‖dyn c n‖*L^2 by positivity)]
  refine ⟨?_,X⟩
  by_contra! V
  have W := G j ((J j).mpr ⟨D,e.le.trans B.early,V,X⟩) e
  linarith only [W,dist_triangle (critical j c) (critical i c) (critical n c),y]

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
