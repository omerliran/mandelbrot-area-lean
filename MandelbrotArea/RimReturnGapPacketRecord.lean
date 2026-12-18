module

public import MandelbrotArea.RimReturnGapPacketChain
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
# Selecting short returns near a weighted derivative minimum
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

namespace Packet
variable {i₀ j₀ : ℕ}

public lemma minimum (p : 0 < n) (v : 0 < C) (r : 0 < L) :
    ∃ a ∈ Finset.Icc 1 n, ‖dyn c a‖ ≤ ‖dyn c n‖ ∧
      separation c L a n ≤ 2*C*‖dyn c n‖*L^2 ∧
      ∀ i : ℕ, 0 < i → i ≤ a → separation c L i a ≤ C*‖dyn c a‖*L^2 →
        ‖dyn c a‖ ≤ 2*‖dyn c i‖ := by
  have u : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨p,le_rfl⟩
  let f := fun i ↦ separation c L i n+2*C*‖dyn c i‖*L^2
  obtain ⟨a,x,h⟩ := Finset.exists_min_image _ f ⟨n,u⟩
  have y := h n u
  unfold f at y
  rw [diagonal,zero_add] at y
  refine ⟨a,x,?_,(le_add_of_nonneg_right (by positivity)).trans y,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*C*L^2 by positivity)
    linarith only [y,show 0 ≤ separation c L a n from dist_nonneg.trans first_le]
  intro i z l d
  have b := h i (Finset.mem_Icc.mpr ⟨z,l.trans (Finset.mem_Icc.mp x).2⟩)
  unfold f at b
  apply le_of_mul_le_mul_left _ (show 0 < C*L^2 by positivity)
  linarith only [b,d,triangle r c i a n]

public theorem cluster (N : ℕ) (t : 1 ≤ T) (r : 0 < ρ) (q : ρ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c → n ≤ k+1 →
      0 < n → ‖dyn c n‖ ≤ θ → dist (critical n c) c ≤ T*L^2 →
      ∃ a : ℕ, a ≤ n ∧ separation c L a n ≤ ρ*L^2 ∧
      ∃ I : Finset ℕ, N < I.card ∧ ∀ j ∈ I, 0 < j ∧ j ≤ a ∧
        ‖dyn c a‖ ≤ 2*‖dyn c j‖ ∧ ‖dyn c j‖ ≤ ρ ∧
        separation c L j n ≤ ρ*L^2 := by
  obtain ⟨C,v,H⟩ := chain N (show 1 ≤ T+1 by linarith only [t])
  have z := one_pos.trans_le v
  refine ⟨ρ/(3*C),by positivity,?_⟩
  intro c k n L B s Z p u w
  have e := B.pos
  rw [le_div_iff₀ (by positivity)] at u
  obtain ⟨a,l,h,y,F⟩ := minimum (c:=c) p z e
  have x := mul_le_mul_of_nonneg_left h z.le
  have A : dist (critical a c) c ≤ (T+1)*L^2 := by
    linarith only [first_le.trans y,w,dist_triangle (critical a c) (critical n c) c,
      mul_le_mul_of_nonneg_right u (sq_nonneg L),mul_le_mul_of_nonneg_right q (sq_nonneg L),sq_nonneg L]
  obtain ⟨I,J,K⟩ := H B s ((Finset.mem_Icc.mp l).2.trans Z)
    (Finset.mem_Icc.mp l).1 (by linarith only [x,u,r,q]) A
  refine ⟨a,(Finset.mem_Icc.mp l).2,?_,I,J,?_⟩
  · linarith only [y,mul_le_mul_of_nonneg_right u (sq_nonneg L),mul_pos r (sq_pos_of_pos e)]
  intro j b
  obtain ⟨i,d,D,V⟩ := K j b
  exact ⟨i,d,F _ i d V,by linarith only [D,x,u,r],
    by linarith only [V,y,triangle e c j a n,
      mul_le_mul_of_nonneg_right u (sq_nonneg L),mul_le_mul_of_nonneg_right x (sq_nonneg L)]⟩

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
