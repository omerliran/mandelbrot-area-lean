module

public import MandelbrotArea.RimReturnGapRigidRefine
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
# Enlarging the set of longer return labels on an entire radial interval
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

@[expose] public def NetWith (c : ℂ) (k : ℕ) (L r ε κ : ℝ) (b : ℕ) :=
  ∀ t ∈ Icc (1:ℝ) 2, ∃ j ≤ k+1, AtRadius c j L (t*r^2) ε ∧
    ∃ I : Finset ℕ, b ≤ I.card ∧ ∀ q ∈ I, j < q ∧ Label c k L κ q

public lemma Net.start (h : Net c k L r ε) (κ : ℝ) : NetWith c k L r ε κ 0 := by
  intro t u
  obtain ⟨j,k,o⟩ := h t u
  exact ⟨j,k,o,∅,by simp⟩

public theorem stage (s : 1 ≤ T) (p : 0 < κ)
    (q : 32768*κ ≤ 1) (v : 1024*κ*(2*T^2+1) ≤ 1)
    (t : 0 < d) (z : d ≤ 1) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {n k b : ℕ} {L η r : ℝ}, Guided c n k L η →
        InfiniteReturns c → L ≤ 2*r → r ≤ T*L → NetWith c k L r θ κ b →
        Stationary c k L κ T ((d/1024)/32) ε ∨ NetWith c k L r d κ (b+1) := by
  have T₀ := one_pos.trans_le s
  have T₁ := one_le_pow₀ s (n:=2)
  let α := d/1024
  let ρ := d/(4*T^2)
  have a : 0 < α := by unfold α; positivity
  have a' : 16*α ≤ 1 := by unfold α;linarith only [z]
  have g : 0 < ρ := by unfold ρ; positivity
  have g' : ρ*T^2 = d/4 := by unfold ρ;field_simp
  have u : ρ ≤ 1 := by
    rw [show ρ=d/(4*T^2) from rfl,div_le_iff₀ (by positivity)]
    linarith only [z,T₁]
  obtain ⟨δ,l,_,C⟩ := cluster T p (by linarith only [q]) a a' g u e
  let τ := min δ (d/4)
  have o : 0 < τ := by unfold τ; positivity
  have O : τ ≤ d/4 := min_le_right _ _
  obtain ⟨θ,j,y,M⟩ := improve (show 1 ≤ 2*T^2 by linarith only [T₁]) p q v a o
    (by linarith only [z,O])
  refine ⟨θ,j,y,?_⟩
  intro c n k b L η r H S B F N
  apply or_iff_not_imp_left.mpr
  intro K ξ i
  have R : ∃ x ∈ Icc (1:ℝ) 2, |x-ξ| ≤ ρ ∧ ¬ NearFix c k L κ α δ (x*r^2) := by
    by_contra! D
    exact K (C H S B F i D)
  obtain ⟨x,w,h,X⟩ := R
  obtain ⟨j,J,W,I,I',D⟩ := N x w
  have r₀ : 0 ≤ r := by linarith only [B,H.pos]
  have R₀ := pow_le_pow_left₀ r₀ F 2
  rcases M H S J W (by linarith only [R₀,mul_le_mul_of_nonneg_right w.2 (sq_nonneg r)]) with
    ⟨i,y,Z,Y⟩|⟨q,l,Q,i,i',Z,Y⟩
  · have P : τ ≤ δ := min_le_left _ _
    exact (X ⟨i,y,Z.mono P,Y.trans (mul_le_mul_of_nonneg_right P (sq_nonneg L))⟩).elim
  have E : |(x-ξ)*r^2| ≤ d/4*L^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    apply (mul_le_mul h R₀ (sq_nonneg _) g.le).trans
    rw [mul_pow,← mul_assoc,g']
  have G : q ∉ I := fun u ↦ (D _ u).1.not_ge l
  refine ⟨i,i'.le.trans (l.trans J),⟨by unfold α at Z;linarith only [Z],?_⟩,
    insert q I,by rw [Finset.card_insert_of_notMem G];omega,?_⟩
  · unfold α at Y
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp Y).1,(abs_le.mp Y).2,(abs_le.mp E).1,
      (abs_le.mp E).2,mul_le_mul_of_nonneg_right O (sq_nonneg L),
      mul_nonneg t.le (sq_nonneg L)]
  intro a m
  rcases Finset.mem_insert.mp m with rfl|r
  · exact ⟨i',Q⟩
  exact ⟨i'.trans (l.trans_lt (D _ r).1),(D _ r).2⟩

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
