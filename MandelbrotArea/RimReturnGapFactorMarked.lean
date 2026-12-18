module

public import MandelbrotArea.RimReturnGapFactorEntry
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
# Selecting a precritical suffix whose initial radius is near its minimum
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

namespace Factor
open Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem select (t : 1 ≤ T) (a : 1 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c y : ℂ} {n k : ℕ} {L η : ℝ},
      InfiniteReturns c → Guided c n k L η → Marked c y k L T →
      ∃ q z, 0 < q ∧ q ≤ k+1 ∧ L ≤ 2*‖z‖ ∧ ‖z‖ ≤ T*L ∧ Slow c z q A B := by
  obtain ⟨ε,p,E⟩ := entry t a
  let A := max (2*T^2) (T/ε)
  have j : 2*T^2 ≤ A := le_max_left _ _
  have o : T/ε ≤ A := le_max_right _ _
  have v : 0 < A := by unfold A; positivity
  refine ⟨A,v,?_⟩
  intro c y n k L η s H h
  obtain ⟨x,X,Y,Z⟩ := h.preimage t H.pos
  have F : (quad c)^[k+1] x = 0 := by rw [iterate_succ_apply,X,h.root]
  have V := H.root_value (Nat.succ_pos k) H.short F
  by_cases C : comparable c x (k+1) B
  · exact ⟨k+1,x,Nat.succ_pos k,le_rfl,V,Y,F,C,Z.trans j⟩
  have U : ∃ j < k, B*‖(quad c)^[j] y‖ < ‖x‖ := by
    by_contra! G
    apply C
    rintro (_|l) r
    · rw [iterate_zero_apply]
      exact le_mul_of_one_le_left (norm_nonneg x) a.le
    rw [iterate_succ_apply,X]
    exact G _ (Nat.lt_of_succ_lt_succ r)
  obtain ⟨j,l,d⟩ := U
  obtain ⟨j',b,D⟩ := (Finset.range k).exists_min_image (fun i ↦ ‖(quad c)^[i] y‖)
    ⟨j,Finset.mem_range.mpr l⟩
  let r := ‖(quad c)^[j'] y‖
  have i := Finset.mem_range.mp b
  have W : B*r ≤ T*L :=
    (mul_le_mul_of_nonneg_left (D j (Finset.mem_range.mpr l)) (zero_le_one.trans a.le)).trans
      (d.le.trans Y)
  have P : L ≤ 2*r := H.root_value (Nat.sub_pos_of_lt i)
    ((Nat.sub_le _ _).trans H.short.le) (suffix_point h.root i.le)
  obtain ⟨i',m,w,_,f⟩ := E s H h P
    ((le_mul_of_one_le_left (norm_nonneg _) a.le).trans W) ⟨j',i,le_rfl⟩
  have Q := suffix_point h.root m.le
  have I := Nat.sub_pos_of_lt m
  refine ⟨k-i',(quad c)^[i'] y,I,by omega,H.root_value I ((Nat.sub_le _ _).trans H.short.le) Q,
    w.trans W,Q,?_,?_⟩
  · intro j t
    rw [← iterate_add_apply]
    exact w.trans (mul_le_mul_of_nonneg_left (D _ (Finset.mem_range.mpr (by omega)))
      (zero_le_one.trans a.le))
  apply le_trans _ o
  rw [le_div_iff₀ p]
  linarith only [h.finish i' m.le,mul_le_mul_of_nonneg_left f
    (norm_nonneg (mulAt c ((quad c)^[i'] y) (k-i')))]

end Factor

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
