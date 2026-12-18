module

public import MandelbrotArea.LandingPrevious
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
# Controlling the derivative of a preimage by a quotient along the critical orbit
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

/-- One central preimage per return. The quotient involves just the
end of the passage and the last visit to the larger disk. -/
public theorem Previous.bridge (h : Previous c k q (2*size c q)) (s : InfiniteReturns c) :
    1 ≤ 10^120 * (‖dyn c q‖ / ‖dyn c k‖) ∧
    ∃ z, ‖z‖ ≤ 6*10^60*size c q ∧
      Slow c z (q-k) (24*10^60 * (‖dyn c q‖ / ‖dyn c k‖)) 12 := by
  let m := q-(k+1)
  have e : q = m+k+1 := by unfold m;have := h.lt;omega
  obtain ⟨d,z,b,r⟩ := (h.passage e).bound (no_short s _)
  rw [ratio s e,show q-k = m+1 by omega]
  exact ⟨d,z,by linarith only [b],r⟩

public theorem bridge (s : InfiniteReturns c) (a : 0 < q) :
    ∃ k, Previous c k q (2*size c q) ∧
      1 ≤ 10^120 * (‖dyn c q‖ / ‖dyn c k‖) ∧
      ∃ z, ‖z‖ ≤ 6*10^60*size c q ∧
        Slow c z (q-k) (24*10^60 * (‖dyn c q‖ / ‖dyn c k‖)) 12 := by
  obtain ⟨k,u⟩ := previous a (by linarith only [size_pos s a] : size c q < 2*size c q)
  exact ⟨k,u,u.bridge s⟩

@[expose] public def Supply (c : ℂ) (A : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < δ ∧ Slow c z n A 12

public theorem supply (s : InfiniteReturns c) (K : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ k q, Previous c k q (2*size c q) ∧
      size c q < δ ∧ ‖dyn c q‖ ≤ K * ‖dyn c k‖) : Supply c (24*10^60*K) := by
  intro δ p
  obtain ⟨k,q,u,b,d⟩ := h (δ/(6*10^60)) (by positivity)
  obtain ⟨_,z,g,w,e,v⟩ := u.bridge s
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 6*10^60)] at b
  have m := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr d
  exact ⟨q-k,Nat.sub_pos_of_lt u.lt,z,by linarith only [g,b],w,e,
    v.trans (mul_le_mul_of_nonneg_left m (by positivity))⟩

end Landing

end
end MandelbrotArea.Periods.Ramified
