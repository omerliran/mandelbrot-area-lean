module

public import MandelbrotArea.RimReturnGapSweepEmpty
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
# Uniform gaps around bounded targets in units of a shielded return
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

public theorem count (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) :
    ∃ M : ℕ, ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ}, InfiniteReturns c → Shielded c k B →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ δ ≤ ‖dyn c (i+1)‖) →
      I.card ≤ M := by
  obtain ⟨α,p,w,H⟩ := base b
  obtain ⟨M,V⟩ := strong (show 1 ≤ T/α from (one_le_div p).mpr (w.trans t)) d
  refine ⟨M,?_⟩
  intro c k I S h F
  refine V (H S.exceptional_mem.2 h) S ?_
  intro i m
  rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
  exact F i m

public theorem hole (b : 1 ≤ B) (t : 1 ≤ T) (r : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {c x : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
        ‖x‖ ≤ T*‖critical k c‖ →
        ∃ d ∈ Icc (R*‖critical k c‖) (2*R*‖critical k c‖), ∀ j ≤ k,
          ε*‖critical k c‖ < |dist (critical j c) x-d| := by
  obtain ⟨α,p,w,H⟩ := base b
  have m : 1 ≤ T+2*R+1 := by linarith only [t,r]
  obtain ⟨θ,a,V⟩ := empty (show 1 ≤ (T+2*R+1)/α from (one_le_div p).mpr (w.trans m))
    (show 0 < R/α by positivity)
  let ε := min (θ*α) 1
  have q : 0 < ε := by unfold ε;positivity
  have u : ε ≤ θ*α := min_le_left _ _
  have g : ε ≤ 1 := min_le_right _ _
  refine ⟨ε,q,?_⟩
  intro c x k S h E
  obtain ⟨i,l,W⟩ := V (H S.exceptional_mem.2 h) S _ (distance_test x) 0
  have P := norm_pos_iff.mpr (S.no_center k)
  have L := mul_le_mul_of_nonneg_right l.1 (mul_pos r P).le
  have U := mul_le_mul_of_nonneg_right l.2 (mul_pos r P).le
  refine ⟨i*R*‖critical k c‖,⟨by linarith only [L],by linarith only [U]⟩,?_⟩
  intro j D
  by_contra! F
  have G : ‖critical j c‖ ≤ (T+2*R+1)/α*(α*‖critical k c‖) := by
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
    have e := dist_triangle (critical j c) x 0
    rw [dist_zero_right,dist_zero_right] at e
    linarith only [E,e,(abs_le.mp F).2,mul_le_mul_of_nonneg_right g P.le,U]
  have Z := W j D G
  rw [show (0+i*(R/α))*(α*‖critical k c‖) = i*R*‖critical k c‖ by rw [zero_add];field_simp] at Z
  linarith only [F,Z,mul_le_mul_of_nonneg_right u P.le]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
