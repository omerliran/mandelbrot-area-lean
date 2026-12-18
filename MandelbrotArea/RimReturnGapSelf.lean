module

public import MandelbrotArea.RimReturnGapOrbit
public import MandelbrotArea.LandingCrowding
import Ray.Analytic.Log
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
# Recurrence to a fixed postcritical point faster than every power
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

public theorem rapid (a : Flat c) (s : InfiniteReturns c) (j : ℤ) (p : ℕ)
    (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n R}, ‖a.mark (j-(n:ℕ))‖ ≤ R → R < δ →
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ dist (a.mark (j-k+1)) (a.mark (j+1)) < ε*R^p := by
  obtain ⟨r,t,h⟩ := a.decay (p+1)
  have D := price_pos
  have W := a.positive j
  refine ⟨min ‖a.mark j‖ (ε*a.weight j*r^(p+1)/(48*price)),
    lt_min (a.positive_of _ W) (by positivity),?_⟩
  intro n R b d
  obtain ⟨g,l⟩ := lt_min_iff.mp d
  obtain ⟨k,q,v,m,_,_,u,w⟩ := revisit a s j b g
  have z := (h (j-m)).trans (pow_le_pow_left₀ (norm_nonneg _) u (p+1))
  have Y := (a.positive_of _ (a.positive _)).trans_le b
  have X := (lt_div_iff₀ (by positivity : 0 < 48*price)).mp l
  refine ⟨k,q,v,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a.weight j*r^(p+1) by positivity)
  rw [pow_succ R] at z
  linarith only [mul_lt_mul_of_pos_right X (pow_pos Y p),
    mul_le_mul_of_nonneg_left z (show 0 ≤ 48*price by positivity),
    mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ r^(p+1))]

public theorem level (a : Flat c) (s : InfiniteReturns c) (p : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V → Multiples c q R → R < δ →
      ∃ k : ℕ, 0 < k ∧ k < q ∧ dist (a.mark (1-k)) (a.mark 1) < ε*R^p ∧
        (quad c)^[k] (a.mark (1-k)) = a.mark 1 ∧
        ‖mulAt c (a.mark (1-k)) k‖ ≤ 1 ∧
        ∀ i < k, (quad c)^[i] (a.mark (1-k)) ≠ a.mark 1 := by
  obtain ⟨δ,t,h⟩ := rapid a s 0 p e
  refine ⟨min δ ‖a.mark 0‖,lt_min t (a.positive_of _ (a.positive _)),?_⟩
  intro q U V R l f m
  obtain ⟨u,v⟩ := lt_min_iff.mp m
  obtain ⟨n,_,b,g,_⟩ := a.earlier s l f 0 v
  obtain ⟨k,w,y,E⟩ := h g u
  rw [zero_add,show 0-(k:ℤ)+1 = 1-k by omega] at E
  have Z := (a.two_sides k).1
  rw [show -(k:ℤ)+1 = 1-k by omega] at Z
  refine ⟨k,w,y.trans_lt b,E,?_,Z,?_⟩
  · exact (a.action (1-k) k).trans (by rw [sub_add_cancel])
  intro i r Q
  have J := a.distinct s ((a.action (1-k) i).symm.trans Q)
  omega

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
