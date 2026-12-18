module

public import MandelbrotArea.RimReturnGapArea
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
# Pairwise separation in the normalized weighted orbit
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

public theorem Route.suffix_spread (h : Route c y d n g) (w : Clear c y 1 n g)
    (s : NoShort c n) (p : 0 < d) (r : A ≤ ‖mulAt c (g 0) n‖ * ‖deriv g 0‖ * price)
    (l : i < n) (b : j ≤ n) (a : i ≠ j) :
    A ≤ 12*price*‖mulAt c ((quad c)^[i] (g 0)) (n-i)‖ *
      dist ((quad c)^[i] (g 0)) ((quad c)^[j] (g 0)) := by
  have H := h.spread w s p r l b a
  have T := (h.tail w l.le).1.sheet
  have D := norm_pos_iff.mpr (T.inj.deriv_ne_zero isOpen_ball origin
    (T.ana _ origin))
  rw [show deriv ((quad c)^[i] ∘ g) 0 = _ from
    ((state c (g 0) i).2.comp 0 (h.sheet.ana _ origin).differentiableAt.hasDerivAt).deriv,
    norm_mul] at D
  have E := NeutralCycle.weight_add c (g 0) (n-i) i
  rw [Nat.sub_add_cancel l.le] at E
  unfold point at E
  rw [E,norm_mul] at H
  apply le_of_mul_le_mul_right _ (show 0 < ‖mulAt c (g 0) i‖ from
    pos_of_mul_pos_left D (norm_nonneg _))
  linarith only [H]

public lemma mark_shift (a : Flat c) (j : ℤ) (b : i ≤ m) :
    (quad c)^[m-i] (a.mark (j-m+1)) = a.mark (j-i+1) := by
  have e := a.action (j-m+1) (m-i)
  rwa [show j-(m:ℤ)+1+↑(m-i) = j-i+1 by omega] at e

public theorem orbit_spread (a : Flat c) (s : InfiniteReturns c) (j : ℤ)
    (z : ∀ h : ℕ, h ≤ m → ‖a.mark (j-m)‖ ≤ ‖a.mark (j-h)‖) (p : 0 < d)
    (u : ∀ h : ℕ, 0 < h → h ≤ m → d ≤ dist (a.mark (j-h+1)) (a.mark (j+1)))
    (l : 0 < i) (b : i ≤ m) (t : k ≤ m) (e : i ≠ k) :
    d * a.weight j ≤ 12*price*a.weight (j-i)*dist (a.mark (j-i+1)) (a.mark (j-k+1)) := by
  have F := mark_shift a j (Nat.zero_le m)
  rw [Nat.sub_zero,Nat.cast_zero,sub_zero] at F
  have U (q : ℕ) (v : q < m) :
      d ≤ dist ((quad c)^[q] (a.mark (j-m+1))) (a.mark (j+1)) := by
    have V := mark_shift a j (Nat.sub_le m q)
    rw [show m-(m-q)=q by omega] at V
    rw [V]
    exact u _ (by omega) (by omega)
  obtain ⟨g,h,w,y,r⟩ := protected_size (no_short s m) p (guarded a j z) F U
  rw [← y] at r
  have Q := h.suffix_spread w (no_short s m) p r (i:=m-i) (j:=m-k)
    (by omega) (by omega) (by omega)
  rw [y,mark_shift a j b,mark_shift a j t,show m-(m-i)=i by omega] at Q
  have J := a.product (j-i) i
  rw [sub_add_cancel] at J
  rw [J]
  linarith only [mul_le_mul_of_nonneg_right Q (a.positive j).le]

public theorem orbit_area (a : Flat c) (s : InfiniteReturns c) (j : ℤ)
    (z : ∀ h : ℕ, h ≤ m → ‖a.mark (j-m)‖ ≤ ‖a.mark (j-h)‖) (p : 0 < d)
    (u : ∀ h : ℕ, 0 < h → h ≤ m → d ≤ dist (a.mark (j-h+1)) (a.mark (j+1))) :
    ∑ i ∈ Finset.Icc 1 m, (d * a.weight j / a.weight (j-i))^2 ≤ (96*price)^2 := by
  have P := price_pos
  have V := a.positive j
  rw [show 96*price = 4*(12*price)*2 by ring]
  refine pack (X:=fun i ↦ a.mark (j-i+1)) (by norm_num) (by positivity)
    (fun i _ ↦ by have := a.positive (j-i); positivity)
    (fun i _ ↦ a.bounded s (j-i+1)) ?_ ?_
  · intro i r
    obtain ⟨l,b⟩ := Finset.mem_Icc.mp r
    have E := orbit_spread a s j z p u l b (Nat.zero_le m) (by omega)
    rw [Nat.cast_zero,sub_zero] at E
    have D : dist (a.mark (j-i+1)) (a.mark (j+1)) ≤ 4 := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [a.bounded s (j-i+1),a.bounded s (j+1)])
    rw [div_le_iff₀ (a.positive _)]
    linarith only [E,mul_le_mul_of_nonneg_left D (mul_nonneg P.le (a.positive (j-i)).le)]
  intro i r k t f
  obtain ⟨l,b⟩ := Finset.mem_Icc.mp r
  rw [div_le_iff₀ (a.positive _)]
  linarith only [orbit_spread a s j z p u l b (Finset.mem_Icc.mp t).2 f]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
