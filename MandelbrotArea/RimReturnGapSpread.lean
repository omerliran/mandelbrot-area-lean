module

public import MandelbrotArea.RimReturnGapSingle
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
# All intermediate widths in one chart of a marked orbit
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

public lemma Route.tail (h : Route c y d n g) (w : Clear c y 1 n g) (b : i ≤ n) :
    Route c y d (n-i) ((quad c)^[i] ∘ g) ∧ Clear c y 1 (n-i) ((quad c)^[i] ∘ g) := by
  let G := (quad c)^[i] ∘ g
  have e (z) : (quad c)^[n-i] (G z) = (quad c)^[n] (g z) := by
    rw [show G z = (quad c)^[i] (g z) from rfl,← iterate_add_apply,Nat.sub_add_cancel b]
  refine ⟨⟨⟨fun _ m ↦ ((Envelope.entire c i).analyticAt _).comp (h.sheet.ana _ m),?_⟩,
    (e 0).trans h.endAt,fun z m ↦ (e z).symm ▸ h.target z m,?_,?_⟩,?_⟩
  · intro x p z q a
    apply h.injects p q
    change (quad c)^[n] (g x) = (quad c)^[n] (g z)
    rw [← e,← e,show G x = G z from a]
  · intro j l
    rw [comp_apply,← iterate_add_apply]
    exact h.away _ (by omega)
  · intro x p z q a
    apply h.injects p q
    change (quad c)^[n] (g x) = (quad c)^[n] (g z)
    rw [← e,← e]
    exact a
  intro j r l z m
  rw [comp_apply,← iterate_add_apply]
  exact w _ (by omega) (by omega) z m

public lemma Route.pair_width (h : Route c y d n g) (w : Clear c y 1 n g)
    (s : NoShort c n) (p : 0 < d) (l : i < n) (b : j ≤ n) (a : i ≠ j) :
    ‖mulAt c (g 0) i‖ * ‖deriv g 0‖ ≤
      12 * dist ((quad c)^[i] (g 0)) ((quad c)^[j] (g 0)) := by
  obtain ⟨F,T⟩ := h.tail w l.le
  let G := (quad c)^[i] ∘ g
  have E : ‖deriv G 0‖ = ‖mulAt c (g 0) i‖ * ‖deriv g 0‖ := by
    rw [show deriv G 0 = _ from
      ((state c (g 0) i).2.comp 0 (h.sheet.ana _ origin).differentiableAt.hasDerivAt).deriv,
      norm_mul]
    rfl
  rw [← E]
  rcases a.lt_or_gt with t|t
  · have K := F.prefix_width T (s.weaken (Nat.sub_le _ _)) p
      (Nat.sub_pos_of_lt t) (Nat.sub_le_sub_right b i)
    rw [comp_apply,← iterate_add_apply,Nat.sub_add_cancel t.le] at K
    exact K
  have U : (quad c)^[j] (g 0) ∉ G '' disk := by
    rintro ⟨z,m,e⟩
    have R := mem_ball.mp (F.target _ m)
    change dist ((quad c)^[n-i] (G z)) y < d at R
    rw [e,← iterate_add_apply] at R
    exact R.not_ge (h.away _ (by omega))
  have V := F.sheet.quarter U
  change ‖deriv G 0‖ ≤ 12 * dist (G 0) _
  exact V.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

/-- Every two distinct marks have to be separated at the scale
dictated by the terminal clearance and the derivative to the terminal. -/
public theorem Route.spread (h : Route c y d n g) (w : Clear c y 1 n g)
    (s : NoShort c n) (p : 0 < d) (r : A ≤ ‖mulAt c (g 0) n‖ * ‖deriv g 0‖ * price)
    (l : i < n) (b : j ≤ n) (a : i ≠ j) :
    A * ‖mulAt c (g 0) i‖ ≤ 12*price*‖mulAt c (g 0) n‖ *
      dist ((quad c)^[i] (g 0)) ((quad c)^[j] (g 0)) := by
  have Q := h.pair_width w s p l b a
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg (mulAt c (g 0) i)),
    mul_le_mul_of_nonneg_left Q (mul_nonneg price_pos.le (norm_nonneg (mulAt c (g 0) n)))]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
