module

public import MandelbrotArea.RimReturnGapOrigin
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
# A derivative comparison by nearest distances at the two ends of an orbit segment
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

/-- The initial mark is no farther from the critical value than
any subsequent mark. No intermediate point is critical. -/
@[expose] public def Guarded (c x : ℂ) (n : ℕ) :=
  ∀ j < n, dist x c ≤ dist ((quad c)^[j+1] x) c ∧ (quad c)^[j+1] x ≠ c

public lemma protected_size (s : NoShort c n) (p : 0 < d) (v : Guarded c x n)
    (e : (quad c)^[n] x = y) (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y) :
    ∃ g, Route c y d n g ∧ Clear c y 1 n g ∧ g 0 = x ∧
      d ≤ ‖mulAt c x n‖ * ‖deriv g 0‖ * price := by
  obtain ⟨g,B,K,h,w,z,Y,C₀,l⟩ := protected_pull s p e u u v
  have Q : charge B*charge K ≤ price :=
    mul_le_mul (charge_bound Y) (charge_bound C₀) (charge_pos _).le (charge_pos _).le
  exact ⟨g,h,w,z,l.trans (mul_le_mul_of_nonneg_left Q (by positivity))⟩

/-- The distance at the terminal point is measured only to the
preceding orbit, even if there are closer critical values. -/
public theorem protected_inverse (s : NoShort c n) (p : 0 < d) (v : Guarded c x n)
    (e : (quad c)^[n] x = y) (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y) :
    Backward.Inverse c y x n (d/(4*price)) := by
  obtain ⟨g,h,_,z,l⟩ := protected_size s p v e u
  have t := price_pos
  rw [← z] at l ⊢
  apply h.encloses (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [l]

public theorem Route.prefix_width (h : Route c y d n g) (w : Clear c y 1 n g)
    (s : NoShort c n) (p : 0 < d) (l : 0 < k) (b : k ≤ n) :
    ‖deriv g 0‖ ≤ 12*dist (g 0) ((quad c)^[k] (g 0)) := by
  rcases b.eq_or_lt with rfl|m
  · rw [h.endAt]
    obtain ⟨u,t,q⟩ := omitted (g:=g) s p
      (fun z m ↦ ball_subset_closedBall (h.target z m))
    have E : d ≤ dist (g 0) y := h.away _ l
    linarith only [q,h.sheet.quarter t,dist_triangle_right (g 0) u y,E]
  have T : (quad c)^[k] (g 0) ∉ g '' disk := by
    rintro ⟨z,a,e⟩
    apply w (n-k) (by omega) (by omega) z a
    rw [e,← iterate_add_apply,Nat.sub_add_cancel b,h.endAt]
  linarith only [h.sheet.quarter T,
    dist_nonneg (x:=g 0) (y:=(quad c)^[k] (g 0))]

public theorem ratio (s : NoShort c n) (v : Guarded c x n)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) ((quad c)^[n] x))
    (l : 0 < k) (b : k ≤ n) :
    d ≤ 12*price*‖mulAt c x n‖*dist x ((quad c)^[k] x) := by
  have r := price_pos
  by_cases p : 0 < d
  · obtain ⟨g,h,w,z,a⟩ := protected_size s p v rfl u
    have F := h.prefix_width w s p l b
    rw [z] at F
    linarith only [a,mul_le_mul_of_nonneg_left F
      (mul_nonneg r.le (norm_nonneg (mulAt c x n)))]
  exact (le_of_not_gt p).trans (by positivity)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
