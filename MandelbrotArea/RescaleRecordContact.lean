module

public import MandelbrotArea.RescaleRecordBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Every marked root near the minimum scale is isolated at a shifted record
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve Schottky Contacts
variable {η ι σ α β γ D H M : ℝ}

public theorem record_contact (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c w : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → Low c A (n+1) → 0 < r → Core c R r D H →
      clear c R n → w ∈ marks c n R r → w ≠ c →
      (∀ y ∈ zeros c n, dist w c ≤ K*dist y c) →
      InjOn ((quad c)^[n]) (ball w (α*dist w c)) := by
  obtain ⟨ι,o,q,j⟩ := clear_at_record k p
  obtain ⟨B,η,a,b,r,h⟩ := contact_path H
  obtain ⟨α,v,u⟩ := tube_inj (by linarith only [a] : 1 ≤ B) b r o q p
  refine ⟨α,v,?_⟩
  intro c w R r D n s l t g e m y f
  exact u s (dist_pos.mpr y) (j s l (dist_pos.mpr y) f) l y (h t g e m y)

/-- Uniform isolation is needed only at the marked member of the pair. -/
public theorem isolated (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → Low c A (n+1) → 0 < r → Core c R r D H →
      clear c R n → ¬MarkedPair c n K M R r := by
  obtain ⟨α,v,u⟩ := record_contact H k p
  refine ⟨1/α,by positivity,?_⟩
  rintro c R r D n s l t g e ⟨d,B,w,y,m,i,j,h,z,b,_,f,y',a⟩
  have T := h w ⟨n,le_rfl,z⟩
  have P := i.trans_le T
  have S := u s l t g e m (dist_pos.mp P) (fun x q ↦
    b.trans (mul_le_mul_of_nonneg_left (h x q) (zero_le_one.trans k)))
  apply y'
  apply S _ (mem_ball_self (mul_pos v P)) (f.trans z.symm)
  rw [mem_ball]
  have Y : 1/α * dist y w < dist w c := by
    refine lt_of_le_of_lt ?_ (a.trans_le T)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) j) dist_nonneg
  rwa [one_div,inv_mul_lt_iff₀ v] at Y

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
