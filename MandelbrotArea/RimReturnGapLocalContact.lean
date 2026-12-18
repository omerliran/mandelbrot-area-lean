module

public import MandelbrotArea.RimReturnGapLocalTest
public import MandelbrotArea.RescaleRecordContact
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
# Marked roots are isolated under a local comparison of derivatives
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

public theorem contact (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ C α : ℝ, 68 ≤ C ∧ 0 < α ∧ ∀ {c w : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → Pinned c (n+1) A C → 0 < r → Core c R r D H →
      clear c R n → w ∈ Rescaling.marks c n R r → w ≠ c →
      (∀ y ∈ zeros c n, dist w c ≤ K*dist y c) →
      InjOn ((quad c)^[n]) (ball w (α*dist w c)) := by
  obtain ⟨ι,o,q,j⟩ := clear_pin k p
  obtain ⟨M,η,a,b,r,h⟩ := contact_path H
  have u : η/2 ≤ 1 := by linarith only [r]
  obtain ⟨T,V,U⟩ := tube_test (by linarith only [a] : 1 ≤ M+1) (half_pos b) u o q p k
  obtain ⟨B,α,w,y,t⟩ := transport_inj M (half_pos b) V
  let C := max 68 (K * reachFactor B (M+1) (η/2) ι)
  have l : 68 ≤ C := le_max_left _ _
  refine ⟨C,α,l,y,?_⟩
  intro c x R s D n E L O G P I N F
  have m := dist_pos.mpr N
  have A₀ := j E (L.shrink l) m F
  have i := norm_pos_iff.mpr (E.weaken (Nat.le_succ n)).nonzero
  have z := h O G P I N _ (mul_pos Growth.step_pos (half_pos b))
  rw [mul_assoc] at z
  have W := t (Growth.regular c n) (mul_pos m i) m N (fun _ g ↦ g.1) z
    (Growth.initial m u (large_one V)) (fun _ g _ d ↦
      U w (le_max_right _ _) E m A₀ F L (expand_tube m r g d))
  exact fun _ e _ f g ↦ W e f (congrArg (· - critical n c) g)

public theorem isolated (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ C M : ℝ, 68 ≤ C ∧ 0 < M ∧ ∀ {c : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → Pinned c (n+1) A C → 0 < r → Core c R r D H →
      clear c R n → ¬MarkedPair c n K M R r := by
  obtain ⟨C,α,U,v,u⟩ := contact H k p
  refine ⟨C,1/α,U,by positivity,?_⟩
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

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
