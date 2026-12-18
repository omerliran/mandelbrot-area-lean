module

public import MandelbrotArea.RimReturnGapNested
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
# A large isolated drop forces an explicit lower bound on the return derivative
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

open Rescaling

public lemma repeat_excluded (s : c ∉ attracting) (h : i < q)
    (u : (quad c)^[i] x = 0) (e : (quad c)^[q] x = 0) : False := by
  have p := LocalSize.no_zero s (q-i-1)
  rw [critical_eq] at p
  have w : (quad c)^[q-i] 0 = 0 := by
    rw [← u,← iterate_add_apply,Nat.sub_add_cancel h.le,e,u]
  rw [show q-i=q-i-1+1 by omega,iterate_succ_apply,show quad c 0 = c by simp [quad]] at w
  exact p w

public theorem Leap.disk (h : Leap c q (Rescaling.allowance*(2*T^2)))
    (s : c ∉ attracting) (t : 32 ≤ T) :
    ∃ y, (quad c)^[q] y = 0 ∧
      Rescaling.Branch c (q+1) q T (2*T*dist y c) := by
  obtain ⟨y,e,w⟩ := h
  have a : 0 < dist y c := dist_pos.mpr fun b ↦ by
    subst y
    apply LocalSize.no_zero s q
    rwa [critical_eq]
  have v : 0 < T := by linarith only [t]
  have p : 0 < 2*T*dist y c := by positivity
  refine ⟨y,e,p,t,Nat.lt_succ_self _,?_,y,e,by linarith only [p]⟩
  rw [show T*(2*T*dist y c) = 2*T^2*dist y c by ring]
  apply single_zero s (by positivity) e
    (le_mul_of_one_le_left a.le (by nlinarith only [t]))
  intro i b x r K
  rw [← mul_assoc] at K
  have j : x = y := by_contra (fun d ↦ K.not_ge (w i b x r d).le)
  subst x
  exact ⟨b.eq_or_lt.resolve_right (fun d ↦ repeat_excluded s d r e),rfl⟩

public theorem Leap.expands (h : Leap c q (Rescaling.allowance*(2*T^2)))
    (s : c ∉ attracting) (t : 32 ≤ T) :
    1 < 64*‖dyn c (q+1)‖ ∧
      ∀ i < q, T < 46*‖critical i c‖*‖dyn c q‖ := by
  obtain ⟨y,e,B⟩ := h.disk s t
  have N : NoShort c (q+1) := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  refine ⟨?_,fun i l ↦ B.separation N l⟩
  have F : 1 < 32*dist y c*‖dyn c q‖^2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith only [t] : 0 ≤ T)
    linarith only [B.gain N]
  obtain ⟨z,rfl⟩ := MandelbrotArea.Periods.Ramified.root c y
  have v : dist (quad c z) c = ‖z‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have r : (quad c)^[q+1] z = 0 := by rw [iterate_succ_apply]; exact e
  have u : T*‖z‖^2 < 2*T*dist (quad c z) c := by
    rw [← v];linarith only [B.positive]
  rw [v] at F
  rw [Rescaling.critical_step]
  linarith only [F,mul_le_mul_of_nonneg_right (B.radius_bound r u) (norm_nonneg (dyn c q))]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
