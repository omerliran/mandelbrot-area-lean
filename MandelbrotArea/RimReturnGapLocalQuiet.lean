module

public import MandelbrotArea.RimReturnGapLocalContact
public import MandelbrotArea.RescaleAligned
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
# Fixed parameter gains force smaller derivatives at nearby orbit points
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

/-- For a comparison factor and a proposed gain there is a fixed
radius factor, independent of the parameter and derivative bound.
The radius also includes the terminal derivative as a factor. -/
public theorem quiet (a : 1 ≤ A) (p : 0 < ε) :
    ∃ C : ℝ, 68 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → Pinned c (n+1) A C →
        Contacts.gain c n < ε := by
  obtain ⟨K,k,t⟩ := forced_marked p
  obtain ⟨C,M,Y,o,h⟩ := isolated (Rescaling.travelCost ε) k a
  refine ⟨C,Y,?_⟩
  intro c B s g b
  filter_upwards [t s g b o] with n v
  intro f l
  by_contra! u
  obtain ⟨R,r,D,e,w,m,x⟩ := v f u
  exact h (fun _ _ j ↦ s.2 (mem_iUnion.mpr ⟨_,j⟩)) l w m e x

public theorem Pinned.failure
    (h : ¬ Pinned c (n+1) A C) (a : 1 ≤ A) (o : 0 ≤ C) (w : ‖dyn c (n+1)‖ ≤ A) :
    ∃ m < n, A*‖dyn c (m+1)‖ < ‖dyn c (n+1)‖ ∧ ∀ y ∈ zeros c n,
      dist (critical (m+1) c) (critical (n+1) c) ≤ C*dist y c*‖dyn c (n+1)‖ := by
  unfold Pinned at h
  push Not at h
  obtain ⟨d,_,b,i,t,u,z⟩ := h
  have i₀ : 0 < i := by
    by_contra! v
    rw [Nat.eq_zero_of_le_zero v,show ‖dyn c 0‖=1 by simp [dyn,orbit],mul_one] at z
    exact z.not_ge w
  have k : i < n+1 := by
    refine t.lt_of_ne ?_
    rintro rfl
    exact z.not_ge (le_mul_of_one_le_left (norm_nonneg _) a)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.ne'
  refine ⟨m,by omega,z,?_⟩
  rintro y ⟨j,q,e⟩
  exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (b j (by omega) y e) o) (norm_nonneg _))

public theorem close (a : 1 ≤ A) (p : 0 < ε) :
    ∃ C : ℝ, 68 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n →
        ∃ m < n, A*‖dyn c (m+1)‖ < ‖dyn c (n+1)‖ ∧ ∀ y ∈ zeros c n,
          dist (critical (m+1) c) (critical (n+1) c) ≤ C*dist y c*‖dyn c (n+1)‖ := by
  obtain ⟨C,v,g⟩ := quiet a p
  refine ⟨C,v,?_⟩
  intro c s h
  filter_upwards [g s h (one_pos.trans_le a)] with n t
  intro l y
  exact Pinned.failure (fun z ↦ y.not_gt (t l z)) a (by linarith only [v]) l

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
