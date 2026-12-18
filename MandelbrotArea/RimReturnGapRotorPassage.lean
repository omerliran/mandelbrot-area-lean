module

public import MandelbrotArea.RimReturnGapRotorAffine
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
# Limits of the rescaled marked orbits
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

namespace Rotor
variable {θ ν μ : ℝ}

variable {U : ℕ → ℂ → ℂ} {Z P : ℕ → ℂ} {E : ℕ → ℝ}

public lemma in_range (p : 0 < α) (e : Tendsto E atTop (𝓝 0))
    (w : Tendsto Z atTop (𝓝 z)) : ∀ᶠ n in atTop, 16*E n*‖Z n‖ < α := by
  have M := (e.const_mul 16).mul w.norm
  rw [mul_zero,zero_mul] at M
  exact M.eventually (gt_mem_nhds p)

public lemma motion_step (p : 0 < α) (H : ∀ n, Motion (U n) (Z n) (P n) A B K α (E n))
    (e : Tendsto E atTop (𝓝 0)) (h : Tendsto P atTop (𝓝 a))
    (d : Tendsto (fun n ↦ U n 0) atTop (𝓝 x))
    {W : ℕ → ℂ} (v : Tendsto W atTop (𝓝 z)) :
    Tendsto (fun n ↦ U n (W n)) atTop (𝓝 (x+a*z)) := by
  have G : Tendsto (fun n ↦ U n (W n)-(U n 0+P n*W n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have D := ((e.const_mul 256).mul (v.norm.pow 2)).div_const α
    rw [mul_zero,zero_mul,zero_div] at D
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ D
    filter_upwards [in_range p e v] with n L
    rw [le_div_iff₀ p,mul_comm]
    exact (H n).error _ L
  have J := G.add (d.add (h.mul v))
  simp only [sub_add_cancel,zero_add] at J
  exact J

public theorem motion_limit (p : 0 < α) (H : ∀ n, Motion (U n) (Z n) (P n) A B K α (E n))
    (e : Tendsto E atTop (𝓝 0)) (h : Tendsto P atTop (𝓝 a))
    (d : Tendsto (fun n ↦ U n 0) atTop (𝓝 x))
    (v : Tendsto Z atTop (𝓝 z)) : a = 1 ∧ 1 ≤ B*‖x‖ := by
  have M : Tendsto (fun n ↦ 1+E n) atTop (𝓝 1) := by
    simpa using e.const_add 1
  have t : ‖a‖ = 1 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' h.norm M (fun n ↦ (H n).upper)) ?_
    simpa using ge_of_tendsto' (M.mul h.norm) (fun n ↦ (H n).lower)
  let g : ℂ → ℂ := fun w ↦ x+a*w
  have T (j : ℕ) : Tendsto (fun n ↦ (U n)^[j] (Z n)) atTop (𝓝 (g^[j] z)) := by
    induction j with
    | zero => exact v
    | succ j ih =>
      simp only [iterate_succ_apply']
      exact motion_step p H e h d ih
  have U : ∀ j : ℕ, 0 < j → 1 ≤ B*dist (g^[j] z) z := by
    intro j l
    have Q : ∀ᶠ n in atTop, ∀ i ∈ Finset.range j, 16*E n*‖(U n)^[i] (Z n)‖ < α := by
      rw [eventually_all_finset]
      exact fun i _ ↦ in_range p e (T i)
    apply ge_of_tendsto (((T j).dist v).const_mul B)
    filter_upwards [Q] with n q
    exact (H n).separated j l (fun i w ↦ q i (Finset.mem_range.mpr w))
  have I := translation (x:=x) (z:=z) (B:=B) t U
  refine ⟨I,?_⟩
  simpa [g,I,dist_eq_norm] using U 1 one_pos

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
