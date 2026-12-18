module

public import MandelbrotArea.SurgeryResidualProductForce
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Earliest record in a disk of prescribed derivative radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}

public theorem descend (p : 0 < d) (v : 0 < T) (a : 2 ≤ A) (c : ℂ) (n : ℕ) :
    ∃ i ≤ n, Record c i d A T ∧ ‖dyn c i‖ ≤ ‖dyn c n‖ ∧
      dist (critical i c) (critical n c) ≤ 2*T*(d*‖dyn c n‖) := by
  let P := fun i ↦ i ≤ n ∧
    dist (critical i c) (critical n c)+2*T*(d*‖dyn c i‖) ≤ 2*T*(d*‖dyn c n‖)
  have e : ∃ i, P i := ⟨n,le_rfl,by rw [dist_self,zero_add]⟩
  let i := Nat.find e
  have u : P i := Nat.find_spec e
  have w := u.2
  refine ⟨i,u.1,?_,?_,by linarith only [w,show 0 ≤ 2*T*(d*‖dyn c i‖) by positivity]⟩
  · intro j l h
    by_contra! b
    have q : 2*‖dyn c j‖ < ‖dyn c i‖ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (norm_nonneg _)) b
    have r := l.lt_of_ne fun j' ↦ by
      rw [j'] at q
      linarith only [q,norm_nonneg (dyn c i)]
    apply Nat.find_min e r
    refine ⟨l.trans u.1,?_⟩
    linarith only [dist_triangle (critical j c) (critical i c) (critical n c),w,h,
      mul_lt_mul_of_pos_left q (mul_pos v p)]
  apply le_of_mul_le_mul_left _ (mul_pos v p)
  linarith only [w,dist_nonneg (x:=critical i c) (y:=critical n c)]

public theorem last (p : 0 < d) (v : 0 < T) (a : 2 ≤ A) (c : ℂ) (n : ℕ) :
    ∃ m ≤ n, Record c m d A T ∧ ∀ i ≤ n, Record c i d A T → i ≤ m := by
  let L := (Finset.range (n+1)).filter (fun i ↦ Record c i d A T)
  obtain ⟨i,l,h,_⟩ := descend p v a c n
  have e : L.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩
  obtain ⟨w,q⟩ := Finset.mem_filter.mp (L.max'_mem e)
  exact ⟨_,Nat.le_of_lt_succ (Finset.mem_range.mp w),q,
    fun _ l k ↦ L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k⟩)⟩

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
