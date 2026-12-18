module

public import MandelbrotArea.SurgeryContact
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
# Parameter windows with width proportional to distance travelled
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


@[expose] public def wide (c : ℂ) (L : ℝ) (K : Set ℂ) :=
  {x | dist c x < L * infDist x Kᶜ}

public lemma wide_open : IsOpen (wide c L K) :=
  isOpen_lt (continuous_const.dist continuous_id) (continuous_const.mul
    (continuous_infDist_pt Kᶜ))

public lemma wide_le (h : x ∈ closure (wide c L K)) :
    dist c x ≤ L * infDist x Kᶜ :=
  closure_minimal (fun _ v ↦ le_of_lt (show dist c _ < L * infDist _ Kᶜ from v))
    (isClosed_le (continuous_const.dist continuous_id)
      (continuous_const.mul (continuous_infDist_pt Kᶜ))) h

public lemma wide_start (l : 0 < L) (o : IsOpen K) (h : c ∈ K) (u : Kᶜ.Nonempty) :
    c ∈ wide c L K := by
  obtain ⟨z,m,t⟩ := o.isClosed_compl.exists_infDist_eq_dist u c
  exact lt_of_eq_of_lt (dist_self c) (mul_pos l (t.symm ▸ dist_pos.mpr (by
    rintro rfl
    exact m h)))

public lemma wide_inside (l : 0 < L) (h : c ∈ K) :
    closure (wide c L K) ⊆ K := by
  intro x m
  by_contra d
  have k := (wide_le m).trans (mul_le_mul_of_nonneg_left
    (infDist_le_dist_of_mem (show x ∈ Kᶜ from d)) l.le)
  rw [dist_self,mul_zero] at k
  exact d ((dist_le_zero.mp k) ▸ h)

public lemma wide_disk (l : 0 < L) (m : x ∈ closure (wide c L K)) :
    ball x (dist c x/L) ⊆ K := by
  intro z h
  by_contra d
  have k := (wide_le m).trans (mul_le_mul_of_nonneg_left
    (infDist_le_dist_of_mem (show z ∈ Kᶜ from d)) l.le)
  rw [dist_comm x z,mul_comm] at k
  exact (mem_ball.mp h).not_ge ((div_le_iff₀ l).mpr k)

public lemma wide_contact (o : IsOpen K) (u : Kᶜ.Nonempty) (m : x ∈ frontier (wide c L K)) :
    ∃ z ∈ Kᶜ, dist c x = L * dist x z := by
  have v : x ∉ wide c L K := by simpa only [wide_open.interior_eq] using m.2
  obtain ⟨z,h,t⟩ := o.isClosed_compl.exists_infDist_eq_dist u x
  exact ⟨z,h,t ▸ le_antisymm (wide_le m.1) (not_lt.mp v)⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
