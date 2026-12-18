module

public import MandelbrotArea.SurgeryThin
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
# At a positive distance only an exceptional disk can support a very late narrow return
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


@[expose] public def away (c : ℂ) (L B : ℝ) (T : Set ℂ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ T, ‖point y 0 n‖ < ε →
    (∀ z ∈ ball y (dist c y/L), ‖dyn z n‖ ≤ B) →
    ball y (dist c y/(2*L)) ⊆ interior exceptional

public lemma exterior_away (b : 1 ≤ B) (u : ¬ball x (dist c x/L) ⊆ MandelbrotArea.M) :
    ∃ T ∈ 𝓝 x, away c L B T := by
  obtain ⟨z,m,e⟩ := Set.not_subset.mp u
  let T := {y | dist z y < dist c y/L}
  have o : IsOpen T := isOpen_lt (continuous_const.dist continuous_id)
    ((continuous_const.dist continuous_id).div_const _)
  refine ⟨T,o.mem_nhds (mem_ball.mp m),1,one_pos,?_⟩
  filter_upwards [large_tail e b 0,eventually_ge_atTop 1] with n y k t j _ h
  rw [tail_zero] at y
  exfalso
  exact y.not_ge ((h z (mem_ball.mpr j)).trans (by simpa only [pow_one] using pow_le_pow_right₀ b k))

public lemma attracting_away (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B)
    (g : ∀ V : ↑components, (central V).val = x →
      2*B*(2*L) < dist c (central V).val * jac V)
    (v : 0 < dist c x) (a : ball x (dist c x/L) ⊆ MandelbrotArea.M)
    (m : x ∈ attracting) : ∃ T ∈ 𝓝 x, away c L B T := by
  obtain ⟨δ,d,j⟩ := near_zero m a (div_pos v l)
  let T := {y | ball x (dist c x/(2*L)) ⊆ ball y (dist c y/L) ∧
    ∀ n, ‖critical n y‖ < δ → critical n x = 0}
  have t : T ∈ 𝓝 x := ((half_inclusion l v).and j).mono fun _ w ↦ ⟨w.1.2,w.2⟩
  refine ⟨T,t,δ,d,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n p y h z k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [point,zero_start] at z
  obtain ⟨V,rfl,f⟩ := Visits.LocalSize.hit (h.2 n z)
  exfalso
  exact (g V rfl).not_ge (cost u (by positivity) b p f (fun _ w ↦ k _ (h.1 w)))

public lemma local_away (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B)
    (g : ∀ V : ↑components, (central V).val = x →
      2*B*(2*L) < dist c (central V).val * jac V)
    (v : 0 < dist c x) : ∃ T ∈ 𝓝 x, away c L B T := by
  by_cases a : ball x (dist c x/L) ⊆ MandelbrotArea.M
  · by_cases m : x ∈ attracting
    · exact attracting_away u l b g v a m
    exact ⟨_,half_inclusion l v,1,one_pos,Eventually.of_forall fun _ _ h _ _ ↦
      h.1.trans (hidden a (div_pos v l) m)⟩
  exact exterior_away b a

end Terminal

end
end MandelbrotArea.Periods.Surgery
