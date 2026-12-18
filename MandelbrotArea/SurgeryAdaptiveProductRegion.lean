module

public import MandelbrotArea.SurgeryAdaptiveProductChain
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
# Uniform comparison on corridors at the original critical scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace AdaptiveProduct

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
open PrefixPacking MovingProduct

public theorem region (b : 1 ≤ B) (v : 1 ≤ T) (t : 0 < η) (l : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {i : ℕ}, c ∉ attracting → Gap.Shielded c i B →
      (∀ δ : ℝ, 0 < δ → Growth.Crossing
        (Gap.PhaseTube.region c i T η (‖critical i c‖^2)) δ c x) →
      dist ((quad c)^[i] x) (critical i c) ≤ C * dist x c * ‖dyn c i‖ := by
  obtain ⟨β,e,g⟩ := Gap.ContactsAtScale.injective b
  obtain ⟨M,m,h⟩ := Gap.PhaseTube.injective b 1 v t l
  let ι := min β (1/M)
  have o : 0 < ι := lt_min e (by positivity)
  let ε := min (η/2/8) (ι/16)
  have w : 0 < ε := lt_min (by positivity) (by positivity)
  have p : ε ≤ 1 := (min_le_left _ _).trans (by linarith only [l])
  have k : 8*ε < ι := by
    linarith only [show ε ≤ ι/16 from min_le_right _ _,o]
  obtain ⟨C,r,U⟩ := move T w p k
  refine ⟨max 2 (C*(8/β)),by linarith only [le_max_left (2:ℝ) (C*(8/β))],?_⟩
  intro c x i s z y
  have f := Gap.PhaseHull.standard s b z
  have a := f.pos
  have y₀ := g s z le_rfl
  rw [critical_eq]
  have d : ‖deriv ((quad c)^[i]) c‖ = ‖dyn c i‖ := by rw [(state _ _ _).2.deriv];rfl
  rw [← d]
  rcases lt_or_ge (8*dist x c) (β*‖critical i c‖^2) with j|j
  · apply (physical_growth ((iterate_entire c i).mono (subset_univ _)) y₀ j).1.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) dist_nonneg) (norm_nonneg _)
  let S := Gap.PhaseTube.region c i T η (‖critical i c‖^2)
  have I (u) (J : Growth.Crossing S (ε*‖critical i c‖^2) c u) :
      InjOn ((quad c)^[i]) (ball u (ι*‖critical i c‖^2)) := by
    by_cases q : u = c
    · rw [q]
      exact y₀.mono (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) a.le))
    apply (h f s q ?_).mono
    · apply ball_subset_ball
      rw [← inv_mul_eq_div,← one_div]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) a.le
    exact fun P b l ↦ J P b (fun _ w _ e v ↦ l _ w _ e
      (v.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) a.le)))
  have H := (U a (fun _ m ↦ m.1) (y _ (mul_pos w a)) (iterate_entire c i) I).1
  have q : ‖critical i c‖^2 ≤ 8/β * dist x c := by
    rw [div_mul_eq_mul_div,le_div_iff₀' e]
    exact j
  exact H.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left q (zero_le_one.trans r)).trans (by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    (norm_nonneg _))

end AdaptiveProduct

end
end MandelbrotArea.Periods.Surgery
