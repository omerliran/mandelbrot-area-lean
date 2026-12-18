module

public import MandelbrotArea.Exterior
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Countable sums of area costs

On disjoint inverse images of a disk in the escaping annulus every
finite positive charge can pay a fixed positive cost only finitely
often. Invariance then forces the differential to vanish.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {V : ℕ → Set ℂ → ℝ}

public lemma series (a : ∀ j, Charge (V j)) (s : ∀ X, Summable fun j ↦ V j X) :
    Charge (fun X ↦ ∑' j, V j X) := by
  refine ⟨fun Y ↦ tsum_nonneg (fun j ↦ (a j).nonneg Y),
    fun l h ↦ (s _).tsum_le_tsum (fun j ↦ (a j).mono l h) (s _),?_⟩
  intro X Y h m l
  have v : ∀ j, V j (X ∪ Y) = V j X + V j Y := fun j ↦ (a j).add h m l
  simp only [v,(s X).tsum_add (s Y)]

public theorem vanishing_le {Q : ℂ → ℂ} {W : Set ℂ → ℝ}
    (h : c ∈ M) (v : Charge W) (a : Pays c Q W univ)
    (inv : ∀ y, Esc c y → ‖(2*y)^2 * Q (quad c y)‖ ≤ ‖Q y‖ + ‖Q (-y)‖)
    (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) : Q w = 0 := by
  by_contra ne
  obtain ⟨g,an,inj,s,dis,gw,dg⟩ := exterior_disk h lo hi
  let D := π * ‖deriv g 0‖^2 * ‖Q w‖
  have l : 0 < D := by unfold D; positivity
  obtain ⟨m,lt⟩ := exists_nat_gt (W (closedBall 0 4) / D)
  have sm := fun z hz ↦ (s z hz).2
  have k := v.finite dis (pulls_meas an inj) (fun i ↦ pulls_sub h i sm) m
  have t (i : ℕ) : D ≤ W (pulls c g i) := by
    unfold D
    rw [← gw]
    exact paid_pullback_le h v a inv i an inj sm (fun z hz ↦ ⟨0,(s z hz).1⟩) (subset_univ _)
  have u := (Finset.sum_le_sum (s := Finset.range m) (fun i _ ↦ t i)).trans k
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at u
  exact ((div_lt_iff₀ l).mp lt).not_ge u

public theorem vanishing {Q : ℂ → ℂ} {W : Set ℂ → ℝ}
    (h : c ∈ M) (v : Charge W) (a : Pays c Q W univ)
    (inv : ∀ y, Esc c y → Q y + Q (-y) = (2*y)^2 * Q (quad c y))
    (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) : Q w = 0 := by
  refine vanishing_le h v a ?_ lo hi
  intro y b
  rw [← inv _ b]
  exact norm_add_le _ _

end
end MandelbrotArea.Periods.SummableOrbit
