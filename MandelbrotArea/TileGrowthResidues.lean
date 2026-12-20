module

public import MandelbrotArea.TileGrowthShare
public import MandelbrotArea.PostcriticalPartition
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Two large residue classes of a positive density subset
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

variable {W : Finset ℕ}

/-- A residue class contains the average number of selected positions
or more. -/
public lemma pick_class (p : 0 < q) (W : Finset ℕ) :
    ∃ j : Fin q, W.card ≤ q*(W.filter (fun i ↦ i%q = j.val)).card := by
  have H : MapsTo (fun i ↦ i%q) ↑W ↑(Finset.range q) :=
    fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ p)
  obtain ⟨j,a,b⟩ := Finset.exists_le_of_sum_le
    (f:=fun _ ↦ W.card) (g:=fun j ↦ q*(W.filter (fun i ↦ i%q = j)).card)
    (show (Finset.range q).Nonempty from ⟨0,Finset.mem_range.mpr p⟩) (by
      rw [Finset.sum_const,smul_eq_mul,Finset.card_range,← Finset.mul_sum,
        ← Finset.card_eq_sum_card_fiberwise H])
  exact ⟨⟨j,Finset.mem_range.mp a⟩,b⟩

/-- Even after discarding one whole residue class, a set occupying
at least one N-th of the period retains at least one (2N)-th. -/
public lemma remove_class (p : 0 < q) (d : q ∣ n) (w : 2*N ≤ q)
    (h : ∀ i ∈ W, i < n) (u : n ≤ N*W.card) (j : ℕ) :
    n ≤ 2*N*(W.filter (fun i ↦ i%q ≠ j)).card := by
  let X := W.filter (fun i ↦ i%q = j)
  have G : X.card*q ≤ n := by
    have F := blocks {j} X (Finset.range n) p d
      (fun i a ↦ ⟨h i (Finset.mem_filter.mp a).1,
        Finset.mem_singleton.mpr (Finset.mem_filter.mp a).2⟩)
      (fun _ _ _ e _ _ ↦ Finset.mem_range.mpr e)
    simpa using F
  have D := (Nat.mul_le_mul_right X.card w).trans
    ((mul_comm q X.card).le.trans G)
  have H : X.card + (W.filter fun i ↦ i%q ≠ j).card = W.card :=
    Finset.card_filter_add_card_filter_not ..
  rw [← H,Nat.mul_add] at u
  rw [mul_assoc]
  rw [mul_assoc] at D
  omega


public lemma two_classes (p : 0 < q) (a : 0 < n) (d : q ∣ n) (w : 2*N ≤ q)
    (h : ∀ i ∈ W, i < n) (u : n ≤ N*W.card) :
    ∃ j k : Fin q, j ≠ k ∧
      n ≤ (2*N*q)*(W.filter (fun i ↦ i%q = j.val)).card ∧
      n ≤ (2*N*q)*(W.filter (fun i ↦ i%q = k.val)).card := by
  obtain ⟨j,J⟩ := pick_class p W
  let X := W.filter fun i ↦ i%q ≠ j.val
  have H := remove_class p d w h u j.val
  obtain ⟨k,K⟩ := pick_class p X
  have E := H.trans (Nat.mul_le_mul_left _ K)
  have V : j ≠ k := by
    rintro rfl
    have U : X.filter (fun i ↦ i%q = j.val) = ∅ := by
      ext i
      simp [X,and_assoc]
    rw [U,Finset.card_empty,mul_zero,mul_zero] at E
    omega
  refine ⟨j,k,V,?_,?_⟩
  · rw [mul_assoc (2*N)]
    exact u.trans (Nat.mul_le_mul (by omega) J)
  rw [mul_assoc (2*N)]
  exact E.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..)))))

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
