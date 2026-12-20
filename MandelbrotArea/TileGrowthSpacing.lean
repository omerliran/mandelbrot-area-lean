module

public import MandelbrotArea.TileGrowthStep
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
# Time spent near the critical point in a finite segment
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

public lemma no_short_loop (s : InfiniteReturns c) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {x : ℂ} {i : ℕ}, 0 < i → i ≤ N →
      ‖x‖ ≤ r → r < ‖(quad c)^[i] x‖ := by
  induction N with
  | zero => exact ⟨1,one_pos,by intros; omega⟩
  | succ n ih =>
    obtain ⟨r,p,G⟩ := ih
    have Y : (quad c)^[n+1] 0 = critical n c := by
      rw [critical_eq,iterate_succ_apply]
      simp [quad]
    have K := half_pos (norm_pos_iff.mpr (s.no_center n))
    have W : ∀ᶠ x in 𝓝 (0:ℂ), ‖critical n c‖/2 < ‖(quad c)^[n+1] x‖ :=
      ((entire c (n+1)).continuous.continuousAt.norm).eventually
        (lt_mem_nhds (by simp only [Y]; linarith only [K]))
    obtain ⟨δ,g,F⟩ := Metric.nhds_basis_closedBall.mem_iff.mp W
    refine ⟨min r (min δ (‖critical n c‖/2)),lt_min p (lt_min g K),?_⟩
    intro x i j l A
    rcases lt_or_eq_of_le l with h|rfl
    · exact (min_le_left ..).trans_lt (G j (by omega) (A.trans (min_le_left ..)))
    have t : x ∈ closedBall (0:ℂ) δ := by
      rw [mem_closedBall,dist_zero_right]
      exact A.trans ((min_le_right ..).trans (min_le_left ..))
    exact ((min_le_right ..).trans (min_le_right ..)).trans_lt (F t)

public lemma spacing_count (F : Finset ℕ) (h : ∀ i ∈ F, i < q)
    (p : ∀ i ∈ F, ∀ j ∈ F, i < j → i+N ≤ j) :
    N*F.card ≤ q+N := by
  let u := fun a : ℕ × ℕ ↦ a.1 + a.2
  have A : MapsTo u ↑(F ×ˢ Finset.range N) ↑(Finset.range (q+N)) := by
    rintro ⟨i,j⟩ H
    obtain ⟨a,b⟩ := Finset.mem_product.mp H
    exact Finset.mem_range.mpr (Nat.add_lt_add (h i a) (Finset.mem_range.mp b))
  have B₀ : InjOn u ↑(F ×ˢ Finset.range N) := by
    rintro ⟨i,x⟩ H ⟨j,y⟩ G e
    obtain ⟨a,b⟩ := Finset.mem_product.mp H
    obtain ⟨d,f⟩ := Finset.mem_product.mp G
    simp only [u] at e
    have X : x < N := Finset.mem_range.mp b
    have Y : y < N := Finset.mem_range.mp f
    have Z := p i a j d
    have W := p j d i a
    apply Prod.ext <;> simp only <;> omega
  simpa only [Finset.card_product,Finset.card_range,mul_comm F.card] using
    Finset.card_le_card_of_injOn u A B₀

/-- A uniform frequency bound for every orbit, not just the one
starting at the critical value. -/
public theorem frequency (s : InfiniteReturns c) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : ℂ) (q : ℕ),
      N*((Finset.range q).filter fun i ↦ ‖(quad c)^[i] x‖ ≤ r).card ≤ q+N := by
  obtain ⟨r,p,H⟩ := no_short_loop s N
  refine ⟨r,p,fun x q ↦ spacing_count _ ?_ ?_⟩
  · exact fun _ y ↦ Finset.mem_range.mp (Finset.mem_filter.mp y).1
  intro i a j b h
  by_contra! w
  have z := H (by omega : 0 < j-i) (by omega) (Finset.mem_filter.mp a).2
  rw [← iterate_add_apply,Nat.sub_add_cancel h.le] at z
  exact z.not_ge (Finset.mem_filter.mp b).2

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
