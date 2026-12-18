module

public import MandelbrotArea.RescaleAligned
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

/-!
# Small returns and the labels of a fixed renormalization
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

variable {H : ℝ} {V : Set ℂ}

/-- No sufficiently small critical orbit point has a nonzero label
at this fixed renormalization. -/
public theorem label_radius (s : InfiniteReturns c) (h : Level c p U V) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : ℕ, ‖critical i c‖ < r → p ∣ i+1 := by
  have z : (0:ℂ) ∈ orbitSet c :=
    subset_closure (show (0:ℂ) ∈ range (point c 0) from ⟨0,rfl⟩)
  have t : (0:ℂ) ∈ tile c p U 0 := ⟨_,h.critical,rfl⟩
  have e : ∀ᶠ x in 𝓝 (0:ℂ), ∀ i ∈ Finset.range p, x ∈ tile c p U i → i = 0 := by
    apply (Finset.eventually_all _).mpr
    intro i a
    have o := Finset.mem_range.mp a
    by_cases v : i = 0
    · exact Eventually.of_forall (fun _ _ ↦ v)
    have b : (0:ℂ) ∈ (tile c p U i)ᶜ := fun m ↦
      v ((label s h z).unique ⟨o,m⟩ ⟨h.pos,t⟩)
    filter_upwards [(tile_family h o.le).finite.isClosed.isOpen_compl.mem_nhds b] with x g
    exact fun f ↦ (g f).elim
  obtain ⟨r,l,d⟩ := Metric.mem_nhds_iff.mp (show {x | ∀ i ∈ Finset.range p, x ∈ tile c p U i → i = 0}
    ∈ 𝓝 (0:ℂ) from e)
  refine ⟨r,l,fun i a ↦ Nat.dvd_of_mod_eq_zero ?_⟩
  have b := h.visit (i+1)
  rw [zero_start] at b
  exact d (mem_ball_zero_iff.mpr a) _ (Finset.mem_range.mpr (Nat.mod_lt _ h.pos)) b

public theorem Two.terminal_small (y : Two c w n B i j l) (s : c ∈ exceptional)
    (v : Transported c w n H) (k : 1 ≤ K) (f : 4*price H K * 10000^2 < B^2) :
    K * ‖critical j c‖^2 < 2 := by
  by_contra! t
  have b : ‖c‖ ≤ 2 := critical_bound s.1 0
  have g : j+1+0 < n := by have := y.index; have := y.pos; omega
  have r := (v K k j 0 g 0 rfl).lower (by
    rw [sqsize,← critical_eq,dist_zero_left]
    exact b.trans t)
  rw [dist_zero_left,sqsize] at r
  have p := zero_le_one.trans (price_one k H)
  have a := pow_le_pow_left₀ (by have := y.big; positivity) y.small 2
  rw [mul_pow] at a
  linarith only [f,mul_le_mul_of_nonneg_left a p,mul_le_mul_of_nonneg_left r (sq_nonneg B),
    mul_le_mul_of_nonneg_left (outside_small s.2) (sq_nonneg B)]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
