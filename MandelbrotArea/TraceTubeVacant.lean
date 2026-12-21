module

public import MandelbrotArea.TraceTubeBudget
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A missing annulus from a uniform time gap
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def EmptyBand (c z : ℂ) (n : ℕ) (t : ℝ) (j : ℕ) :=
  ∀ i ≤ n, ‖(quad c)^[i] z‖ < t^j → ‖(quad c)^[i] z‖ ≤ t^(j+1)

public lemma spacing {T : ℕ} (u : Quiet c n T r) (p : 0 < T)
    (l : i ≤ n) (m : j ≤ n) (a : ‖(quad c)^[i] z‖ ≤ 2*r)
    (b : ‖(quad c)^[j] z‖ ≤ 2*r) (w : i/T = j/T) : i = j := by
  suffices g : ∀ i j : ℕ, j ≤ n → ‖(quad c)^[i] z‖ ≤ 2*r →
      ‖(quad c)^[j] z‖ ≤ 2*r → i/T = j/T → ¬i < j by
    exact le_antisymm (le_of_not_gt (g j i l b a w.symm)) (le_of_not_gt (g i j m a b w))
  intro i j h A B W e
  have d : T ≤ j-i := by
    apply u _ A (j-i) (by omega) (by omega)
    rwa [← iterate_add_apply,Nat.sub_add_cancel e.le]
  have q := Nat.div_add_mod i T
  have v := Nat.div_add_mod j T
  have x := Nat.mod_lt j p
  rw [← W] at v
  omega

public theorem empty_band {T : ℕ} (p : 0 < t) (b : t ≤ 1)
    (u : Quiet c n T (t^64)) (y : 0 < T) (d : n < 63*T) (z : ℂ) :
    ∃ j : ℕ, 64 ≤ j ∧ j < 128 ∧ EmptyBand c z n t j := by
  by_contra! q
  have G (j : ℕ) : ∃ i, j < 64 →
      i ≤ n ∧ ‖(quad c)^[i] z‖ < t^(64+j) ∧ t^(64+j+1) < ‖(quad c)^[i] z‖ := by
    by_cases l : j < 64
    · have w := q (64+j) (by omega) (by omega)
      rw [EmptyBand] at w
      push Not at w
      obtain ⟨i,h,a,k⟩ := w
      exact ⟨i,fun _ ↦ ⟨h,a,k⟩⟩
    exact ⟨0,fun g ↦ (l g).elim⟩
  choose I H using G
  have M : MapsTo (fun j ↦ I j/T) ↑(Finset.range 64) ↑(Finset.range (n/T+1)) := by
    intro j l
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (H j
      (Finset.mem_range.mp l)).1))
  obtain ⟨i,l,j,m,e,w⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range,Finset.card_range]; exact
      (show n/T+1 < 64 from by have := (Nat.div_lt_iff_lt_mul y).mpr d; omega)) M
  have U (j : ℕ) (a : j ∈ Finset.range 64) : ‖(quad c)^[I j] z‖ ≤ 2*t^64 :=
    ((H j (Finset.mem_range.mp a)).2.1.le.trans
      (pow_le_pow_of_le_one p.le b (by omega : 64 ≤ 64+j))).trans
      (by linarith only [show 0 ≤ t^64 by positivity])
  obtain ⟨a,g,x⟩ := H i (Finset.mem_range.mp l)
  obtain ⟨f,k,v⟩ := H j (Finset.mem_range.mp m)
  have E := spacing u y a f (U i l) (U j m) w
  rw [E] at g x
  rcases lt_or_gt_of_ne e with o|o
  · exact x.not_ge (k.le.trans (pow_le_pow_of_le_one p.le b (by omega)))
  exact v.not_ge (g.le.trans (pow_le_pow_of_le_one p.le b (by omega)))
end Tube

end
end MandelbrotArea.Periods.Backward
