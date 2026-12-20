module

public import MandelbrotArea.TileGrowthResidues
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
# Residues represented by many large tiles
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Many large tiles over a prescribed residue, along arbitrarily
high levels. The modulus need not itself be a level. -/
@[expose] public def Many (c : ℂ) (t : ℝ) (m i : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ᶠ n : ℕ in atTop, ∃ P Q : Set ℂ,
    Level c n P Q ∧ n ≤ N*((large c n P t).filter fun l ↦ l%m = i).card

/-- If a residue is represented by sufficiently many large tiles,
any intermediate level has a large tile above that residue. -/
public lemma class_data {P Q : Set ℂ} (h : Level c q U V) (g : Level c n P Q)
    (v : q ∣ n) (d : m ∣ q) (j : Fin q)
    (a : n ≤ N*(((large c n P t).filter fun l ↦ l%m = i).filter
      fun l ↦ l%q = j.val).card) :
    j.val%m = i ∧ t < width c q U j.val ∧
      n ≤ N*((large c n P t).filter fun l ↦ l%q = j.val).card := by
  have R := g.pos.trans_le a
  obtain ⟨l,H⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left R)
  obtain ⟨J,K⟩ := Finset.mem_filter.mp H
  obtain ⟨Z,F⟩ := Finset.mem_filter.mp J
  refine ⟨?_,?_,a.trans (Nat.mul_le_mul_left _
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))))⟩
  · rw [← K,Nat.mod_mod_of_dvd l d]
    exact F
  · rw [← K]
    exact (Finset.mem_filter.mp Z).2.trans_le (projection h g v l)

public lemma first_many (s : InfiniteReturns c)
    (w : ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V → 1/2 < fraction c q U t) :
    Many c t 1 0 := by
  refine ⟨2,by decide,?_⟩
  apply ((infinite_iff.mp s).and_eventually w).mono
  rintro q ⟨⟨U,V,h⟩,G⟩
  have Y := G U V h
  rw [fraction,div_lt_div_iff₀ (by norm_num) (show 0 < (q:ℝ) by exact_mod_cast h.pos),
    one_mul,mul_comm _ (2:ℝ)] at Y
  refine ⟨_,_,h,?_⟩
  simp only [Nat.mod_one,Finset.filter_true]
  exact_mod_cast Y.le

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
