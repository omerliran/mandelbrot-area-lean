module

public import MandelbrotArea.RailSelectionBasic
import Mathlib.Tactic.NormNum

/-!
# Avoiding two light rows of the rail intersection set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {U K K' : Set ℝ} {a b : ℝ} {R : Set (ℝ × ℝ)} {F H : ℂ → ℂ}

public theorem avoid_pair (p : volume {x : ℝ | (a,x) ∈ R} < 5)
    (q : volume {x : ℝ | (b,x) ∈ R} < 5) (u : volume.real U = 10) :
    ∃ s ∈ U, (a,s) ∉ R ∧ (b,s) ∉ R := by
  by_contra e
  have sub : U ⊆ {x : ℝ | (a,x) ∈ R} ∪ {x : ℝ | (b,x) ∈ R} := by
    intro s hs
    exact or_iff_not_imp_left.mpr fun ha => by_contra fun hb => e ⟨s,hs,ha,hb⟩
  have lt : volume U < 10 := calc
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ < 5 + 5 := ENNReal.add_lt_add p q
    _ = 10 := by norm_num
  have small := (ENNReal.toReal_lt_toReal lt.ne_top (by norm_num)).mpr lt
  rw [ENNReal.toReal_ofNat] at small
  exact u.not_lt small

public theorem crossPairs_miss (u : a ∈ K) (v : b ∈ K') (e : (a,b) ∉ crossPairs F H K K') :
    Disjoint (openRail F a) (openRail H b) := by
  by_contra h
  exact e ⟨u,v,h⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
