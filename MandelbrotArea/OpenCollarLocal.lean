module

public import MandelbrotArea.OpenCollarStay
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moving one disk inside its assigned neighborhood
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X Y : Side S} {α : Idx → ℝ} {ε r s t : ℝ} {f g F : ℂ → ℂ}
  {x y z : ℂ} {K L : Set ℂ}
/-- The time-one map for one disk can be supported in a
prescribed low neighborhood and fix an exterior compact set. -/
public theorem Layout.pool_clear_one (S : Layout Idx) (i : Idx)
    (p : 0 < r) (q : r ≤ 1/2) (k : IsCompact K) (m : Disjoint K S.marks)
    (l : IsCompact L) (v : L ⊆ S.region) :
    ∃ f : ℂ → ℂ, Continuous f ∧ EqOn f id L ∧
      EqOn f id (S.pool i r)ᶜ ∧ MapsTo f (S.pool i r) (S.pool i r) ∧
      ∀ z ∈ K, f z ∉ S.island i := by
  obtain ⟨t,u,y,b⟩ := S.pool_small i p l v
  obtain ⟨g,d,e⟩ := S.pool_chart i u (y.trans_le q)
  have miss : g 0 ∉ K := by
    rw [e]
    exact fun h => disjoint_left.mp m h ⟨i,rfl⟩
  obtain ⟨A,c,_,a,h⟩ := Windows.clear_disk d (S.closedChart i).compact
    (S.island_pool i t) k miss
  obtain ⟨w,_,_,j⟩ := h 1
  have sub := S.pool_mono i y.le
  refine ⟨fun z => A (1,z), c.comp (continuous_const.prodMk continuous_id),
    fun z hz => j _ (disjoint_right.mp b hz),fun z hz => j _ (fun g => hz (sub g)),?_,a⟩
  intro z hz
  by_cases i₀ : z ∈ S.pool i t
  · exact sub (w _ i₀)
  change A (1,z) ∈ S.pool i r
  rwa [j z i₀]

/-- The only mark in this neighborhood is its own. -/
public theorem Layout.pool_mark (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (q : r ≤ 1/2) (h : z ∈ S.pool i r) : z ∈ S.marks ↔ z = S.chart i 0 := by
  constructor
  · rintro ⟨j,rfl⟩
    by_cases e : i = j
    · rw [e]
    exact False.elim (disjoint_left.mp (S.pool_disjoint a q e) h
      (S.island_pool j r (S.center_in j)))
  rintro rfl
  exact ⟨i,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
