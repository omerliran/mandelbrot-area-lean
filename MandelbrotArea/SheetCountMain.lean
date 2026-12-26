module

public import MandelbrotArea.SheetCountTest
public import MandelbrotArea.SheetCountMove
public import MandelbrotArea.SheetCountEvaluate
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
# A uniform count for all accessible sheets over one lifted end
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}

/-- Each possible sheet is detected by one endpoint of an exact
lift of one test path. -/
public theorem sheetSet_count (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) (X : Side S) (a : ℂ) (j : ℕ) :
    (sheetSet (P ∘ quad x)^[j] X r a).Finite ∧
      (sheetSet (P ∘ quad x)^[j] X r a).ncard ≤ 2 ^ (criticalTimes x P j a).card := by
  obtain ⟨i,h⟩ := X.canonical
  obtain ⟨w,k⟩ := X.low_nonempty p
  obtain ⟨γ,v,b⟩ := sheet_test d p q c pos e a j (show X.atLabel i from h) k
  obtain ⟨l,t⟩ := sheetSet_bound (w := ⟨w,k.1⟩) c e b
  exact ⟨l,t.trans (tipValues_count c v a j)⟩

/-- The count is independent of the cutoff. In fact a single
admissible cutoff contains all sheets that can occur at any cutoff. -/
public theorem sheetSet_largest
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) (X : Side S) (a : ℂ) (j : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧
      ∀ s : ℝ, s < 1/2 → sheetSet (P ∘ quad x)^[j] X s a ⊆ sheetSet (P ∘ quad x)^[j] X r a := by
  let U (r : ℝ) := sheetSet (P ∘ quad x)^[j] X r a
  let B := Ioo (0:ℝ) (1/2)
  let f (r : ℝ) := (U r).ncard
  have h (r) (hr : r ∈ B) : (U r).Finite ∧ f r ≤ 2 ^ (criticalTimes x P j a).card :=
    sheetSet_count d hr.1 hr.2 c pos e X a j
  have b : (f '' B).Finite :=
    (finite_Iic (2 ^ (criticalTimes x P j a).card)).subset
      (image_subset_iff.mpr fun t ht => (h t ht).2)
  have o : B.Nonempty := ⟨1/4,by constructor <;> norm_num⟩
  have mg : ∃ x, IsGreatest (f '' B) x := by
    have hn : b.toFinset.Nonempty := by
      obtain ⟨x,hx⟩ := o.image f
      exact ⟨x,b.mem_toFinset.mpr hx⟩
    exact ⟨_,b.mem_toFinset.mp (Finset.max'_mem _ hn),
      fun y hy => Finset.le_max' _ y (b.mem_toFinset.mpr hy)⟩
  obtain ⟨_,⟨r,hr,rfl⟩,mm⟩ := mg
  refine ⟨r,hr.1,hr.2,fun s hs => ?_⟩
  have u : max r s ∈ B := ⟨lt_max_of_lt_left hr.1,max_lt hr.2 hs⟩
  have v : U r = U (max r s) :=
    eq_of_subset_of_ncard_le (sheetSet_mono _ _ _ (le_max_left _ _))
      (mm (mem_image_of_mem f u)) (h _ u).1
  exact (sheetSet_mono _ _ _ (le_max_right r s)).trans v.symm.subset

/-- Over all cut heights and up to n periods the number of sheet
restrictions at the given inverse endpoint is at most two to the n. -/
public theorem sheetSet_periods
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) (X : Side S) (a : ℂ) (b : j ≤ n*(m+1)) :
    ∃ A : Set (↥disk → ℂ), A.Finite ∧ A.ncard ≤ 2 ^ n ∧
      ∀ {G : ℂ → ℂ} {r : ℝ}, r < 1/2 →
        FromMark (P ∘ quad x)^[j] G X r a → (fun z : ↥disk => G z) ∈ A := by
  obtain ⟨r,p,q,h⟩ := sheetSet_largest d c pos e X a j
  obtain ⟨s,t⟩ := sheetSet_count d p q c pos e X a j
  exact ⟨_,s,t.trans (Nat.pow_le_pow_right (by norm_num) (criticalTimes_bound c a b)),
    fun l k => h _ l k.mem⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
