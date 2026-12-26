module

public import MandelbrotArea.OpenCollarLocal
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
# Clearing a homotopy with a separate neighborhood at each end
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
/-- Clear a compact subset of the punctured plane to the open
exterior. Every end neighborhood maps into itself. This allows
the endpoints of a trimmed homotopy to move in their own bands. -/
public theorem Layout.pool_clear [Fintype Idx] (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) (k : IsCompact K) (m : Disjoint K S.marks)
    (l : IsCompact L) (v : L ⊆ S.region) :
    ∃ f : ℂ → ℂ, Continuous f ∧ EqOn f id L ∧ MapsTo f K S.region ∧
      ∀ i, MapsTo f (S.pool i r) (S.pool i r) := by
  have d := S.pool_disjoint a q
  have aux (s : Finset Idx) : ∃ f : ℂ → ℂ, Continuous f ∧ EqOn f id L ∧
      (∀ i ∈ s, ∀ z ∈ K, f z ∉ S.island i) ∧
      (∀ i ∉ s, ∀ z, f z ∈ S.pool i r → f z = z) ∧ ∀ i, MapsTo f (S.pool i r) (S.pool i r) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, continuous_id,fun _ _ => rfl,
        fun i hi => (Finset.notMem_empty i hi).elim,fun _ _ _ _ => rfl,fun _ _ h => h⟩
    | @insert i s hi ih =>
      obtain ⟨f,c,b,o,u,w⟩ := ih
      obtain ⟨g,t,e,n,j,x⟩ := S.pool_clear_one i p q k m l v
      refine ⟨g ∘ f,t.comp c,fun z h => (congrArg g (b h)).trans (e h),?_,?_,?_⟩
      · intro h hh z hz
        rw [comp_apply]
        by_cases i₀ : f z ∈ S.pool i r
        · rcases Finset.mem_insert.mp hh with rfl|hs
          · rw [u _ hi z i₀]
            exact x _ hz
          exact fun w₀ => disjoint_left.mp (d (show i ≠ h from fun b₀ => hi (b₀.symm ▸ hs))) (j i₀)
            (S.island_pool h r w₀)
        rw [n i₀]
        rcases Finset.mem_insert.mp hh with rfl|hs
        · exact fun h₀ => i₀ (S.island_pool _ _ h₀)
        exact o _ hs _ hz
      · intro h hh z hz
        have h₀ : h ≠ i ∧ h ∉ s := not_or.mp (hh ∘ Finset.mem_insert.mpr)
        by_cases m₀ : f z ∈ S.pool i r
        · exact False.elim (disjoint_left.mp (d h₀.1) hz (j m₀))
        change g (f z) ∈ S.pool h r at hz
        change g (f z) = z
        rw [n m₀,id_eq] at hz ⊢
        exact u h h₀.2 z hz
      intro h z hz
      rw [comp_apply]
      by_cases eq : h = i
      · subst h
        exact j (w _ hz)
      rw [n (disjoint_left.mp (d eq) (w _ hz))]
      exact w _ hz
  obtain ⟨f,c,b,o,_,w⟩ := aux Finset.univ
  exact ⟨f,c,b,fun z hz => (S.outside _).mpr (fun i => o i (Finset.mem_univ i) z hz),w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
