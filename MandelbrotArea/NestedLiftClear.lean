module

public import MandelbrotArea.NestedLiftOne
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
# Clearing finitely many disks by simultaneous composition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {U V K L : Set ℂ}
  {f g F P C : ℂ → ℂ} {x y z : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}
  {A : I × ℂ → ℂ}

/-- Clear a finite union in one homotopy. At each induction step
choose the new motion using the final compact image so far.
The simultaneous composition stays off every mark. -/
public theorem Layout.clear_trace [Fintype Idx] (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (k : IsCompact K) (m : Disjoint K S.marks) (l : IsCompact L) (v : L ⊆ S.region) :
    ∃ A : I × ℂ → ℂ, Clearance S K L A := by
  have aux (s : Finset Idx) :
      ∃ A : I × ℂ → ℂ, Continuous A ∧ (∀ z, A (0,z) = z) ∧
        (∀ t, ∀ z ∈ L, A (t,z) = z) ∧ (∀ t, ∀ z ∈ K, A (t,z) ∉ S.marks) ∧
        (∀ i ∈ s, ∀ z ∈ K, A (1,z) ∉ S.island i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Prod.snd,continuous_snd,fun _ => rfl,fun _ _ _ => rfl,
        fun _ _ hz => disjoint_left.mp m hz,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
      obtain ⟨A,c,d,e,g,f⟩ := ih
      have kc := k.image (show Continuous (fun z => A (1,z)) from
        c.comp (continuous_const.prodMk continuous_id))
      have mc : Disjoint ((fun z => A (1,z)) '' K) S.marks := by
        apply disjoint_left.mpr
        rintro _ ⟨z,hz,rfl⟩
        exact g 1 z hz
      obtain ⟨Q,b,p,q,x,y,w⟩ := S.clear_one a i kc mc l v
      refine ⟨fun z => Q (z.1,A z), b.comp (continuous_fst.prodMk c),
        fun z => (p _).trans (d z),?_,fun t z hz => x t _ (g t z hz),?_⟩
      · intro t z hz
        exact (congrArg (fun u => Q (t,u)) (e t z hz)).trans (q t z hz)
      intro j hj z hz
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact y _ (mem_image_of_mem _ hz)
      exact w j (fun h => hi (h ▸ hs)) _ (f j hs z hz)
  obtain ⟨A,c,d,e,g,f⟩ := aux Finset.univ
  exact ⟨A,c,d,e,g,fun z hz => (S.outside _).mpr (fun i => f i (Finset.mem_univ i) z hz)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
