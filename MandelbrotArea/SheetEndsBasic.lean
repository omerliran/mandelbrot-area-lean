module

public import MandelbrotArea.SheetCountMain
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
# Two accessible ends determine a lift when their images differ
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
  {X' Y' : Side S}

public theorem FromMark.step (h : FromMark (P ∘ quad x)^[j+1] G X r a) :
    FromMark (P ∘ quad x)^[j] ((P ∘ quad x) ∘ G) X r ((P ∘ quad x) a) := by
  obtain ⟨i,z,γ,l,k,b,e⟩ := h.cap
  refine ⟨⟨?_,h.sheet.over⟩,h.mark,i,z,projectPath x P γ,l,k,?_,?_⟩
  · exact (push_cont x P 1).comp_continuousOn h.sheet.cont
  · exact OpenCap.project (j := 1) (x := x) (P := P)
      (M := (P ∘ quad x)^[j] ⁻¹' S.marks) (U := (P ∘ quad x)^[j] ⁻¹' S.pool i r) b
  exact congrArg (P ∘ quad x) e

public theorem FromMark.descend (h : FromMark (P ∘ quad x)^[j+1] G X r a)
    (k : FromMark (P ∘ quad x)^[j+1] R X r a)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (v : a ≠ 0) (l : EqOn ((P ∘ quad x) ∘ G) ((P ∘ quad x) ∘ R) disk) :
    EqOn G R disk := by
  obtain ⟨i,t⟩ := X.canonical
  obtain ⟨w,b⟩ := X.low_nonempty p
  obtain ⟨γ,f,u⟩ := sheet_test d p q c pos e a (j+1) (show X.atLabel i from t) b
  exact PhysicalSheet.unique c e h.sheet k.sheet b.1
    (tipValues_injective c f j v (u G h) (u R k) (l b.1))

/-- Two fixed ends recover a normalized sheet whenever their
endpoints never visit zero simultaneously before the last image. -/
public theorem FromMark.separated (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (w : Disjoint (criticalTimes x P j a) (criticalTimes x P j b))
    (h : FromMark (P ∘ quad x)^[j] G X r a) (k : FromMark (P ∘ quad x)^[j] R X r a)
    (u : FromMark (P ∘ quad x)^[j] G Y r b) (v : FromMark (P ∘ quad x)^[j] R Y r b) :
    EqOn G R disk := by
  induction j generalizing a b G R with
  | zero => exact fun z t => (h.sheet.over z t).trans (k.sheet.over z t).symm
  | succ j ih =>
    have w' : Disjoint (criticalTimes x P j ((P ∘ quad x) a))
        (criticalTimes x P j ((P ∘ quad x) b)) := by
      refine Finset.disjoint_left.mpr fun {t} ht kt => ?_
      obtain ⟨p₁,q₁⟩ := mem_criticalTimes.mp ht
      obtain ⟨p₂,q₂⟩ := mem_criticalTimes.mp kt
      exact Finset.disjoint_left.mp w (mem_criticalTimes.mpr ⟨Nat.succ_lt_succ p₁,q₁⟩)
        (mem_criticalTimes.mpr ⟨Nat.succ_lt_succ p₂,q₂⟩)
    have l := ih w' h.step k.step u.step v.step
    by_cases t : a = 0
    · have z : b ≠ 0 := fun y => Finset.disjoint_left.mp w
        (mem_criticalTimes.mpr ⟨Nat.succ_pos j,t⟩) (mem_criticalTimes.mpr ⟨Nat.succ_pos j,y⟩)
      exact u.descend v d p q c pos e z l
    exact h.descend k d p q c pos e t l

public theorem criticalTimes_disjoint (w : (P ∘ quad x)^[j] a ≠ (P ∘ quad x)^[j] b) :
    Disjoint (criticalTimes x P j a) (criticalTimes x P j b) := by
  refine Finset.disjoint_left.mpr fun {t} h k => w ?_
  obtain ⟨ht,v⟩ := mem_criticalTimes.mp h
  have u := (mem_criticalTimes.mp k).2
  calc (P ∘ quad x)^[j] a = (P ∘ quad x)^[j-t+t] a := by rw [Nat.sub_add_cancel ht.le]
       _ = (P ∘ quad x)^[j-t+t] b := by
        rw [iterate_add_apply,iterate_add_apply,v,u]
       _ = (P ∘ quad x)^[j] b := by rw [Nat.sub_add_cancel ht.le]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
