module

public import MandelbrotArea.SingleTestMove
public import MandelbrotArea.SingleTestReverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Transporting a single metric along a marked homotopy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {V : ℂ → ℝ} {F : Λ → ℂ → ℂ}
  {A D : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {z y : ℂ}
  {r : ℝ} {W : ℂ → ℝ} {v : I → ℂ} {X' Y Y' : Side S} {g R : ℂ → ℂ}
  {ξ η τ : C(I,ℂ)} {L : ℝ → ℂ} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

/-- A common test of one normalized sheet applies to every matched
rim segment. The deck transformation changes only the disk lift. -/
public theorem RimLift.matched (h : RimLift S Q R η v) (E : Passage S)
    (a₀ : PhysicalSheet S Q G) (m : SheetMatch G R E.start E.finish X Y)
    (l : LowStart X v) (u : LowFinish Y v)
    (q : a ≠ b) (p : ∀ t : I, η t = L (leafTime a b t))
    (test : StripTest (G ∘ E.start.lift) E.testBand V) :
    Tested V L (Ioo (min a b) (max a b)) := by
  obtain ⟨_,h',l',u'⟩ := h.align a₀ m l u
  exact h'.tested E l' u' q p test

/-- The physical time interval may be traversed in either direction.
The marked comparison must take place with every inverse mark retained. -/
public theorem FullClass.tested [Fintype Idx] (E : Passage S)
    (h : FullClass (P ∘ quad x)^[j] G E.start E.finish r τ)
    (k : FullClass (P ∘ quad x)^[j] R X Y s ξ)
    (g : PhysicalSheet S (P ∘ quad x)^[j] G)
    (t : RimLift S (P ∘ quad x)^[j] R η v)
    (l : LowStart X v) (u : LowFinish Y v)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (w : s < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (ne : a ≠ b) (y : ∀ t : I, η t = L (leafTime a b t))
    (test : StripTest (G ∘ E.start.lift) E.testBand V)
    (rel : Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ ∨
      Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ (backPath ξ)) :
    Tested V L (Ioo (min a b) (max a b)) := by
  rcases rel with r | r
  · exact t.matched E g (h.compare k g t.sheet d p q.le w.le c pos e r) l u ne y test
  obtain ⟨h',l',u',y'⟩ := t.reversed l u y
  rw [min_comm,max_comm]
  exact h'.matched E g (h.compare k.reverse g t.sheet d p q.le w.le c pos e r)
    l' u' ne.symm y' test

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
