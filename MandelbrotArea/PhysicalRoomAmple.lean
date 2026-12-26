module

public import MandelbrotArea.PhysicalRoomImprove
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Uniform physical room gives the original coverage inequality
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}
  {ε : Sizes → ℝ} {l₀ : Sizes → ℕ}

/-- A common Euclidean improvement on actual physical pieces suffices.
The conclusion is the original component-area coverage inequality. -/
public theorem ample_of_room (p : 0 < α) (q : 0 < C) (u : ∀ b, 0 < ε b)
    (w : ∃ᶠ m : ℕ in atTop,
      (∃ U V, Primitive c (m+1) U V) ∧ Improve α C ε l₀ m c) : Ample c := by
  obtain ⟨b,f⟩ := sizes_of_room p q
  obtain ⟨J,v⟩ := frontier_room b u α C l₀
  obtain ⟨k,N,e,_,r⟩ := recovery_suffices b J (l₀ b + J + 20)
  apply r
  apply (w.and_eventually v).mono
  rintro m ⟨⟨⟨U,V,h⟩,t⟩,a⟩
  obtain ⟨K,⟨E,D,o⟩,z,d,g,l⟩ := t.initial u h
  obtain ⟨ψ,φ,bh⟩ := f o z d g
  have base : Full b m c ψ φ := ⟨fun n => bh n (fun j _ => l j)⟩
  refine ⟨⟨ψ,φ,base.all N⟩,?_⟩
  intro n y _ x j χ τ weak visits
  obtain ⟨_,⟨_,_,s⟩,xv,small,one,orbit⟩ :=
    a t ⟨ψ,φ,base⟩ (e.trans y) x j χ τ weak visits
  obtain ⟨ψ',φ',b'⟩ := f s xv small one
  exact ⟨ψ',φ',b' n orbit⟩

/-- In particular it is enough to prove the geometric estimate at all
sufficiently high primitive periods of a given infinite tower. -/
public theorem primitive_ample (h : PrimitiveInfinite c) (p : 0 < α) (q : 0 < C)
    (u : ∀ b, 0 < ε b)
    (w : ∀ᶠ m : ℕ in atTop, (∃ U V, Primitive c (m+1) U V) → Improve α C ε l₀ m c) :
    Ample c := by
  obtain ⟨d,U,V,v,_,r,_⟩ := h
  have t : ∃ᶠ m : ℕ in atTop, ∃ E D, Primitive c (m+1) E D := by
    apply frequently_atTop.mpr
    intro k
    obtain ⟨i,l⟩ := (v.tendsto_atTop.eventually (eventually_gt_atTop k)).exists
    refine ⟨d i-1,by omega,U i,V i,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d i)]
    exact r i
  exact ample_of_room p q u ((t.and_eventually w).mono (fun _ j => ⟨j.1,j.2 j.1⟩))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
