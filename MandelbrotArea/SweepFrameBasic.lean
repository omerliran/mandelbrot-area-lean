module

public import MandelbrotArea.SeamSquareMain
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

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed strips with open-time injectivity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Λ : Type} {M K : Set ℂ} {b u t v r : I} {z : ℂ}
  {l k : Λ} {J : ℂ → ℂ}

/-- Simultaneous strips in the plane. Only the open-time values
are required to be disjoint. The two ends may have the same mark. -/
public structure Sweep (Λ : Type) (M : Set ℂ) where
  atPt : Λ → I × I → ℂ
  cont : ∀ l, Continuous (atPt l)
  start : ∀ l u, atPt l (u,0) ∈ M
  finish : ∀ l u, atPt l (u,1) ∈ M
  away : ∀ l u t, t ∈ Ioo (0 : I) 1 → atPt l (u,t) ∉ M
  joint : ∀ l k u v t r, t ∈ Ioo (0 : I) 1 → r ∈ Ioo (0 : I) 1 →
    atPt l (u,t) = atPt k (v,r) → l = k ∧ u = v ∧ t = r

variable (W : Sweep Λ M)

/-- The central paths together with all marks. -/
@[expose] public def Sweep.trace (b : I) : Set ℂ :=
  M ∪ ⋃ l, range (fun t : I => W.atPt l (b,t))

public theorem Sweep.trace_mem (l : Λ) (b t : I) : W.atPt l (b,t) ∈ W.trace b :=
  Or.inr (mem_iUnion.mpr ⟨l,t,rfl⟩)

public theorem Sweep.trace_cases (h : z ∈ W.trace b) (a : z ∉ M) :
    ∃ l t, t ∈ Ioo (0 : I) 1 ∧ W.atPt l (b,t) = z := by
  obtain ⟨l,t,rfl⟩ := mem_iUnion.mp (h.resolve_left a)
  refine ⟨l,t,⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) ?_,
    lt_of_le_of_ne (show t ≤ 1 from t.property.2) ?_⟩,rfl⟩
  · rintro rfl
    exact a (W.start l b)
  · rintro rfl
    exact a (W.finish l b)

public theorem Sweep.single (l : Λ) : InjOn (W.atPt l) seamSquare := by
  rintro ⟨u,t⟩ h ⟨v,r⟩ g e
  obtain ⟨-,rfl,rfl⟩ := W.joint _ _ _ _ _ _ h.2 g.2 e
  rfl

public theorem Sweep.in_trace (l : Λ) (u : I) (s : t ∈ Ioo (0 : I) 1) :
    W.atPt l (u,t) ∈ W.trace b ↔ u = b := by
  refine ⟨fun q => ?_,fun e => by rw [e]; exact W.trace_mem l b t⟩
  obtain ⟨k,r,h,e⟩ := W.trace_cases q (W.away l u t s)
  exact (W.joint l k u b t r s h e.symm).2.1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
