module

public import MandelbrotArea.EndAccessRegular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Compact disjoint closed rectangles reaching the physical boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

namespace Passage

/-- A buffered passage with its two end intervals and both outer leaves. -/
@[expose] public def box (E : Passage S) :=
  {z : ℂ | z ∈ fullBand ∧ z.re ∈ Icc (E.lo+1) (E.hi-1)}

public theorem box_sub (E : Passage S) : E.box ⊆ E.withRims :=
  fun _ m => ⟨m.1,E.wide_closed m.2⟩

public theorem box_compact (E : Passage S) : IsCompact E.box := by
  let U := Icc (E.lo+1) (E.hi-1) ×ˢ Icc (0:ℝ) 1
  have c : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have h : Complex.equivRealProdCLM.symm '' U = E.box := by
    ext z
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    exact and_comm
  rw [← h]
  exact c.image Complex.equivRealProdCLM.symm.continuous

public theorem box_inj (E : Passage S) : InjOn E.start.chart E.box :=
  E.rims_inj.mono E.box_sub

public theorem box_cont (E : Passage S) : ContinuousOn E.start.chart E.box :=
  E.chart_cont.mono E.box_sub

public theorem image_compact (E : Passage S) : IsCompact (E.start.chart '' E.box) :=
  E.box_compact.image_of_continuousOn E.box_cont

public theorem box_apart (h : ¬ E.paired F) :
    Disjoint (E.start.chart '' E.box) (F.start.chart '' F.box) :=
  (rims_apart h).mono (image_mono E.box_sub) (image_mono F.box_sub)

end Passage

public theorem Lane.boxes (S : Layout Idx) :
    Pairwise fun a b : Lane S =>
      Disjoint (a.rep.start.chart '' a.rep.box) (b.rep.start.chart '' b.rep.box) :=
  fun _ _ d => Passage.box_apart (separate S d)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
