module

public import MandelbrotArea.EveryAngle
public import MandelbrotArea.CenterGapUniform
public import MandelbrotArea.ParentArc
public import MandelbrotArea.ShortLift
public import MandelbrotArea.PerturbHarnack
public import MandelbrotArea.InfiniteCoverageDisks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic lifting of marked cycles and the critical-value condition
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle
variable {U : ↑components} {c a z t w v u : ℂ} {R S r d D ε δ : ℝ} {n p q m k j : ℕ}
  {V W : Set ℂ} {f g F G : ℂ → ℂ}

/-- The remaining critical-value question concerns strictly repelling cycles.
This condition asks only for invertibility in the specified annulus. -/
@[expose] public def Regular (R : ℝ) : Prop :=
  ∀ {c z : ℂ} {n : ℕ}, ExactMark c z (n+1) → 1 < ‖mulAt c z (n+1)‖ →
    ‖mulAt c z (n+1)‖ < R → Bijective (fderiv ℂ (cycleSystem n) (c,z))

/-- A parameter sheet may fold. At the multiplier 1 only the fixed-point
equations are required, since the limiting period can drop there. -/
public structure Sheet (U : ↑components) (R : ℝ) (F : ℂ → ℂ) : Prop where
  one : 1 < R
  analytic : AnalyticOnNhd ℂ F (ball 0 R)
  agrees : EqOn F (Dirichlet.g U) (ball 0 1)
  fibers : ∀ w ∈ ball (0:ℂ) R, ∃ z : ℂ,
    point (F w) z (period U) = z ∧ mulAt (F w) z (period U) = w ∧
    (w ≠ 1 → ExactMark (F w) z (period U))

/-- A single analytic lift through a compact marking domain. This applies
both to the multiplier equation and to the periodic-point equation. -/
public theorem lift_compact {K : Set (ℂ × ℂ)} {A : ℂ × ℂ → ℂ × ℂ}
    {P : ℂ → ℂ × ℂ} {x : ℂ × ℂ} (compact : IsCompact K)
    (an : ∀ a, AnalyticAt ℂ A a) (op : IsOpen V) (cv : Convex ℝ V)
    (h : AnalyticOnNhd ℂ P V)
    (reg : ∀ y ∈ K, ∀ w ∈ V, A y = P w →
      y ∈ interior K ∧ Bijective (fderiv ℂ A y))
    (xt : t ∈ V) (mem : x ∈ K) (start : A x = P t) :
    ∃ Z : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ Z V ∧ Z t = x ∧
      ∀ w ∈ V, Z w ∈ K ∧ A (Z w) = P w := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let _ : ContractibleSpace V := cv.contractibleSpace ⟨t,xt⟩
  let _ : LocallyPathConnectedSpace V := op.locallyPathConnectedSpace
  have eligible (y) (m : y ∈ K) (u : A y ∈ P '' V) :
      y ∈ interior K ∧ Bijective (fderiv ℂ A y) := by
    obtain ⟨w,hw,e⟩ := u
    exact reg y m w hw e.symm
  have loc : IsLocalHomeomorphOn A (K ∩ A ⁻¹' (P '' V)) := by
    intro y hy
    let L := fderiv ℂ A y
    let i := (LinearEquiv.ofBijective L.toLinearMap
      (eligible y hy.1 hy.2).2).toContinuousLinearEquiv
    have d : HasStrictFDerivAt A i.toContinuousLinearMap y := (an y).hasStrictFDerivAt
    exact ⟨d.toOpenPartialHomeomorph _,d.mem_toOpenPartialHomeomorph_source,rfl⟩
  have cover : IsCoveringMapOn (K.domRestrict A) (P '' V) := by
    have co : Continuous A := continuous_iff_continuousAt.mpr (fun y ↦ (an y).continuousAt)
    change IsCoveringMapOn (A ∘ (Subtype.val : K → ℂ × ℂ)) _
    apply IsCoveringMapOn.of_isLocalHomeomorphOn (co.comp continuous_subtype_val)
    exact loc.comp (restrict_open fun y hy ↦ (eligible _ y.property hy).1)
      (fun y hy ↦ ⟨y.property,hy⟩)
  let p : C(V,ℂ × ℂ) := ⟨V.domRestrict P,continuousOn_iff_continuous_domRestrict.mp h.continuousOn⟩
  obtain ⟨g,⟨base,eq⟩,_⟩ := cover.existsUnique_continuousMap_lifts p
    (a₀ := ⟨t,xt⟩) (e₀ := ⟨x,mem⟩) start (fun y ↦ mem_image_of_mem P y.property)
  let Z := fun w ↦ if u : w ∈ V then (g ⟨w,u⟩).val else x
  have val (w) (u : w ∈ V) : Z w = (g ⟨w,u⟩).val := by simp [Z,u]
  have ct : ContinuousOn Z V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr (fun y ↦ (val _ y.property).symm)
  have solves (w) (u : w ∈ V) : Z w ∈ K ∧ A (Z w) = P w := by
    rw [val _ u]
    exact ⟨(g _).property,congrFun eq ⟨w,u⟩⟩
  refine ⟨Z,?_,(val _ xt).trans (congrArg Subtype.val base),solves⟩
  intro w hw
  obtain ⟨m,e⟩ := solves w hw
  have i := (reg _ m w hw e).2
  obtain ⟨I,ia,_,left,_⟩ := invert (an (Z w)) e (fun y l ↦ i.1 (l.trans (map_zero _).symm))
  apply (ia.comp_of_eq (h w hw) rfl).congr
  filter_upwards [op.eventually_mem hw,(ct.continuousAt (op.mem_nhds hw)).eventually left]
    with y hy k
  rw [(solves _ hy).2] at k
  exact k

end
end MandelbrotArea.Periods.Sheets
