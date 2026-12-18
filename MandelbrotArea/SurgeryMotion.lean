module

public import MandelbrotArea.SurgeryScalar
public import MandelbrotArea.OrbitCharts
public import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Analytic perturbation of the target chart on a fixed smaller source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


public lemma tube {α : Type} [TopologicalSpace α] {K : Set α} (h : IsCompact K)
    {P : ℂ → α → Prop} (g : ∀ z ∈ K, ∀ᶠ y : ℂ × α in 𝓝 (c,z), P y.1 y.2) :
    ∀ᶠ x in 𝓝 c, ∀ z ∈ K, P x z := by
  let A := {y : ℂ × α | P y.1 y.2}
  have v : ({c} : Set ℂ) ×ˢ K ⊆ interior A := by
    rintro ⟨x,z⟩ ⟨m,k⟩
    change x = c at m
    subst x
    exact mem_interior_iff_mem_nhds.mpr (g z k)
  obtain ⟨U,V,o,_,m,l,u⟩ := generalized_tube_lemma isCompact_singleton h isOpen_interior v
  filter_upwards [o.mem_nhds (m (mem_singleton c))] with x b z t
  exact interior_subset (s:=A) (u (show (x,z) ∈ U ×ˢ V from ⟨b,l t⟩))

/-- The original squared-coordinate inverse, translated by the change
of parameter, followed by the perturbed quadratic orbit. -/
@[expose] public def moved (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) (i : ℕ) (x z : ℂ) :=
  point x (tailChart c n U ψ z + (x-c)) i

public lemma moved_step (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) (i : ℕ) (x z : ℂ) :
    moved c n U ψ (i+1) x z = (moved c n U ψ i x z)^2+x :=
  point_step _ _ _

public lemma moved_base (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) (i : ℕ) (z : ℂ) :
    moved c n U ψ i c z = track c n U ψ i z := by
  simp only [moved,sub_self,add_zero,point,track,comp_apply]

variable (chart : Charts c n U W φ ψ)
include chart

public lemma initial (x : ℂ) (i : ℕ) : moved c n U ψ i x 0 = critical i x := by
  rw [moved,chart.tail_zero,add_sub_cancel,point,critical_eq]

public lemma end_at (m : z ∈ disk) : moved c n U ψ n c z = ψ z := by
  rw [moved,sub_self,add_zero,point,chart.tail_equation m]

public lemma source_formula (x : ℂ) (m : z ∈ disk) :
    (quad x)^[n+1] (φ z) = moved c n U ψ n x (z^2) := by
  rw [iterate_succ_apply,moved,point,chart.tail_value m]
  have l : quad c (φ z) + (x-c) = quad x (φ z) := by unfold quad; ring
  rw [l]

public lemma analytic (i : ℕ) (x : ℂ) :
    AnalyticOnNhd ℂ (moved c n U ψ i x) disk := by
  intro z m
  exact (iterate_entire x i _ (mem_univ _)).comp ((chart.tail_analytic z m).add analyticAt_const)

public lemma joint (i : ℕ) (x : ℂ) (m : z ∈ disk) :
    ContinuousAt (fun y : ℂ × ℂ ↦ moved c n U ψ i y.1 y.2) (x,z) := by
  have a : ContinuousAt (fun y : ℂ × ℂ ↦ tailChart c n U ψ y.2) (x,z) :=
    (chart.tail_analytic z m).continuousAt.comp_of_eq (g:=tailChart c n U ψ) (f:=Prod.snd)
      (x:=(x,z)) continuousAt_snd rfl
  let G := fun y : ℂ × ℂ ↦ (y.1,tailChart c n U ψ y.2 + (y.1-c))
  have t : ContinuousAt G (x,z) :=
    continuousAt_fst.prodMk (a.add (continuousAt_fst.sub continuousAt_const))
  exact ((Expansion.point_continuous i).continuousAt (x:=G (x,z))).comp t

end Perturb

end
end MandelbrotArea.Periods.Surgery
