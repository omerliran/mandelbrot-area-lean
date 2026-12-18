module

public import MandelbrotArea.SurgeryPatch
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
# Charging only the last nonconformal modification on a lifted sheet
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Distortion

variable {F : ℂ × ℂ → ℂ}

/-- Local equation in the plane of a modification, after the preceding
changes of coordinates. The prefix is the actual map of marks, including
any dependence of the preceding steps on the selected parameter. -/
public structure Along (f g : ℂ → ℂ) (x : ℂ) (F : ℂ × ℂ → ℂ) (a : ℂ) : Prop where
  graph : ∀ᶠ y in 𝓝 x, F (f y,g y) = 0
  joint : DifferentiableAt ℝ F (f x,g x)
  parameter : HasDerivAt (fun t ↦ F (t,g x)) a (f x)
  regular : a ≠ 0

@[expose] public def withPrefix (F : ℂ × ℂ → ℂ) (g : ℂ → ℂ) (z : ℂ × ℂ) :=
  F (z.1,g z.2)

public lemma Along.mark (u : Along f g x F a) (e : DifferentiableAt ℝ g x) :
    Mark f x (withPrefix F g) a := by
  refine ⟨u.graph,?_,u.parameter,u.regular⟩
  have d : DifferentiableAt ℝ (fun z : ℂ × ℂ ↦ (z.1,g z.2)) (f x,x) :=
    differentiableAt_fst.prodMk (e.comp _ differentiableAt_snd)
  exact u.joint.comp (f x,x) (f:=fun z : ℂ × ℂ ↦ (z.1,g z.2)) d

public lemma Along.slice_comp (u : Along f g x F a) (e : DifferentiableAt ℝ g x) :
    slice (withPrefix F g) (f x) x = (slice F (f x) (g x)).comp (fderiv ℝ g x) := by
  have d : DifferentiableAt ℝ (fun z ↦ F (f x,z)) (g x) :=
    u.joint.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  exact fderiv_comp x d e

public lemma Along.charge (u : Along f g x F a) (e : DifferentiableAt ℝ g x)
    (d : Dilatation (fderiv ℝ g x) B) (v : Dilatation (slice F (f x) (g x)) M) :
    Dilatation (slice (withPrefix F g) (f x) x) (M*B) := by
  rw [u.slice_comp e]
  exact v.comp d

/-- Finite sheets of the map into one plane. Overlap is allowed. If
several sheets cover a point, only one must prove the local equation.
Costs include the areas of *all* the sheets. -/
public structure Sheets where
  labels : Finset ℕ
  branch : ℕ → Patch

@[expose] public def Sheets.density (s : Sheets) (x : ℂ) :=
  ∑ k ∈ s.labels, (s.branch k).density x

@[expose] public def Sheets.cost (s : Sheets) :=
  ∑ k ∈ s.labels, (s.branch k).cost

public lemma Sheets.estimate (s : Sheets) (r : ℝ) :
    Estimate r s.density s.cost :=
  Estimate.sum (I:=s.labels) (W:=fun k ↦ (s.branch k).density)
    (A₀:=fun k ↦ (s.branch k).cost) (fun k _ ↦ (s.branch k).estimate r)

public lemma Sheets.nonneg (s : Sheets) (x : ℂ) : 0 ≤ s.density x :=
  Finset.sum_nonneg fun _ _ ↦ Patch.density_nonneg _ _

public lemma Sheets.one_le (s : Sheets) (x : ℂ) (m : k ∈ s.labels) :
    (s.branch k).density x ≤ s.density x :=
  Finset.single_le_sum (f:=fun k ↦ (s.branch k).density x)
    (fun _ _ ↦ Patch.density_nonneg _ _) m

/-- A final local modification. $M$ controls the real differential in
its own plane. The preceding changes can have arbitrarily many layers. -/
@[expose] public def Last (s : Sheets) (f : ℂ → ℂ) (x : ℂ) (M : ℝ) :=
  ∃ k ∈ s.labels, x ∈ (s.branch k).U ∧ ∃ (F : ℂ × ℂ → ℂ) (a : ℂ),
    Along f (s.branch k).φ x F a ∧
    Dilatation (slice F (f x) ((s.branch k).φ x)) M

public theorem Last.bound {s : Sheets} (v : Last s f x M) (m : 0 ≤ M) :
    ∃ (G : ℂ × ℂ → ℂ) (a : ℂ), Mark f x G a ∧
      Dilatation (slice G (f x) x) (M * s.density x) := by
  obtain ⟨k,w,e,F,a,u,d⟩ := v
  have b := (s.branch k).diff x e
  exact ⟨_,_,u.mark b,(u.charge b ((s.branch k).incoming e) d).mono
    (mul_le_mul_of_nonneg_left (s.one_le x w) m)⟩

end
end MandelbrotArea.Periods.Surgery
