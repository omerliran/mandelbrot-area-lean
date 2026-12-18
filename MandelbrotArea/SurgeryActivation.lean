module

public import MandelbrotArea.SurgeryAllowance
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
# A local implicit equation in either physical plane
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

/-- An implicit equation whose transverse slice has bounded distortion. -/
@[expose] public def Direct (f : ℂ → ℂ) (x : ℂ) (K : ℝ) : Prop :=
  ∃ (F : ℂ × ℂ → ℂ) (a : ℂ), Mark f x F a ∧ Dilatation (slice F (f x) x) K

public lemma Direct.mono (t : Direct f x B) (e : B ≤ A) : Direct f x A := by
  obtain ⟨_,_,u,d⟩ := t
  exact ⟨_,_,u,d.mono e⟩

namespace Mirror

@[expose] public def Face (φ : ℂ → ℂ) (x : ℂ) : Prop :=
  (x ∈ Renorm.disk ∧ φ = inside) ∨ (1 < ‖x‖ ∧ φ = outside)

public lemma Face.both (t : Face φ x) (u : φ x ∈ E) : x ∈ both E := by
  rcases t with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · exact Or.inl ⟨w,u⟩
  exact Or.inr ⟨w,u⟩

public lemma Face.dilation (t : Face φ x) :
    DifferentiableAt ℝ φ x ∧ Dilatation (fderiv ℝ φ x) 1 := by
  rcases t with ⟨_,rfl⟩ | ⟨w,rfl⟩
  · have d := (inside_deriv x).differentiableAt
    exact ⟨d.restrictScalars ℝ,Dilatation.holomorphic d⟩
  exact ⟨outside_diff (nonzero w),outside_dilation (nonzero w)⟩

public lemma Face.direct {F : ℂ × ℂ → ℂ} (t : Face φ x) (b : DifferentiableAt ℂ g (φ x))
    (u : Along f (g ∘ φ) x F a)
    (v : Dilatation (slice F (f x) (g (φ x))) M) : Direct f x M := by
  obtain ⟨d,e⟩ := t.dilation
  have y := (b.restrictScalars ℝ).comp x d
  have w : Dilatation (fderiv ℝ (g ∘ φ) x) 1 := by
    rw [fderiv_comp x (b.restrictScalars ℝ) d]
    simpa using (Dilatation.holomorphic b).comp e
  exact ⟨_,_,u.mark y,by simpa using u.charge y w v⟩

end Mirror

namespace Run

variable (p : Run c R τ L)

/-- At an encounter use the actual orbit, the final target, or the
inclusion into the earlier unit disk. The choice can vary with x. -/
@[expose] public def coordinate (j : ℕ) (g : ℂ → ℂ) : Prop :=
  g = p.orbit j ∨ g = (fun z ↦ p.target (z/4)) ∨ g = p.project j

public lemma coordinate_diff (e : j ∈ p.cuts.indices)
    (u : p.coordinate j g) (d : z ∈ ball (0:ℂ) 4) :
    DifferentiableAt ℂ g z := by
  rcases u with rfl|rfl|rfl
  · exact (p.orbit_analytic _ _ d).differentiableAt
  · exact ((p.visit.chart.target.ana _ (normalized d)).comp (f:=fun z : ℂ ↦ z/4)
      analyticAt_id.div_const).differentiableAt
  exact ((p.projection e).analytic _ d).differentiableAt

/-- The equation is either of baseline cost or located at one of the
actual encounters of the backward orbit. No global multiplicity bound
is required. -/
@[expose] public def activated (f : ℂ → ℂ) (x : ℂ) (B A : ℝ) : Prop :=
  Direct f x B ∨ ∃ j ∈ p.cuts.indices,
    ∃ φ, Mirror.Face φ x ∧ φ x ∈ p.active j ∧
    ∃ g, p.coordinate j g ∧ ∃ (F : ℂ × ℂ → ℂ) (a : ℂ),
      Along f (g ∘ φ) x F a ∧
      Dilatation (slice F (f x) (g (φ x))) (B+A*price c R τ j)

public lemma active_bound (e : 0 ≤ A) (u : p.activated f x B A) :
    Direct f x (p.allowance B A x) := by
  rcases u with v | ⟨j,m,_,d,t,_,q,_,_,a,b⟩
  · exact v.mono (p.allowance_floor _ _ e)
  exact (d.direct (p.coordinate_diff m q t.1) a b).mono
    (p.allowance_large m (d.both t) _ e)

public theorem chart_of_active (u : Budget C) (l : limit C ≤ L)
    (e : 0 ≤ B) (a : 0 ≤ A) (g : Placement h c V r)
    (t : ∀ᵐ x ∂volume.restrict (band r), p.activated h x B A) :
    Distortion.Chart c V r (16*π*B + (A*(108*π)) * (512*(C+1048576))) :=
  p.chart_of_allowance u l e a g (t.mono fun _ w ↦ p.active_bound a w)

end Run

end
end MandelbrotArea.Periods.Surgery
