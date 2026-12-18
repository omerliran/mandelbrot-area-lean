module

public import MandelbrotArea.SurgeryEstimate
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
# A sufficient local condition on implicit parameter charts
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

/-- The only Sobolev input on the parameter selection. The a.e. derivative
and distortion will come from the implicit equation. -/
public structure Polar (h : ℂ ≃ₜ ℂ) (r : ℝ) : Prop where
  circles : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4),
    AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π
  rays : ∀ᵐ t ∂volume.restrict (Ioo (-π) π),
    AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s t)) (r/2) 4

public structure Placement (h : ℂ ≃ₜ ℂ) (c : ℂ) (V : ↑components) (r : ℝ) : Prop where
  polar : Polar h r
  center : h 0 = (central V).val
  parameter : ∃ x : ℂ, ‖x‖ ≤ 2 ∧ h x = c
  inside : MapsTo h (ball 0 r) V.val

/-- Piecewise implicit relations are allowed, for instance on lifted sheets. -/
@[expose] public def Slices (h : ℂ ≃ₜ ℂ) (r : ℝ) (κ : ℂ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (band r), ∃ (F : ℂ × ℂ → ℂ) (a : ℂ),
    Mark h x F a ∧ Dilatation (slice F (h x) x) (κ x)

public theorem Slices.regular (q : Slices h r κ) (p : Polar h r) (m : Estimate r κ M) :
    Distortion.Regular h r κ := by
  refine ⟨p.circles,p.rays,?_,m.cost,m.nonneg,?_⟩
  · filter_upwards [q] with x e
    obtain ⟨_,_,b,_⟩ := e
    exact (b.derivative h.continuous.continuousAt).differentiableAt
  filter_upwards [q] with x e
  obtain ⟨_,_,b,y⟩ := e
  exact (b.distortion h.continuous.continuousAt).mpr y

public theorem Slices.chart (q : Slices h r κ) (p : Placement h c V r) (m : Estimate r κ M) :
    Distortion.Chart c V r M :=
  ⟨h,κ,q.regular p.polar m,p.center,p.parameter,p.inside,m.upper⟩

variable {W : ℕ → ℂ → ℝ} {p : Run c R τ L}

/-- The remaining realization question. Each charge function may be spread
over any measurable part of the source annulus, with overlaps allowed. -/
@[expose] public def Run.realized (p : Run c R τ L) (V : ↑components) (r B A : ℝ) :=
  ∃ (h : ℂ ≃ₜ ℂ) (W : ℕ → ℂ → ℝ), Placement h c V r ∧
    Slices h r (p.cuts.charge c R τ B W) ∧
    ∀ j ∈ p.cuts.indices, Estimate r (W j) (A * (p.cuts.data j).margin^2)

public theorem Run.chart (t : p.realized V r B A) (u : Budget C) (e : 0 ≤ B) (d : 0 ≤ A) :
    Distortion.Chart c V r (16 * π * B + A * (512*(C+1048576))) := by
  obtain ⟨h,W,g,q,s⟩ := t
  exact q.chart g (p.history.integrate p.first.pos p.first.rate u e d s)

@[expose] public def Run.disks (p : Run c R τ L) (z : ℕ → ℂ) (s : ℝ) (j : ℕ) :=
  (ball (z j) (s*(p.cuts.data j).margin)).indicator (fun _ ↦ (1 : ℝ))

/-- Round source neighborhoods at any chosen positions, even coincident ones. -/
public theorem Run.round (p : Run c R τ L) (g : Placement h c V r) (z : ℕ → ℂ)
    (s₀ : 0 ≤ s) (t : Slices h r (p.cuts.charge c R τ B (p.disks z s))) :
    p.realized V r B (s^2*π) :=
  ⟨h,_,g,t,fun j a ↦ Estimate.disk _ (z j) s₀ (p.history.entries j a).margin_pos.le⟩

/-- A uniform conclusion with no dependence on the number of cuts. -/
public theorem realizations (t : ∀ m : ℕ, ∃ R τ L, ∃ p : Run c R τ L, ∃ V : ↑components,
    m ≤ period V ∧ p.realized V r B A) (u : Budget C) (e : 0 ≤ B) (d : 0 ≤ A) :
    Set.Infinite {V : ↑components | Distortion.Chart c V r
      (16 * π * B + A * (512*(C+1048576)))} := by
  intro f
  obtain ⟨m,h⟩ := ((f.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))).exists
  obtain ⟨_,_,_,_,V,s,q⟩ := t m
  exact (h V (Run.chart q u e d)).not_ge s

/-- A way to use the unconditionally available runs. The hypothesis concerns
parameter deformations only at sufficiently small scales. -/
public theorem Available.charts (b : Available τ C) (w : InfiniteReturns c)
    (l : limit C ≤ L) (e : 0 ≤ B) (d : 0 ≤ A) (v : 0 < δ)
    (t : ∀ R, 0 < R → R ≤ δ → ∀ p : Run c R τ L, ∃ V : ↑components,
      p.i ≤ period V ∧ p.realized V r B A) :
    Set.Infinite {V : ↑components | Distortion.Chart c V r
      (16 * π * B + A * (512*(C+1048576)))} := by
  refine realizations ?_ b.2.1 e d
  intro m
  obtain ⟨R,p,s,a,y,_⟩ := b.2.2 c w L l δ v m
  obtain ⟨V,h,k⟩ := t R p s a
  exact ⟨_,_,_,a,V,y.trans h,k⟩

end
end MandelbrotArea.Periods.Surgery
