module

public import MandelbrotArea.SurgeryRootFloorUnshieldedEarly
public import MandelbrotArea.SurgeryWideFlatPacked
public import MandelbrotArea.SurgeryWideFlatAround
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A connected set from the target to the critical point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- A connected set from the marked target to zero. Each of its points
can be near one exceptional early value, which may depend on the point.
The two endpoints have their own clearance conditions. -/
@[expose] public def Passage (c y : ℂ) (t : ℕ) (r B : ℝ) : Prop :=
  (∀ i < t, 4*r ≤ ‖critical i c‖) ∧
  (∀ i < t, 4*r ≤ dist (critical i c) y) ∧
  ∃ U : Set ℂ, IsPreconnected U ∧ y ∈ U ∧ 0 ∈ U ∧
    ∀ z ∈ U, ‖z‖ ≤ B*r ∧ ∃ w, ∀ i < t, critical i c = w ∨ r ≤ dist (critical i c) z

public lemma Passage.size (h : Passage c y t r B) : ‖y‖ ≤ B*r := by
  obtain ⟨_,_,U,_,e,_,a⟩ := h
  exact (a _ e).1

public lemma Passage.shift (h : Passage c y t r B) (p : 0 < r)
    (v : dist x y ≤ r) : Passage c x t (r/2) (2*(B+1)) := by
  have o := h.size
  obtain ⟨a,b,U,s,t₀,m,g⟩ := h
  refine ⟨fun i l ↦ by linarith only [a i l,p],fun i l ↦ ?_,
    U ∪ closedBall y r,s.union y t₀ (mem_closedBall_self p.le)
      (convex_closedBall _ _).isPreconnected,Or.inr (mem_closedBall.mpr v),Or.inl m,?_⟩
  · linarith only [p,v,b i l,dist_triangle (critical i c) x y]
  rintro z (j|j)
  · obtain ⟨q,w,u⟩ := g z j
    exact ⟨by linarith only [q,p],w,fun i l ↦ (u i l).imp_right (fun k ↦ by linarith)⟩
  have e := mem_closedBall.mp j
  refine ⟨?_,0,fun i l ↦ Or.inr ?_⟩
  · rw [dist_eq_norm] at e
    linarith only [e,o,norm_le_norm_sub_add z y]
  linarith only [p,b i l,e,dist_triangle (critical i c) z y]

end
end MandelbrotArea.Periods.Surgery.RootFloor
