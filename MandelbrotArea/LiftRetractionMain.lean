module

public import MandelbrotArea.LiftRetractionClip
public import MandelbrotArea.LiftRetractionGrow
public import MandelbrotArea.LiftRetractionInverse
public import MandelbrotArea.LiftRetractionContinuous
public import MandelbrotArea.LiftRetractionSquare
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
# The enlarged chart does not join distinct lifted components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {P C G F : ℂ → ℂ} {U V W B K Y Z T : Set ℂ}
  {x y z : ℂ} {r R : ℝ} {t : I} {L : I → ℂ} {H : I × I → ℂ}

/-- A clipped point of the grown chart never crosses a deleted point.
Outside the old disk the motion cannot enter the old interior. -/
public theorem Grown.safe (g : Grown C B V R r) (p : 0 < R)
    (i : z ∈ C '' ball (0:ℂ) r) (v : z ∈ punctured V R) (s : I) :
    clipChart C r s z ∈ punctured V R := by
  obtain ⟨u,h,e⟩ := i
  subst z
  rw [clipChart,g.inj.leftInvOn_invFunOn h]
  have b := clipAt_in g.large s h
  refine ⟨ball_subset_ball (by linarith only [p] : R ≤ 2*R) (g.into b),?_⟩
  intro a
  by_cases j : u ∈ disk
  · rw [clipAt_fix g.large s (ball_subset_closedBall j)] at a
    exact v.2 a
  exact clipAt_out g.large s j (g.punctures _ b a)

public theorem Grown.fixed (g : Grown C B V R r) (i : z ∈ B) (s : I) :
    clipChart C r s z = z := by
  obtain ⟨u,h,e⟩ := g.chart.bij.surjOn i
  subst z
  rw [clipChart,g.inj.leftInvOn_invFunOn (closedBall_subset_ball g.large h),
    clipAt_fix g.large s h]

/-- Clipping the projected path gives a continuous square. -/
public theorem Grown.square_cont (g : Grown C B V R r) (c : Continuous L)
    (i : ∀ t, L t ∈ C '' ball (0:ℂ) r) :
    Continuous (fun b : I × I => clipChart C r b.1 (L b.2)) := by
  have f : Continuous (invFunOn C (ball (0:ℂ) r) ∘ L) :=
    g.inv_cont.comp_continuous c i
  exact g.analytic.continuousOn.comp_continuous (clipAt_square g.large f)
    (fun b => clipAt_in g.large _ (invFunOn_pos (i b.2)).1)

/-- Above the enlarged disk two points over the old disk are
connected exactly when they were connected above the old disk.
The homotopy fixes both ends. -/
public theorem Grown.retract (g : Grown C B V R r)
    (q : Projection (punctured V R) P) (k : V.Finite) (p : 0 < R)
    (a : P x ∈ B) (b : P y ∈ B)
    (d : JoinedIn (overIsland P (C '' ball (0:ℂ) r)) x y) :
    JoinedIn (overIsland P B) x y := by
  obtain ⟨L,h⟩ := d
  have u : ∀ s, L s ∈ disk := fun s => (h s).1
  have w : ∀ s, P (L s) ∈ C '' ball (0:ℂ) r := fun s => (h s).2
  have v := q.analytic.continuousOn.comp_continuous L.continuous u
  suffices h₀ : JoinedIn (overIsland P B) (L 0) (L 1) by simpa using h₀
  refine q.move_path (punctured_open V R k) L.continuous u (g.square_cont v w)
    (fun s => g.safe p (w s.2) (q.into (u s.2)) s.1) ?_ ?_ ?_ ?_
  · intro s
    obtain ⟨z,m,e⟩ := w s
    change clipChart C r 0 (P (L s)) = P (L s)
    rw [← e,clipChart,g.inj.leftInvOn_invFunOn m,clipAt_zero g.large m]
  · exact fun s => g.fixed (by simpa using a) s
  · exact fun s => g.fixed (by simpa using b) s
  · exact fun s => g.chart.bij.mapsTo (clipAt_one r _)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
