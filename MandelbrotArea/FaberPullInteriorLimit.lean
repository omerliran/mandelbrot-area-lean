module

public import MandelbrotArea.FaberPullInteriorComponent
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonvanishing of the derivative of every limiting iterate in the interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- For a family with values in the closed disk of radius two,
pointwise convergence on an open set controls the derivatives. -/
public lemma derivative_limit {ι : Type} {F : Filter ι} [F.NeBot] {Y : ι → ℂ → ℂ}
    (o : IsOpen U) (u : ∀ i, AnalyticOnNhd ℂ (Y i) U)
    (d : ∀ i z, z ∈ U → ‖Y i z‖ ≤ 2)
    (t : ∀ z ∈ U, Tendsto (fun i ↦ Y i z) F (𝓝 (g z))) (v : x ∈ U) :
    Tendsto (fun i ↦ deriv (Y i) x) F (𝓝 (deriv g x)) := by
  have a : TendstoLocallyUniformlyOn Y g F U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε p z m
    have q : 0 < ε/4 := by positivity
    let S := {y | y ∈ U ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f U →
      (∀ w ∈ U, ‖f w‖ ≤ 2) → dist (f y) (f z) ≤ ε/4}
    have b : S ∈ 𝓝 z := small_motion o m q
    refine ⟨S,mem_nhdsWithin_of_mem_nhds b,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (t z m) _ q] with i e
    intro y l
    have w (i) := l.2 _ (u i) (d i)
    have j := le_of_tendsto ((t y l.1).dist (t z m)) (Eventually.of_forall w)
    linarith only [dist_triangle (g y) (g z) (Y i y),
      dist_triangle (g z) (Y i z) (Y i y),dist_comm (g z) (Y i z),
      dist_comm (Y i z) (Y i y),w i,j,e,p]
  exact (a.deriv (Eventually.of_forall fun i ↦ (u i).differentiableOn) o).tendsto_at v

public theorem nonconstant_limit {ι : Type} {F : Filter ι} [F.NeBot] {N : ι → ℕ}
    (a : Regular c)
    (t : ∀ z ∈ interior (body c),
      Tendsto (fun i ↦ (quad c)^[N i] z) F (𝓝 (g z))) (v : x ∈ interior (body c)) :
    deriv g x ≠ 0 := by
  have b := derivative_limit (U:=interior (body c)) (Y:=fun i ↦ (quad c)^[N i]) isOpen_interior
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ m ↦ interior_subset m _) t v
  obtain ⟨ρ,p,l⟩ := interior_lower a v
  exact norm_pos_iff.mp (p.trans_le (ge_of_tendsto b.norm
    (Eventually.of_forall fun i ↦ l (N i))))
end
end MandelbrotArea.Faber.Pull
