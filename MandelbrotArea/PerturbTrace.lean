module

public import MandelbrotArea.PerturbNormal
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Analytic motion of every parameter in the closure
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

public lemma analytic_curve (h : x ∈ closure attracting) :
    ∃ f, AnalyticOnNhd ℂ f (ball 0 1) ∧ f 0 = x ∧
      ∀ e, ‖e‖ < 1 → (x,f e) ∈ A.graph e := by
  rw [← A.starts] at h
  obtain ⟨s,u,t⟩ := mem_closure_iff_seq_limit.mp h
  choose j b using u
  have a : (fun n ↦ A.loc (j n) 0) = s := funext b
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have q : Tendsto (fun i ↦ A.loc (j i) 0) (L : Filter ℕ) (𝓝 x) := by
    rw [a];exact t.mono_left (Ultrafilter.of_le _)
  obtain ⟨f,m,v⟩ := bounded_family (Y:=fun n ↦ A.loc (j n)) L
    (fun n ↦ A.loc_analytic (j n)) (fun n _ l ↦ A.loc_size (j n) l)
  refine ⟨f,m,tendsto_nhds_unique (v _ (by norm_num)) q,?_⟩
  intro e p
  exact (A.compact_graph p).isClosed.mem_of_tendsto
    (q.prodMk_nhds (v e p)) (Eventually.of_forall fun n ↦ A.base (j n) e)

public def trace (x : ℂ) : ℂ → ℂ := by
  classical
  exact if h : x ∈ closure attracting then (A.analytic_curve h).choose else fun _ ↦ x

public lemma trace_spec (h : x ∈ closure attracting) :
    AnalyticOnNhd ℂ (A.trace x) (ball 0 1) ∧ A.trace x 0 = x ∧
      ∀ e, ‖e‖ < 1 → (x,A.trace x e) ∈ A.graph e := by
  rw [trace,dite_eq_left h]
  exact (A.analytic_curve h).choose_spec

public lemma trace_eq (l : ‖e‖ < 1) (m : (x,y) ∈ A.graph e) : A.trace x e = y := by
  have k : x ∈ closure attracting := by rw [← A.source_eq l]; exact ⟨_,m,rfl⟩
  exact congrArg Prod.snd (A.inject_first l ((A.trace_spec k).2.2 e l) m rfl)

public lemma trace_inj (l : ‖e‖ < 1) : InjOn (fun x ↦ A.trace x e) (closure attracting) :=
  fun _ p _ q eq ↦ congrArg Prod.fst
    (A.inject_second l ((A.trace_spec p).2.2 e l) ((A.trace_spec q).2.2 e l) eq)

public lemma trace_label (l : ‖e‖ < 1) (i : Label) :
    A.trace (A.loc i 0) e = A.loc i e :=
  A.trace_eq l (A.base i e)

public lemma trace_out (l : ‖e‖ < 1) (h : x ∈ closure attracting) (u : x ∉ attracting) :
    A.trace x e ∉ A.target e := by
  intro v
  rw [target,← A.loc_range] at v
  obtain ⟨i,m⟩ := v
  have k : A.loc i 0 ∈ attracting := by rw [← A.starts];exact ⟨i,rfl⟩
  exact u ((A.trace_inj l (subset_closure k) h ((A.trace_label l i).trans m)) ▸ k)

public lemma trace_size (l : ‖e‖ < 1) (h : x ∈ closure attracting) : ‖A.trace x e‖ ≤ 4 := by
  have m : A.trace x e ∈ closure (A.target e) := by
    rw [← A.target_eq l];exact ⟨_,(A.trace_spec h).2.2 e l,rfl⟩
  exact mem_closedBall_zero_iff.mp
    (closure_minimal (iUnion_subset (A.bound l)) isClosed_closedBall m)

end Atlas

end
end MandelbrotArea.Periods.Perturbation
