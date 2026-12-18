module

public import MandelbrotArea.RadicalScale
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonnegative Taylor coefficients propagate along a real interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

open scoped ENNReal
variable {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ≥0∞}

@[expose] public def positiveJet (f : ℝ → ℝ) (t : ℝ) :=
  ∀ n : ℕ, 0 ≤ iteratedDeriv n f t

public lemma jet_series (h : HasFPowerSeriesOnBall f p t R) (i : ℕ) :
    ∃ P : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (iteratedDeriv i f) P t R := by
  induction i with
  | zero => exact ⟨p,by rwa [iteratedDeriv_zero]⟩
  | succ i ih =>
    obtain ⟨P,g⟩ := ih
    rw [iteratedDeriv_succ]
    exact ⟨_,(ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).comp_hasFPowerSeriesOnBall g.fderiv⟩

public lemma jet_right (g : AnalyticAt ℝ f t) (h : positiveJet f t) :
    ∀ᶠ u in 𝓝[>] t, positiveJet f u := by
  obtain ⟨p,R,q⟩ := g
  have e : ∀ᶠ u in 𝓝 t, u-t ∈ eball 0 R := by
    have v := (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 t) (𝓝 t)).sub_const t
    rw [sub_self] at v
    exact v (eball_mem_nhds _ q.r_pos)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u b l
  intro i
  have m : 0 < u-t := sub_pos.mpr l
  obtain ⟨P,d⟩ := jet_series q i
  have s := d.hasSum b
  rw [add_sub_cancel] at s
  apply s.nonneg
  intro n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
    d.hasFPowerSeriesAt.coeff_eq_iteratedDeriv_div,iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate,← iterate_add_apply,← iteratedDeriv_eq_iterate]
  exact mul_nonneg (pow_nonneg m.le _) (div_nonneg (h _) (by positivity))

public lemma jet_closed (g : AnalyticAt ℝ f t)
    (m : t ∈ closure {u | positiveJet f u}) : positiveJet f t := by
  intro n
  have a : AnalyticAt ℝ (iteratedDeriv n f) t := by
    induction n with
    | zero => rwa [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv
  by_contra! l
  obtain ⟨u,h,k⟩ := mem_closure_iff_nhds.mp m _
    (a.continuousAt (gt_mem_nhds l))
  exact not_lt_of_ge (k n) h

public lemma jet_propagate (e : AnalyticOnNhd ℝ f (Icc a b)) (h : positiveJet f a) :
    ∀ t ∈ Icc a b, positiveJet f t := by
  let S := closure {u | positiveJet f u}
  have p : Icc a b ⊆ S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin (isClosed_closure.inter isClosed_Icc)
      (subset_closure h)
    rintro t ⟨v,w⟩
    have g := e t (Ico_subset_Icc_self w)
    exact mem_of_superset (jet_right g (jet_closed g v)) subset_closure
  exact fun t u ↦ jet_closed (e t u) (p u)

public theorem jet_monotone (e : AnalyticOnNhd ℝ f (Ico 0 a)) (h : positiveJet f 0) :
    MonotoneOn f (Ico 0 a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) e.continuousOn
    (e.differentiableOn.mono interior_subset)
  intro t u
  obtain ⟨v,w⟩ := interior_subset u
  have p := jet_propagate (e.mono (Icc_subset_Ico_right w)) h t (right_mem_Icc.mpr v) 1
  rwa [iteratedDeriv_one] at p

end Radical

end
end MandelbrotArea.Rigidity.Segment
