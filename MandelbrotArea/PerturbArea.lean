module

public import MandelbrotArea.PerturbRegions
public import MandelbrotArea.PerturbVariation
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
# Area of a family of inverse multiplier disks and its Taylor coefficients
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

public lemma disjoint_measure {ι : Type*} [Countable ι] {E : ι → Set ℂ}
    (h : Pairwise (Function.onFun Disjoint E)) (m : ∀ i, MeasurableSet (E i))
    (b : ∀ i, E i ⊆ closedBall 0 4) :
    HasSum (fun i ↦ volume.real (E i)) (volume.real (⋃ i, E i)) := by
  have f : volume (closedBall (0:ℂ) 4) ≠ ⊤ := measure_closedBall_lt_top.ne
  have l : ∑' i, volume (E i) ≠ ⊤ := by
    rw [← measure_iUnion h m]
    exact measure_ne_top_of_subset (iUnion_subset b) f
  have e := ENNReal.hasSum_toReal l
  rw [measureReal_def,measure_iUnion h m,ENNReal.tsum_toReal_eq
    (fun i ↦ measure_ne_top_of_subset (b i) f)]
  exact e

public lemma coefficients {B : ℂ → ℂ → ℂ} (q : AnalyticOnNhd ℂ (uncurry B) bidisk)
    (n : ℕ) :
    AnalyticOnNhd ℂ (fun e ↦ iteratedDeriv n (B e) 0 / n.factorial) (ball 0 1) := by
  have a (i : ℕ) : AnalyticOnNhd ℂ
      (uncurry fun e ↦ iteratedDeriv i (B e)) bidisk := by
    induction i with
    | zero => simpa using q
    | succ i ih =>
      intro z hz
      simp only [iteratedDeriv_succ]
      exact (ih z hz).deriv2
  intro e he
  have u : (e,(0:ℂ)) ∈ bidisk := in_bidisk.mpr ⟨mem_ball_zero_iff.mp he,by norm_num⟩
  exact ((a n _ u).comp_of_eq (show AnalyticAt ℂ (fun t ↦ (t,(0:ℂ))) e from
    analyticAt_id.prod analyticAt_const) rfl).div_const

@[expose] public def allowance := volume.real (closedBall (0:ℂ) 4)

namespace Atlas
variable (H : Atlas T)

@[expose] public def coeff (p : ↑components × ℕ) (e : ℂ) :=
  iteratedDeriv p.2 ((H.label p.1).g e) 0 / p.2.factorial

@[expose] public def term (e : ℂ) (p : ↑components × ℕ) :=
  π * p.2 * ‖H.coeff p e‖^2

@[expose] public def area (e : ℂ) (U : ↑components) := volume.real (H.part e U)

public lemma layer_area (p : ‖e‖ < 1) (k : ℕ) :
    HasSum (fun U : {U : ↑components // period U = k} ↦ H.area e U.val)
      (volume.real (locus (T e) k)) := by
  rw [H.partition p k]
  exact disjoint_measure (E:=fun U : {U : ↑components // period U = k} ↦ H.part e U.val)
    (fun _ _ l ↦ H.disjoint p (fun u ↦ l (Subtype.ext u)))
    (fun U ↦ ((H.label U.val).open_region p).measurableSet) (fun U ↦ H.bound p _)

public lemma area_bound (p : ‖e‖ < 1) :
    Summable (H.area e) ∧ ∑' U, H.area e U ≤ allowance := by
  have t := disjoint_measure (H.disjoint p)
    (fun U ↦ ((H.label U).open_region p).measurableSet) (H.bound p)
  exact ⟨t.summable,t.tsum_eq.le.trans
    (measureReal_mono (iUnion_subset (H.bound p)) measure_closedBall_lt_top.ne)⟩

public lemma area_sum (p : ‖e‖ < 1) (U : ↑components) :
    HasSum (fun n ↦ H.term e (U,n)) (H.area e U) := by
  have t : volume (H.part e U) ≠ ⊤ :=
    measure_ne_top_of_subset (H.bound p U) measure_closedBall_lt_top.ne
  simp only [area,term,coeff,part,Sheet.region] at t ⊢
  exact hasSum_volume_image_ball_one (f:=(H.label U).g e) ((H.label U).slice p)
    ((H.label U).inj p) t

end Atlas

end
end MandelbrotArea.Periods.Perturbation
