module

public import MandelbrotArea.SurgeryImplicit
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
# Integrating finite families of charges on the annulus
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

public lemma band_small (r : ℝ) : band r ⊆ ball (0 : ℂ) 4 :=
  fun _ e ↦ mem_ball_zero_iff.mpr e.2

public lemma band_finite (r : ℝ) : volume (band r) ≠ ∞ :=
  measure_ne_top_of_subset (band_small r) measure_ball_lt_top.ne

public lemma band_area (r : ℝ) : volume.real (band r) ≤ 16 * π := by
  have p := measureReal_mono (μ:=volume) (band_small r) measure_ball_lt_top.ne
  rw [ball_area _ (by norm_num)] at p
  linarith

public structure Estimate (r : ℝ) (κ : ℂ → ℝ) (M : ℝ) : Prop where
  cost : IntegrableOn κ (band r)
  nonneg : ∀ᵐ x ∂volume.restrict (band r), 0 ≤ κ x
  upper : (∫ x in band r, κ x) ≤ M

variable {A₀ : ℕ → ℝ} {W : ℕ → ℂ → ℝ} {I : Finset ℕ}

public lemma Estimate.mono (b : Estimate r κ B) (s : B ≤ M) :
    Estimate r κ M := ⟨b.cost,b.nonneg,b.upper.trans s⟩

public lemma Estimate.constant (r : ℝ) (e : 0 ≤ B) :
    Estimate r (fun _ ↦ B) (16 * π * B) := by
  refine ⟨integrableOn_const (band_finite _),Eventually.of_forall (fun _ ↦ e),?_⟩
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (band_area _) e

public lemma Estimate.mul (b : Estimate r κ B) (p : 0 ≤ t) :
    Estimate r (fun x ↦ t * κ x) (t*B) := by
  refine ⟨Integrable.const_mul b.cost _,?_,?_⟩
  · filter_upwards [b.nonneg] with x e using mul_nonneg p e
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b.upper p

public lemma Estimate.add (b : Estimate r κ B) (q : Estimate r β M) :
    Estimate r (fun x ↦ κ x + β x) (B+M) := by
  refine ⟨Integrable.add b.cost q.cost,?_,?_⟩
  · filter_upwards [b.nonneg,q.nonneg] with x e u using add_nonneg e u
  rw [integral_add b.cost q.cost]
  exact add_le_add b.upper q.upper

public lemma Estimate.sum (q : ∀ j ∈ I, Estimate r (W j) (A₀ j)) :
    Estimate r (fun x ↦ ∑ j ∈ I, W j x) (∑ j ∈ I, A₀ j) := by
  have a (j) (m : j ∈ I) : Integrable (W j) (volume.restrict (band r)) := (q j m).cost
  refine ⟨integrable_finsetSum I a,?_,?_⟩
  · filter_upwards [(eventually_all_finset I).mpr (fun j m ↦ (q j m).nonneg)]
      with x e using Finset.sum_nonneg e
  rw [integral_finsetSum I a]
  exact Finset.sum_le_sum fun j m ↦ (q j m).upper

public lemma Estimate.patch (r : ℝ) (u : MeasurableSet E) (m : volume E ≠ ∞)
    (t : volume.real E ≤ M) :
    Estimate r (E.indicator (fun _ ↦ 1)) M := by
  refine ⟨(integrableOn_const (band_finite _)).indicator u,?_,?_⟩
  · exact Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [integral_indicator u,Measure.restrict_restrict u,setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono inter_subset_left m).trans t

public lemma Estimate.disk (r : ℝ) (z : ℂ) (e : 0 ≤ s) (p : 0 ≤ t) :
    Estimate r ((ball z (s*t)).indicator (fun _ ↦ 1)) ((s^2*π)*t^2) := by
  refine Estimate.patch _ measurableSet_ball measure_ball_lt_top.ne ?_
  rw [ball_area _ (mul_nonneg e p)]
  exact le_of_eq (by ring)

variable {Q : Cuts} {d : Step}

/-- No disjointness assumption on the charge functions is needed. -/
@[expose] public def Cuts.charge (Q : Cuts) (c : ℂ) (R τ B : ℝ) (W : ℕ → ℂ → ℝ) (x : ℂ) :=
  B + ∑ j ∈ Q.indices, price c R τ j * W j x

public theorem History.integrate (q : History c R τ L n S i f Q) (p : 0 < R) (t : 0 < τ)
    (u : Budget C) (e : 0 ≤ B) (a : 0 ≤ A)
    (b : ∀ j ∈ Q.indices, Estimate r (W j) (A * (Q.data j).margin^2)) :
    Estimate r (Q.charge c R τ B W) (16 * π * B + A * (512*(C+1048576))) := by
  have s := Estimate.sum (I:=Q.indices) (W:=fun j x ↦ price c R τ j * W j x)
    (A₀:=fun j ↦ price c R τ j * (A*(Q.data j).margin^2))
    (fun j m ↦ (b j m).mul (price_nonneg p t))
  refine ((Estimate.constant r e).add s).mono (add_le_add_right ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.cost p u) a)
  rw [Cuts.cost,Cuts.sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ le_of_eq (mul_left_comm _ _ _)

end
end MandelbrotArea.Periods.Surgery
