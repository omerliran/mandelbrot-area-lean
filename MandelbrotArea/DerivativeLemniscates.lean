module

public import MandelbrotArea.CubicDecay
public import MandelbrotArea.Moments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Single polynomial lemniscates recover the attracting area

Each set lies entirely in the attracting locus. Each attracting parameter
belongs to every sufficiently late set, even if the exponent is large.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open MeasureTheory

@[expose] public def lemniscate (k n : ℕ) : Set ℂ :=
  {c | ((n:ℝ)+1)^k * ‖dyn c n‖ < 1}

public lemma dyn_cont (n : ℕ) : Continuous (fun c ↦ dyn c n) :=
  (continuous_orbit n).snd.comp (continuous_id.prodMk continuous_id)

public lemma open_lemniscate (k n : ℕ) : IsOpen (lemniscate k n) :=
  isOpen_lt (continuous_const.mul (dyn_cont n).norm) continuous_const

public theorem detects (h : 3 ≤ k) (d : c ∈ lemniscate k n) :
    ∃ p ≤ n, c ∈ test p := by
  by_contra! t
  have v := cubic (c:=c) (n:=n) t
  exact (show ((n:ℝ)+1)^k * ‖dyn c n‖ < 1 from d).not_ge
    (v.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) h) (norm_nonneg _)))

public lemma lemniscate_sub (h : 3 ≤ k) (n : ℕ) : lemniscate k n ⊆ attracting := by
  intro c d
  obtain ⟨p,_,a⟩ := detects h d
  exact mem_iUnion.mpr ⟨p,a⟩

public theorem detects_eventually (h : c ∈ attracting) (k : ℕ) :
    ∀ᶠ n in atTop, c ∈ lemniscate k n := by
  obtain ⟨p,h⟩ := mem_iUnion.mp h
  obtain ⟨z,d⟩ := mem_test.mp h
  exact (polynomial_decay d k).eventually (gt_mem_nhds one_pos)

public theorem detects_iff (h : 3 ≤ k) :
    c ∈ attracting ↔ ∃ n, c ∈ lemniscate k n :=
  ⟨fun a ↦ (detects_eventually a _).exists, fun ⟨n,d⟩ ↦ lemniscate_sub h n d⟩

public theorem lemniscate_area (h : 3 ≤ k) :
    Tendsto (fun n ↦ volume.real (lemniscate k n)) atTop (𝓝 (volume.real attracting)) := by
  let V := fun m : ℕ ↦ {c | ∀ n ≥ m, c ∈ lemniscate k n}
  have mono : Monotone V := fun _ _ l _ d n b ↦ d n (l.trans b)
  have part (n : ℕ) : V n ⊆ lemniscate k n := fun _ d ↦ d _ le_rfl
  have u : (⋃ m, V m) = attracting := by
    ext c
    rw [mem_iUnion]
    exact ⟨fun ⟨m,d⟩ ↦ lemniscate_sub h m (part m d), fun a ↦
      eventually_atTop.1 (detects_eventually a _)⟩
  have t := tendsto_measure_iUnion_atTop (μ:=volume) mono
  rw [u] at t
  apply (ENNReal.tendsto_toReal (measure_ne_top_of_subset all_subset Interior.finite_M)).comp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun n ↦ measure_mono (part n)) (fun n ↦ measure_mono (lemniscate_sub h n))

public theorem lemniscate_radial (h : 3 ≤ k) :
    Tendsto (fun n ↦ -2 * (volume.real (lemniscate k n) : ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (lemniscate_area h)).const_mul _

end
end MandelbrotArea.Periods.Renorm.Visits
