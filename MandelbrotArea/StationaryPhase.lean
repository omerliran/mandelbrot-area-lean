module

public import MandelbrotArea.StationaryScaledBudget
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First variation of the triangle defect

Rationalizing the norm difference leaves a denominator tending to
twice the norm of the nonzero base coefficient. The direction of
the complex displacement determines the real projection term.
-/

open Set Filter
open scoped Topology ComplexConjugate

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- The norm of the variation minus its projection along the base coefficient. -/
@[expose] public def phase (θ s q : ℂ) : ℝ := ‖s‖ - (θ*s*conj q).re / ‖q‖

public lemma phase_nn {θ : ℂ} (h : ‖θ‖ = 1) (s q : ℂ) : 0 ≤ phase θ s q := by
  by_cases ne : q = 0
  · simp [phase, ne]
  rw [phase, sub_nonneg, div_le_iff₀ (norm_pos_iff.mpr ne)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, h, one_mul, Complex.norm_conj]

private lemma rationalize {q τ : ℂ} (s : ℂ) (nq : q ≠ 0) (nt : τ ≠ 0) :
    (‖q‖ + ‖τ*s‖ - ‖q + τ*s‖) / ‖τ‖ =
      ‖s‖ - (‖τ‖ * ‖s‖^2 + 2 * (τ / (‖τ‖:ℂ) * s * conj q).re) /
        (‖q‖ + ‖q + τ*s‖) := by
  have p := norm_pos_iff.mpr nt
  have d := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr nq) (norm_nonneg (q + τ*s))
  have sq : ‖q + τ*s‖^2 = (‖τ‖ * ‖s‖)^2 + ‖q‖^2 + 2 * (τ*s*conj q).re := by
    rw [add_comm q, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm,
      ← Complex.sq_norm, norm_mul]
  rw [norm_mul τ s, div_mul_eq_mul_div, div_mul_eq_mul_div, Complex.div_ofReal_re]
  field_simp
  linarith only [sq]

variable {ι : Type*} {l : Filter ι} {τ : ι → ℂ} {θ : ℂ}

/-- A moving base coefficient and variation require no rate of convergence
relative to the nonzero displacement. -/
public theorem phase_limit {Q T : ι → ℂ} {q s : ℂ}
    (qc : Tendsto Q l (𝓝 q)) (tc : Tendsto T l (𝓝 s)) (ne : q ≠ 0)
    (small : Tendsto τ l (𝓝 0)) (nz : ∀ᶠ i in l, τ i ≠ 0)
    (dir : Tendsto (fun i ↦ τ i / (‖τ i‖:ℂ)) l (𝓝 θ)) :
    Tendsto (fun i ↦ (‖Q i‖ + ‖τ i * T i‖ - ‖Q i + τ i * T i‖) / ‖τ i‖)
      l (𝓝 (phase θ s q)) := by
  have den := qc.norm.add (qc.add (small.mul tc)).norm
  rw [zero_mul, add_zero] at den
  have realPart := (Complex.continuous_re.tendsto _).comp
    ((dir.mul tc).mul ((Complex.continuous_conj.tendsto _).comp qc))
  have num := (small.norm.mul (tc.norm.pow 2)).add (realPart.const_mul 2)
  rw [norm_zero, zero_mul, zero_add] at num
  have p := norm_pos_iff.mpr ne
  have v := tc.norm.sub (num.div den (add_pos p p).ne')
  rw [← two_mul, mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] at v
  exact v.congr' ((qc.eventually_ne ne).and nz |>.mono fun i hi ↦
    (rationalize (T i) hi.1 hi.2).symm)

variable {D : Set ℂ} {Q T F : ι → ℂ → ℂ} {q s : ℂ → ℂ}

public lemma phase_continuousOn (θ : ℂ) (a : ContinuousOn q D) (b : ContinuousOn s D)
    (ne : ∀ x ∈ D, q x ≠ 0) : ContinuousOn (fun x ↦ phase θ (s x) (q x)) D :=
  b.norm.sub ((Complex.continuous_re.comp_continuousOn
    ((continuousOn_const.mul b).mul (Complex.continuous_conj.comp_continuousOn a))).div
      a.norm (fun x hx ↦ norm_ne_zero_iff.mpr (ne x hx)))

/-- Uniformly on neighborhoods within the set where the base does not vanish. -/
public theorem phase_uniform (a : ContinuousOn q D) (b : ContinuousOn s D)
    (ne : ∀ x ∈ D, q x ≠ 0) (qc : TendstoLocallyUniformlyOn Q q l D)
    (tc : TendstoLocallyUniformlyOn T s l D)
    (small : Tendsto τ l (𝓝 0)) (nz : ∀ᶠ i in l, τ i ≠ 0)
    (dir : Tendsto (fun i ↦ τ i / (‖τ i‖:ℂ)) l (𝓝 θ)) :
    TendstoLocallyUniformlyOn
      (fun i z ↦ (‖Q i z‖ + ‖τ i * T i z‖ - ‖Q i z + τ i * T i z‖) / ‖τ i‖)
      (fun z ↦ phase θ (s z) (q z)) l D := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  let L := l ×ˢ 𝓝[D] x
  have fst : Tendsto Prod.fst L l := tendsto_fst
  have snd : Tendsto Prod.snd L (𝓝[D] x) := tendsto_snd
  have base : Tendsto (fun y ↦ Q y.1 y.2) L (𝓝 (q x)) :=
    ((a x hx).tendsto.comp snd).congr_uniformity
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp qc x hx)
  have var : Tendsto (fun y ↦ T y.1 y.2) L (𝓝 (s x)) :=
    ((b x hx).tendsto.comp snd).congr_uniformity
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp tc x hx)
  have v := phase_limit base var (ne x hx) (small.comp fst) (fst.eventually nz) (dir.comp fst)
  have c := (phase_continuousOn θ a b ne x hx).tendsto.comp snd
  exact (c.prodMk_nhds v).mono_right (nhds_le_uniformity _)

/-- The scaled defect of a pullback tends to the phase of its first variation. -/
public theorem difference_limit (a : ContinuousOn q D) (b : ContinuousOn s D)
    (ne : ∀ x ∈ D, q x ≠ 0) (qc : TendstoLocallyUniformlyOn Q q l D)
    (tc : TendstoLocallyUniformlyOn (fun i z ↦ (pull (Q i) (F i) z - Q i z) / τ i) s l D)
    (small : Tendsto τ l (𝓝 0)) (nz : ∀ᶠ i in l, τ i ≠ 0)
    (dir : Tendsto (fun i ↦ τ i / (‖τ i‖:ℂ)) l (𝓝 θ)) :
    TendstoLocallyUniformlyOn (fun i z ↦ difference (Q i) (F i) z / ‖τ i‖)
      (fun z ↦ phase θ (s z) (q z)) l D := by
  refine (phase_uniform a b ne qc tc small nz dir).congr ?_
  intro i z _
  by_cases h : τ i = 0
  · simp [h]
  simp only [difference, mul_div_cancel₀ _ h, add_sub_cancel]

end
end MandelbrotArea.Periods.Stationary
