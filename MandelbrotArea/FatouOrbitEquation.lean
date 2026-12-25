module

public import MandelbrotArea.FatouOrbitCauchy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact transport of the Cauchy transform by a quadratic polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

open Pushforward

private lemma jacobian (f : ℂ → ℂ) (c : ℂ) :
    (∫ z in ball (0:ℂ) 4, f z) =
      ∫ z in source c, (4*z*conj z)*f (quad c z) := by
  have d : ∀ z ∈ source c, HasFDerivWithinAt (quad c) (fderiv ℝ (quad c) z) (source c) z :=
    fun z _ ↦ ((quad_deriv c z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← Pushforward.image c,integral_image_eq_integral_abs_det_fderiv_smul volume
    (Pushforward.measurable c) d (injective c)]
  apply setIntegral_congr_fun (Pushforward.measurable c)
  intro z _
  dsimp only
  rw [Complex.fderiv_det (quad_deriv c _).differentiableAt,(quad_deriv c _).deriv,
    abs_sq,Complex.real_smul,norm_mul,Complex.norm_ofNat,mul_pow,Complex.sq_norm,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,← Complex.mul_conj]
  ring

public lemma body_small (m : x ∈ body c) : x ∈ ball (0:ℂ) 4 :=
  mem_ball_zero_iff.mpr ((show ‖x‖ ≤ 2 from m 0).trans_lt (by norm_num))

private lemma two_sheets (a : c ∈ M) (d : IntegrableOn f (ball 0 4))
    (s : ∀ x, x ∉ body c → f x = 0) :
    (∫ t in source c, f t + f (-t)) = ∫ t in ball (0:ℂ) 4, f t := by
  have h : ‖c‖ ≤ 2 := by simpa [point,quad] using (Julia.origin a) 1
  have g : Neg.neg ⁻¹' source c ⊆ ball 0 4 := by
    intro t v
    simpa using Pushforward.central h (show -t ∈ source c from v)
  have b := (Measure.measurePreserving_neg (volume : Measure ℂ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℂ).measurableEmbedding |>.mpr (d.mono_set g)
  simp only [Function.comp_def,neg_neg,preimage_preimage] at b
  change IntegrableOn (fun t ↦ f (-t)) (source c) at b
  have y := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding (fun z ↦ f (-z)) (source c)
  simp only [neg_neg] at y
  rw [integral_add (d.mono_set (Pushforward.central h)) b,← y,← setIntegral_union₀ (Pushforward.disjoint c)
    ((Pushforward.measurable c).preimage measurable_neg).nullMeasurableSet
    (d.mono_set (Pushforward.central h)) (d.mono_set g)]
  have m : body c ⊆ source c ∪ Neg.neg ⁻¹' source c := by
    intro z e
    have m₀ : quad c z ∈ ball 0 4 := body_small (forward e 1)
    rcases halves z with w|w
    · exact Or.inl ⟨w,m₀⟩
    · exact Or.inr (show -z ∈ source c from
        ⟨w,show quad c (-z) ∈ ball 0 4 by rw [quad,neg_sq]; exact m₀⟩)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x u ↦
    s x (mt (@m x) u))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x u ↦
        s x (fun l ↦ u (body_small l)))).symm

private lemma even_away (d : Invariant c f B) (n : x ≠ 0) : f (-x) = f x := by
  have v := d.step (-x)
  rw [quad,neg_sq,← quad,map_neg,neg_div_neg_eq,d.step] at v
  have e : conj x ≠ 0 := by simpa using n
  exact mul_right_cancel₀ (div_ne_zero n e) v.symm

private lemma fractions (d : Invariant c f B) (n : x ≠ 0) (l : x ≠ y) (r : x ≠ -y) :
    (4*x*conj x)*(f (quad c x)*(quad c x-quad c y)⁻¹) =
      2*y*(f x*(x-y)⁻¹)+2*f x + (2*y*(f (-x)*(-x-y)⁻¹)+2*f (-x)) := by
  have u : conj x ≠ 0 := by simpa using n
  have v : x+y ≠ 0 := mt eq_neg_of_add_eq_zero_left r
  have p : x-y ≠ 0 := sub_ne_zero.mpr l
  rw [even_away d n,d.step,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,
    show -x-y = -(x+y) by ring,inv_neg]
  field_simp
  ring

public lemma Invariant.integrable (d : Invariant c f B) :
    IntegrableOn f (ball 0 4) :=
  (integrableOn_const (C:=B) measure_ball_lt_top.ne).mono'
    d.measurable.aestronglyMeasurable (Eventually.of_forall d.bound)

/-- The inhomogeneous term is exactly twice the integral. Both sheets
are essential. The three potential singularities in the partial fraction
identity are omitted only on a null set. -/
public theorem velocity_equation (a : c ∈ M) (d : Invariant c f B) (z : ℂ) :
    velocity f (quad c z) = 2*z*velocity f z + 2*(∫ t in ball (0:ℂ) 4, f t) := by
  let G := fun t : ℂ ↦ 2*z*(f t*(t-z)⁻¹)+2*f t
  have v := (velocity_integrable d.measurable d.bound z).const_mul (2*z)
  have u := d.integrable.const_mul 2
  have b : ∀ t, t ∉ body c → G t = 0 := by
    intro t h
    simp [G,d.outside t (fun m ↦ h (interior_subset m))]
  have H : IntegrableOn G (ball 0 4) volume := by
    unfold IntegrableOn
    convert v.add u using 1
  rw [velocity,jacobian _ c,velocity,← integral_const_mul,← integral_const_mul,
    ← integral_add v u]
  refine Eq.trans ?_ (two_sheets a H b)
  apply setIntegral_congr_ae (Pushforward.measurable c)
  filter_upwards [ae_different 0,ae_different z,ae_different (-z)] with t n l r
  exact fun _ ↦ fractions d n l r

private lemma far_zero (a : c ∈ M) (b : ∀ x, ‖g x‖ ≤ B)
    (e : ∀ x, g (quad c x) = 2*x*g x) (m : 2 < ‖x‖) : g x = 0 := by
  by_contra v
  have p := norm_pos_iff.mpr v
  have d (i : ℕ) : 2 < ‖point c x i‖ ∧ 2^i * ‖g x‖ ≤ ‖g (point c x i)‖ := by
    induction i with
    | zero => exact ⟨m,by simp [point]⟩
    | succ i ih =>
      rw [point_step,e,pow_succ',mul_assoc,norm_mul,norm_mul,Complex.norm_ofNat]
      constructor
      · have h := norm_sub_norm_le (point c x i^2) (-c)
        rw [norm_pow,norm_neg,sub_neg_eq_add] at h
        rw [quad]
        nlinarith [ih.1,show ‖c‖ ≤ 2 from critical_bound a 0]
      exact mul_le_mul (by linarith [ih.1]) ih.2 (by positivity) (by positivity)
  obtain ⟨i,k⟩ := pow_unbounded_of_one_lt (B/‖g x‖) (by norm_num : (1:ℝ) < 2)
  exact ((div_lt_iff₀ p).mp k).not_ge ((d i).2.trans (b _))

private lemma vanishes (a : c ∈ M) (b : ∀ x, ‖g x‖ ≤ B)
    (e : ∀ x, g (quad c x) = 2*x*g x) (m : x ∉ body c) : g x = 0 := by
  by_contra v
  have d (i : ℕ) : point c x i ∉ body c ∧ g (point c x i) ≠ 0 := by
    induction i with
    | zero => exact ⟨m,v⟩
    | succ i ih =>
      have j : point c x i ≠ 0 := fun h ↦ ih.1 (h.symm ▸ Julia.origin a)
      rw [point_step,e]
      exact ⟨mt (body_pull a) ih.1,mul_ne_zero (mul_ne_zero two_ne_zero j) ih.2⟩
  exact m (show Tip.bounded c x from fun i ↦ le_of_not_gt fun h ↦
    (d i).2 (far_zero a b e h))

/-- A zero-integral invariant coefficient has zero Cauchy transform
everywhere on the Julia set. -/
public theorem velocity_boundary (a : c ∈ M) (d : Invariant c f B)
    (v : (∫ t in ball (0:ℂ) 4, f t) = 0) (p : x ∈ frontier (body c)) :
    velocity f x = 0 := by
  have j (y : ℂ) : velocity f (quad c y) = 2*y*velocity f y := by
    rw [velocity_equation a d,v,mul_zero,add_zero]
  have e : x ∈ body c := (body_compact a).isClosed.closure_eq ▸ frontier_subset_closure p
  have r := velocity_continuous d.measurable d.bound (show ‖x‖ ≤ 2 from e 0)
  have m : x ∈ closure (body c)ᶜ := by rw [closure_compl]; exact p.2
  obtain ⟨y,w,t⟩ := mem_closure_iff_seq_limit.mp m
  exact tendsto_nhds_unique (r.tendsto.comp t) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i ↦
      (vanishes a (velocity_bound d.measurable d.bound) j (w i)).symm))

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
