module

public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Integrated distortion on a fixed annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- The open band on which the cost of a chart is charged. -/
@[expose] public def band (r : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo (r/2) 4}

public lemma band_measurable (r : ℝ) : MeasurableSet (band r) :=
  measurable_norm measurableSet_Ioo

/-- The real operator norm, even for maps which reverse orientation. -/
@[expose] public def speed (h : ℂ ≃ₜ ℂ) (z : ℂ) : ℝ := ‖fderiv ℝ h z‖

/-- Absolute Jacobian of the plane map. -/
@[expose] public def jac (h : ℂ ≃ₜ ℂ) (z : ℂ) : ℝ := |(fderiv ℝ h z).det|

/-- Polar absolute continuity and the a.e. finite distortion inequality. No
change-of-variables hypothesis is imposed on null sets of the source. -/
public structure Regular (h : ℂ ≃ₜ ℂ) (r : ℝ) (κ : ℂ → ℝ) : Prop where
  circles : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4),
    AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π
  rays : ∀ᵐ t ∂volume.restrict (Ioo (-π) π),
    AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s t)) (r/2) 4
  diff : ∀ᵐ z ∂volume.restrict (band r), DifferentiableAt ℝ h z
  cost : IntegrableOn κ (band r)
  nonneg : ∀ᵐ z ∂volume.restrict (band r), 0 ≤ κ z
  distortion : ∀ᵐ z ∂volume.restrict (band r), speed h z ^ 2 ≤ κ z * jac h z


end
end MandelbrotArea.Periods.Distortion

/-!
# Truncating the logarithmic potential along absolutely continuous paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

@[expose] public def collar (a : ℂ) (b d : ℝ) : Set ℂ :=
  {z | dist a z ∈ Icc b d}

@[expose] public def weight (a : ℂ) (b d : ℝ) : ℂ → ℝ :=
  (collar a b d).indicator fun z ↦ (dist a z)⁻¹

@[expose] public def cap (a : ℂ) (b d : ℝ) (z : ℂ) : ℝ :=
  min (max (dist a z) b) d

@[expose] public def potential (a : ℂ) (b d : ℝ) (z : ℂ) : ℝ :=
  Real.log (cap a b d z)

public lemma collar_measurable (a : ℂ) (b d : ℝ) : MeasurableSet (collar a b d) :=
  (measurable_const.dist measurable_id) measurableSet_Icc

public lemma weight_measurable (a : ℂ) (b d : ℝ) : Measurable (weight a b d) :=
  ((measurable_const.dist measurable_id).inv).indicator (collar_measurable _ _ _)

public lemma weight_nonneg (a : ℂ) (b d : ℝ) (z : ℂ) : 0 ≤ weight a b d z :=
  indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr dist_nonneg) z

public lemma cap_lipschitz (a : ℂ) (b d : ℝ) : LipschitzWith 1 (cap a b d) :=
  ((LipschitzWith.dist_right a).max_const b).min_const d

public lemma cap_lower (a : ℂ) (bd : b ≤ d) (z : ℂ) : b ≤ cap a b d z :=
  le_min (le_max_right ..) bd

public lemma potential_low (bd : b ≤ d) (h : dist a z ≤ b) :
    potential a b d z = Real.log b := by
  simp [potential,cap,max_eq_right h,min_eq_left bd]

public lemma potential_high (h : d ≤ dist a z) :
    potential a b d z = Real.log d := by
  simp [potential,cap,min_eq_right (h.trans (le_max_left _ b))]

private lemma log_dist_aux (hb : 0 < b) (hy : b ≤ v) (h : v ≤ u) :
    dist (Real.log u) (Real.log v) ≤ b⁻¹ * dist u v := by
  have hv := hb.trans_le hy
  have hu := hv.trans_le h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv h)),
    ← Real.log_div hu.ne' hv.ne',Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  calc
    _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = v⁻¹ * (u - v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hb hy) (sub_nonneg.mpr h)

public lemma log_lipschitz (hb : 0 < b) :
    LipschitzOnWith ⟨b⁻¹,by positivity⟩ Real.log (Ici b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total v u with h|h
  · exact log_dist_aux hb hv h
  · rw [dist_comm,dist_comm u]
    exact log_dist_aux hb hu h

public lemma potential_ac (a : ℂ) (hb : 0 < b) (bd : b ≤ d)
    (hγ : AbsolutelyContinuousOnInterval γ p q) :
    AbsolutelyContinuousOnInterval (potential a b d ∘ γ) p q :=
  (log_lipschitz hb).comp_absolutelyContinuousOnInterval
    (fun _ _ ↦ cap_lower a bd _)
    ((cap_lipschitz a b d).comp_absolutelyContinuousOnInterval hγ)

public lemma deriv_cap_le (hγ : HasDerivAt γ w t)
    (hc : DifferentiableAt ℝ (cap a b d ∘ γ) t) :
    |deriv (cap a b d ∘ γ) t| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hc.hasDerivAt).norm
    (hasDerivAt_iff_tendsto_slope.mp hγ).norm
  filter_upwards with u
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using (cap_lipschitz a b d).dist_le_mul (γ u) (γ t)

/-- On the two cutoff circles differentiability is only used along the path.
Away from the closed annulus the truncated potential is locally constant. -/
public lemma deriv_potential_le (hb : 0 < b) (bd : b ≤ d) (hγ : HasDerivAt γ w t)
    (hc : DifferentiableAt ℝ (cap a b d ∘ γ) t) :
    |deriv (potential a b d ∘ γ) t| ≤ weight a b d (γ t) * ‖w‖ := by
  have hh : ContinuousAt (fun u ↦ dist a (γ u)) t :=
    continuousAt_const.dist hγ.continuousAt
  have nn := mul_nonneg (weight_nonneg a b d (γ t)) (norm_nonneg w)
  rcases lt_or_ge (dist a (γ t)) b with lt|lo
  · have e : potential a b d ∘ γ =ᶠ[𝓝 t] fun _ ↦ Real.log b := by
      filter_upwards [hh.eventually (gt_mem_nhds lt)] with u hu
      exact potential_low bd (le_of_lt hu)
    simpa only [e.deriv_eq,deriv_const',abs_zero] using nn
  rcases lt_or_ge d (dist a (γ t)) with lt|hi
  · have e : potential a b d ∘ γ =ᶠ[𝓝 t] fun _ ↦ Real.log d := by
      filter_upwards [hh.eventually (lt_mem_nhds lt)] with u hu
      exact potential_high (le_of_lt hu)
    simpa only [e.deriv_eq,deriv_const',abs_zero] using nn
  have m : γ t ∈ collar a b d := ⟨lo,hi⟩
  have cp : (cap a b d ∘ γ) t = dist a (γ t) := by
    simp [cap,max_eq_left lo,min_eq_left hi]
  have eq : deriv (potential a b d ∘ γ) t =
      deriv (cap a b d ∘ γ) t / (cap a b d ∘ γ) t :=
    (hc.hasDerivAt.log (by rw [cp]; exact (hb.trans_le lo).ne')).deriv
  rw [eq,weight,indicator_of_mem m,cp,abs_div,abs_of_nonneg dist_nonneg,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (deriv_cap_le hγ hc) (by positivity)

end
end MandelbrotArea.Periods.Distortion

/-!
# Polar coordinates on arbitrary measurable sets of radii
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {J : Set ℝ}

@[expose] public def annulus (J : Set ℝ) : Set ℂ := {z | ‖z‖ ∈ J}

@[expose] public def polar (f : ℂ → ℝ) (x : ℝ × ℝ) :=
  x.1 * f (circleMap 0 x.1 x.2)

public lemma polar_repr (x : ℝ × ℝ) :
    Complex.polarCoord.symm x = circleMap 0 x.1 x.2 := by
  simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

public lemma polar_measurable (m : Measurable f) : Measurable (polar f) := by
  unfold polar
  refine measurable_fst.mul (m.comp (show Measurable (fun x : ℝ × ℝ ↦ circleMap 0 x.1 x.2) from ?_))
  simp only [circleMap_zero]
  fun_prop

public lemma polar_box (s : J ⊆ Ioi (0:ℝ)) :
    Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ J ×ˢ univ = J ×ˢ Ioo (-π) π := by
  ext x
  exact ⟨fun e ↦ ⟨e.2.1,e.1.2⟩,fun e ↦ ⟨⟨s e.1,e.2⟩,e.1,mem_univ _⟩⟩

public lemma polar_integral (m : MeasurableSet J) (s : J ⊆ Ioi 0) (f : ℂ → ℝ) :
    (∫ z in annulus J, f z) =
    ∫ x in J ×ˢ Ioo (-π) π, polar f x := by
  have a : MeasurableSet (annulus J) := measurable_norm m
  rw [← integral_indicator a,← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have e : ∀ x ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      x.1 • (annulus J).indicator f (Complex.polarCoord.symm x) =
        (J ×ˢ univ).indicator (polar f) x := by
    intro x hx
    have pp : ‖Complex.polarCoord.symm x‖ = x.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < x.1 from hx.1)]
    have l : Complex.polarCoord.symm x ∈ annulus J ↔ x.1 ∈ J := by
      change ‖Complex.polarCoord.symm x‖ ∈ J ↔ _
      rw [pp]
    by_cases e : x.1 ∈ J
    · rw [indicator_of_mem (l.mpr e),indicator_of_mem (show x ∈ J ×ˢ (univ : Set ℝ) from
        ⟨e,mem_univ _⟩),polar_repr,smul_eq_mul]
      rfl
    · rw [indicator_of_notMem (mt l.mp e),indicator_of_notMem
        (show x ∉ J ×ˢ (univ : Set ℝ) from fun h ↦ e h.1),smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setIntegral_indicator (m.prod MeasurableSet.univ),polar_box s]

public lemma polar_lintegral (m : MeasurableSet J) (s : J ⊆ Ioi 0) (f : ℂ → ℝ) :
    (∫⁻ z in annulus J, ENNReal.ofReal (f z)) =
    ∫⁻ x in J ×ˢ Ioo (-π) π, ENNReal.ofReal (polar f x) := by
  have a : MeasurableSet (annulus J) := measurable_norm m
  let g := fun z ↦ ENNReal.ofReal (f z)
  rw [← lintegral_indicator a,← Complex.lintegral_comp_polarCoord_symm,polarCoord_target]
  have e : ∀ x ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal x.1 • (annulus J).indicator g (Complex.polarCoord.symm x) =
        (J ×ˢ univ).indicator (fun x ↦ ENNReal.ofReal (polar f x)) x := by
    intro x hx
    have xp : 0 < x.1 := hx.1
    have pp : ‖Complex.polarCoord.symm x‖ = x.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < x.1 from hx.1)]
    have l : Complex.polarCoord.symm x ∈ annulus J ↔ x.1 ∈ J := by
      change ‖Complex.polarCoord.symm x‖ ∈ J ↔ _
      rw [pp]
    by_cases e : x.1 ∈ J
    · rw [indicator_of_mem (l.mpr e),indicator_of_mem (show x ∈ J ×ˢ (univ : Set ℝ) from
        ⟨e,mem_univ _⟩),polar_repr,smul_eq_mul,polar,ENNReal.ofReal_mul xp.le]
    · rw [indicator_of_notMem (mt l.mp e),indicator_of_notMem
        (show x ∉ J ×ˢ (univ : Set ℝ) from fun h ↦ e h.1),smul_zero]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setLIntegral_indicator (m.prod MeasurableSet.univ),inter_comm,polar_box s]

public lemma polar_integrable (m : MeasurableSet J) (s : J ⊆ Ioi 0)
    (mf : Measurable f) (nn : ∀ z, 0 ≤ f z) :
    IntegrableOn (polar f) (J ×ˢ Ioo (-π) π) ↔ IntegrableOn f (annulus J) := by
  have rr : 0 ≤ᵐ[volume.restrict (J ×ˢ Ioo (-π) π)] polar f := by
    filter_upwards [ae_restrict_mem (m.prod measurableSet_Ioo)] with x hx
    exact mul_nonneg (le_of_lt (s hx.1)) (nn _)
  have zz : 0 ≤ᵐ[volume.restrict (annulus J)] f := Eventually.of_forall nn
  have l := (hasFiniteIntegral_iff_ofReal rr)
  have e := (hasFiniteIntegral_iff_ofReal zz)
  rw [polar_lintegral m s] at e
  exact ⟨fun h ↦ ⟨mf.aestronglyMeasurable,e.mpr (l.mp h.2)⟩,
    fun h ↦ ⟨(polar_measurable mf).aestronglyMeasurable,l.mpr (e.mp h.2)⟩⟩

public lemma polar_ae {P : ℂ → Prop} (m : MeasurableSet J) (s : J ⊆ Ioi 0)
    (mp : MeasurableSet {z | P z}) (e : ∀ᵐ z ∂volume.restrict (annulus J), P z) :
    ∀ᵐ x ∂volume.restrict (J ×ˢ Ioo (-π) π), P (circleMap 0 x.1 x.2) := by
  let f : ℂ → ℝ := ({z | P z}ᶜ).indicator (fun _ ↦ (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mp.compl
  have n : (∫⁻ z in annulus J, ENNReal.ofReal (f z)) = 0 := by
    rw [lintegral_eq_zero_iff' mf.ennreal_ofReal.aemeasurable]
    filter_upwards [e] with z hz
    simp [f,hz]
  rw [polar_lintegral m s,lintegral_eq_zero_iff'
    (polar_measurable mf).ennreal_ofReal.aemeasurable] at n
  filter_upwards [n,ae_restrict_mem (m.prod measurableSet_Ioo)] with x hx hm
  by_contra h
  have xp : 0 < x.1 := s hm.1
  simp [f,polar,h,xp.not_ge] at hx

end
end MandelbrotArea.Periods.Distortion

/-!
# The Dirichlet energy of the physical cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma collar_compact (a : ℂ) (b d : ℝ) : IsCompact (collar a b d) := by
  apply (isCompact_closedBall a d).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_const.dist continuous_id))
  exact fun z h ↦ mem_closedBall.mpr ((dist_comm z a).le.trans h.2)

public lemma weight_square (a : ℂ) (b d : ℝ) :
    (fun z ↦ weight a b d z ^ 2) =
      (collar a b d).indicator fun z ↦ (dist a z)⁻¹ ^ 2 := by
  ext z
  by_cases h : z ∈ collar a b d <;> simp [weight,h]

public lemma weight_integrable (a : ℂ) (hb : 0 < b) (d : ℝ) :
    Integrable (fun z ↦ weight a b d z ^ 2) := by
  rw [weight_square]
  apply IntegrableOn.integrable_indicator _ (collar_measurable ..)
  refine ContinuousOn.integrableOn_compact (collar_compact ..) ?_
  exact (((continuous_const.dist continuous_id).continuousOn).inv₀
    (fun _ h ↦ (hb.trans_le h.1).ne')).pow 2

public lemma norm_energy (hb : 0 < b) (bd : b ≤ d) :
    (∫ z in annulus (Icc b d), ‖z‖⁻¹ ^ 2) = 2 * π * Real.log (d/b) := by
  have s : Icc b d ⊆ Ioi 0 := fun _ h ↦ hb.trans_le h.1
  rw [polar_integral measurableSet_Icc s,Measure.volume_eq_prod]
  have e : ∀ x ∈ Icc b d ×ˢ Ioo (-π) π,
      polar (fun z ↦ ‖z‖⁻¹ ^ 2) x = x.1⁻¹ * (1:ℝ) := by
    intro x hx
    have xp : 0 < x.1 := s hx.1
    rw [polar,norm_circleMap_zero,abs_of_pos xp]
    field_simp
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) e,
    setIntegral_prod_mul (fun x : ℝ ↦ x⁻¹) (fun _ : ℝ ↦ (1:ℝ)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le bd,
    integral_inv_of_pos hb (hb.trans_le bd),setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
  ring

public lemma weight_energy (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    (∫ z, weight a b d z ^ 2) = 2 * π * Real.log (d/b) := by
  have e : (fun z ↦ weight a b d (a + z) ^ 2) =
      (annulus (Icc b d)).indicator fun z ↦ ‖z‖⁻¹ ^ 2 := by
    have tr : ∀ z : ℂ, dist a (a+z) = ‖z‖ := by
      intro z
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    have h : ∀ z : ℂ, a+z ∈ collar a b d ↔ z ∈ annulus (Icc b d) := by
      intro z
      change dist a (a+z) ∈ Icc b d ↔ ‖z‖ ∈ Icc b d
      rw [tr]
    ext z
    by_cases m : z ∈ annulus (Icc b d)
    · rw [weight,indicator_of_mem ((h z).mpr m),tr,indicator_of_mem m]
    · rw [weight,indicator_of_notMem (mt (h z).mp m),indicator_of_notMem m]; norm_num
  rw [← integral_add_left_eq_self (fun z ↦ weight a b d z ^ 2) a,e,
    integral_indicator (show MeasurableSet (annulus (Icc b d)) from measurable_norm measurableSet_Icc)]
  exact norm_energy hb bd

end
end MandelbrotArea.Periods.Distortion

/-!
# Cauchy–Schwarz with a possibly vanishing Jacobian
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

private lemma quadratic (h : 0 ≤ p) (k : 0 ≤ q) (l : s ^ 2 ≤ p * q) (u : ℝ) :
    0 ≤ p * (u*u) + (-2*s) * u + q := by
  rcases h.eq_or_lt with h|h
  · subst p
    have hs : s = 0 := by nlinarith
    simpa [hs]
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith only [l,sq_nonneg (p*u-s)]

public theorem integral_product_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l m w : X → ℝ}
    (il : Integrable l μ) (im : Integrable m μ)
    (mw : AEStronglyMeasurable w μ)
    (nl : 0 ≤ᵐ[μ] l) (nm : 0 ≤ᵐ[μ] m) (nw : 0 ≤ᵐ[μ] w)
    (e : ∀ᵐ x ∂μ, w x ^ 2 ≤ l x * m x) :
    Integrable w μ ∧ (∫ x, w x ∂μ)^2 ≤ (∫ x, l x ∂μ) * (∫ x, m x ∂μ) := by
  have iw : Integrable w μ := by
    apply (il.add im).mono' mw
    filter_upwards [e,nl,nm,nw] with x he hl hm hw
    change 0 ≤ l x at hl
    change 0 ≤ m x at hm
    change 0 ≤ w x at hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw,Pi.add_apply]
    linarith only [quadratic hl hm he 1,hw]
  refine ⟨iw,?_⟩
  have h : ∀ t : ℝ, 0 ≤ (∫ x, l x ∂μ)*(t*t) +
      (-2*(∫ x, w x ∂μ))*t + (∫ x, m x ∂μ) := by
    intro t
    have eq : 0 ≤ ∫ x, (l x * (t*t) + -2*w x*t) + m x ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [e,nl,nm] with x he hl hm
      exact quadratic hl hm he t
    have it := (iw.const_mul (-2)).mul_const t
    have both : Integrable (fun x ↦ l x * (t*t) + -2*w x*t) μ :=
      (il.mul_const (t*t)).add it
    rwa [integral_add both im,integral_add (il.mul_const (t*t)) it,
      integral_mul_const,integral_mul_const,integral_const_mul] at eq
  have k := discrim_le_zero h
  unfold discrim at k
  nlinarith only [k]

@[expose] public def density (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) (z : ℂ) :=
  weight a b d (h z) * speed h z

public lemma density_measurable (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) :
    Measurable (density h a b d) :=
  ((weight_measurable ..).comp h.measurable).mul (measurable_fderiv ℝ h).norm

public lemma density_nonneg (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) (z : ℂ) :
    0 ≤ density h a b d z :=
  mul_nonneg (weight_nonneg ..) (norm_nonneg _)

public lemma Regular.area_ineq (H : Regular h r κ) (ig : Integrable g)
    (ng : ∀ z, 0 ≤ g z) :
    IntegrableOn (fun z ↦ jac h z * g (h z)) (band r) ∧
    (∫ z in band r, jac h z * g (h z)) ≤ ∫ w, g w := by
  let S := band r ∩ {z | DifferentiableAt ℝ h z}
  have m : MeasurableSet S := (band_measurable r).inter (measurableSet_of_differentiableAt ℝ h)
  have e : band r =ᵐ[volume] S := by
    filter_upwards [(ae_restrict_iff' (band_measurable r)).mp H.diff] with z hz
    exact propext ⟨fun t ↦ ⟨t,hz t⟩,fun t ↦ t.1⟩
  have a : ∀ z ∈ S, HasFDerivWithinAt h (fderiv ℝ h z) S z :=
    fun z t ↦ t.2.hasFDerivAt.hasFDerivWithinAt
  unfold IntegrableOn
  rw [Measure.restrict_congr_set e]
  constructor
  · exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m a
      h.injective.injOn g).mp ig.integrableOn
  · exact (integral_image_eq_integral_abs_det_fderiv_smul volume m a
      h.injective.injOn g).symm.le.trans
      (setIntegral_le_integral ig (Eventually.of_forall ng))

/-- The upper bound for the integral of the pulled back length density.
Both integrability and the estimate follow from the distortion inequality. -/
public theorem Regular.upper (H : Regular h r κ) (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    IntegrableOn (density h a b d) (band r) ∧
    (∫ z in band r, density h a b d z) ^ 2 ≤
      (∫ z in band r, κ z) * (2 * π * Real.log (d/b)) := by
  obtain ⟨ig,eg⟩ := H.area_ineq (weight_integrable a hb d) (fun _ ↦ sq_nonneg _)
  rw [weight_energy a hb bd] at eg
  have n : ∀ᵐ z ∂volume.restrict (band r), 0 ≤ jac h z * weight a b d (h z) ^ 2 :=
    Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have e : ∀ᵐ z ∂volume.restrict (band r),
      density h a b d z ^ 2 ≤ κ z * (jac h z * weight a b d (h z) ^ 2) := by
    filter_upwards [H.distortion] with z hz
    rw [density,mul_pow,← mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  obtain ⟨i,t⟩ := integral_product_bound H.cost ig
    (density_measurable h a b d).aestronglyMeasurable H.nonneg n
    (Eventually.of_forall (density_nonneg h a b d)) e
  exact ⟨i,t.trans (mul_le_mul_of_nonneg_left eg (integral_nonneg_of_ae H.nonneg))⟩

end
end MandelbrotArea.Periods.Distortion

/-!
# Variation on a path and on a closed loop
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

private lemma path_integral (h : AbsolutelyContinuousOnInterval φ p q) (l : p ≤ q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ t ∂volume.restrict (Ioo p q), |deriv φ t| ≤ ψ t) :
    (∫ t in p..q, |deriv φ t|) ≤ ∫ t in Ioo p q, ψ t := by
  rw [intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le l).mp h.intervalIntegrable_deriv).abs i k

private lemma path_endpoints (h : AbsolutelyContinuousOnInterval φ p q) (l : p ≤ q) :
    |φ q - φ p| ≤ ∫ t in p..q, |deriv φ t| := by
  rw [← h.integral_deriv_eq_sub,intervalIntegral.integral_of_le l,
    intervalIntegral.integral_of_le l]
  exact abs_integral_le_integral_abs

private lemma path_inside (h : AbsolutelyContinuousOnInterval φ p q) (a : p ≤ s)
    (b : s ≤ t) (c : t ≤ q) : AbsolutelyContinuousOnInterval φ s t := by
  apply h.mono
  rw [uIcc_of_le b,uIcc_of_le (a.trans (b.trans c))]
  exact Icc_subset_Icc a c

private lemma ordered_variation (h : AbsolutelyContinuousOnInterval φ p q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ v ∂volume.restrict (Ioo p q), |deriv φ v| ≤ ψ v)
    (a : p ≤ s) (b : s ≤ t) (c : t ≤ q) :
    |φ t - φ s| ≤ (∫ v in Ioo p q, ψ v) ∧
    (φ p = φ q → 2*|φ t - φ s| ≤ ∫ v in Ioo p q, ψ v) := by
  have ps := path_inside h le_rfl a (b.trans c)
  have st := path_inside h a b c
  have tq := path_inside h (a.trans b) c le_rfl
  have pt := path_inside h le_rfl (a.trans b) c
  have m := path_integral h (a.trans (b.trans c)) i k
  rw [← intervalIntegral.integral_add_adjacent_intervals pt.intervalIntegrable_deriv.abs
    tq.intervalIntegrable_deriv.abs,← intervalIntegral.integral_add_adjacent_intervals
    ps.intervalIntegrable_deriv.abs st.intervalIntegrable_deriv.abs] at m
  have e : |φ s - φ p| + |φ t - φ s| + |φ q - φ t| ≤ ∫ v in Ioo p q, ψ v :=
    le_trans (add_le_add (add_le_add (path_endpoints ps a) (path_endpoints st b))
      (path_endpoints tq c)) m
  constructor
  · linarith only [e, abs_nonneg (φ s - φ p), abs_nonneg (φ q - φ t)]
  intro l
  rw [l] at e
  have f := abs_sub_le (φ s) (φ q) (φ t)
  rw [abs_sub_comm (φ s) (φ t)] at f
  linarith

/-- The two arcs of a closed path each carry at least the absolute
difference of any two values. -/
public theorem variation (h : AbsolutelyContinuousOnInterval φ p q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ v ∂volume.restrict (Ioo p q), |deriv φ v| ≤ ψ v)
    (a : s ∈ Icc p q) (b : t ∈ Icc p q) :
    |φ t - φ s| ≤ (∫ v in Ioo p q, ψ v) ∧
    (φ p = φ q → 2*|φ t - φ s| ≤ ∫ v in Ioo p q, ψ v) := by
  rcases le_total s t with l|l
  · exact ordered_variation h i k a.1 l b.2
  rw [abs_sub_comm]
  exact ordered_variation h i k b.1 l a.2

end
end MandelbrotArea.Periods.Distortion

/-!
# Circle and radial oscillation of the pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma path_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (pq : p ≤ q)
    (ac : AbsolutelyContinuousOnInterval (h ∘ γ) p q)
    (diff : ∀ᵐ t ∂volume.restrict (Ioo p q), DifferentiableAt ℝ h (γ t))
    (der : ∀ t, ∃ z, HasDerivAt γ z t ∧ ‖z‖ = s) :
    ∀ᵐ t ∂volume.restrict (Ioo p q),
      |deriv (potential a b d ∘ (h ∘ γ)) t| ≤ s * density h a b d (γ t) := by
  have cp := (cap_lipschitz a b d).comp_absolutelyContinuousOnInterval ac
  filter_upwards [diff,ae_restrict_of_ae cp.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with t ft ct mt
  obtain ⟨z,dz,nz⟩ := der t
  have cc := ct (by rw [uIcc_of_le pq];exact Ioo_subset_Icc_self mt)
  have fg := ft.hasFDerivAt.comp_hasDerivAt t dz
  apply (deriv_potential_le hb bd fg cc).trans
  calc
    _ ≤ weight a b d (h (γ t)) * (speed h (γ t)*‖z‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ h (γ t)).le_opNorm z) (weight_nonneg ..)
    _ = _ := by rw [nz,density]; ring

public lemma circle_closed (s : ℝ) : circleMap 0 s (-π) = circleMap 0 s π := by
  have e := periodic_circleMap 0 s (-π)
  rw [show -π + 2*π = π by ring] at e
  exact e.symm

public lemma arg_circle (hz : ‖z‖ = s) :
    ∃ u ∈ Icc (-π) π, circleMap 0 s u = z := by
  refine ⟨z.arg,Ioc_subset_Icc_self (Complex.arg_mem_Ioc z),?_⟩
  rw [circleMap_zero,← hz,Complex.norm_mul_exp_arg_mul_I]

public lemma circle_speed (hs : 0 ≤ s) (t : ℝ) :
    ∃ z, HasDerivAt (circleMap 0 s) z t ∧ ‖z‖ = s :=
  ⟨_,hasDerivAt_circleMap 0 s t,by rw [norm_mul,Complex.norm_I,mul_one,
    norm_circleMap_zero,abs_of_nonneg hs]⟩

public lemma ray_speed (v t : ℝ) :
    ∃ z, HasDerivAt (fun s ↦ circleMap 0 s v) z t ∧ ‖z‖ = 1 := by
  have h : HasDerivAt (fun y : ℝ ↦ (y:ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  simp only [circleMap_zero]
  exact ⟨_,h.mul_const _,by rw [one_mul,Complex.norm_exp_ofReal_mul_I]⟩

@[expose] public def value (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d s t : ℝ) :=
  potential a b d (h (circleMap 0 s t))

@[expose] public def around (f : ℂ → ℝ) (s : ℝ) :=
  ∫ t in Ioo (-π) π, polar f (s,t)

@[expose] public def along (f : ℂ → ℝ) (r t : ℝ) :=
  ∫ s in Ioo (r/2) 4, polar f (s,t)

public lemma loop_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (hs : 0 ≤ s)
    (ac : AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π)
    (diff : ∀ᵐ t ∂volume.restrict (Ioo (-π) π), DifferentiableAt ℝ h (circleMap 0 s t))
    (i : IntegrableOn (fun t ↦ polar (density h a b d) (s,t)) (Ioo (-π) π))
    (hu : u ∈ Icc (-π) π) (hv : v ∈ Icc (-π) π) :
    2 * |value h a b d s v - value h a b d s u| ≤ around (density h a b d) s := by
  have k := path_bound (γ := circleMap 0 s) (h := h) a hb bd
    (neg_le_self Real.pi_pos.le) ac diff (circle_speed hs)
  have e : AbsolutelyContinuousOnInterval (value h a b d s) (-π) π :=
    potential_ac a hb bd ac
  exact (variation e i k hu hv).2 (by rw [value,value,circle_closed])

public lemma line_bound (a : ℂ) (hb : 0 < b) (bd : b ≤ d) (hr : 0 < r)
    (ac : AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s v)) (r/2) 4)
    (diff : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4), DifferentiableAt ℝ h (circleMap 0 s v))
    (i : IntegrableOn (fun s ↦ polar (density h a b d) (s,v)) (Ioo (r/2) 4))
    (hs : s ∈ Icc (r/2) 4) (ht : t ∈ Icc (r/2) 4) :
    r * |value h a b d t v - value h a b d s v| ≤ 2 * along (density h a b d) r v := by
  have k := path_bound (γ := fun s ↦ circleMap 0 s v) (h := h)
    a hb bd (hs.1.trans hs.2) ac diff (ray_speed v)
  have e : AbsolutelyContinuousOnInterval (fun y ↦ value h a b d y v) (r/2) 4 :=
    potential_ac a hb bd ac
  have g : IntegrableOn (fun s ↦ 2/r * polar (density h a b d) (s,v)) (Ioo (r/2) 4) :=
    i.const_mul _
  have kk : ∀ᵐ y ∂volume.restrict (Ioo (r/2) 4),
      |deriv (fun z ↦ value h a b d z v) y| ≤ 2/r * polar (density h a b d) (y,v) := by
    filter_upwards [k,ae_restrict_mem measurableSet_Ioo] with y ky my
    refine ky.trans ?_
    change 1 * density h a b d _ ≤ 2/r * (y * density h a b d _)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg ..)
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith [my.1]
  have u := (variation e g kk hs ht).1
  rw [integral_const_mul] at u
  exact (mul_le_mul_of_nonneg_left u hr.le).trans_eq (by unfold along; field_simp)

end
end MandelbrotArea.Periods.Distortion

/-!
# Selecting polar slices outside the exceptional null sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

public lemma good_slice {P : ℝ → Prop} (pq : p < q)
    (i : IntegrableOn φ (Ioo p q)) (e : ∀ᵐ t ∂volume.restrict (Ioo p q), P t) :
    ∃ t ∈ Ioo p q, P t ∧ (q-p)*φ t ≤ ∫ s in Ioo p q, φ s := by
  have z : volume.restrict (Ioo p q) ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr pq)).ne'
  have k := (ae_restrict_mem measurableSet_Ioo).and e
  obtain ⟨x,hx,l⟩ := exists_notMem_null_le_average z i (ae_iff.mp k)
  have m : x ∈ Ioo p q ∧ P x := not_not.mp hx
  rw [setAverage_eq,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr pq.le),
    le_inv_mul_iff₀ (sub_pos.mpr pq)] at l
  exact ⟨x,m.1,m.2,l⟩

public structure Slices (r : ℝ) (V : ℝ → ℝ → ℝ) (W : ℂ → ℝ) : Prop where
  loops : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4), ∀ u ∈ Icc (-π) π, ∀ v ∈ Icc (-π) π,
    2 * |V s v - V s u| ≤ around W s
  lines : ∀ᵐ v ∂volume.restrict (Ioo (-π) π), ∀ s ∈ Icc (r/2) 4, ∀ t ∈ Icc (r/2) 4,
    r * |V t v - V s v| ≤ 2 * along W r v
  circles : IntegrableOn (around W) (Ioo (r/2) 4)
  rays : IntegrableOn (along W r) (Ioo (-π) π)
  first : (∫ s in Ioo (r/2) 4, around W s) = ∫ z in band r, W z
  second : (∫ t in Ioo (-π) π, along W r t) = ∫ z in band r, W z

public theorem Regular.slices (H : Regular h r κ) (hr : 0 < r)
    (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    Slices r (value h a b d) (density h a b d) := by
  let W := density h a b d
  have sub : Ioo (r/2) 4 ⊆ Ioi 0 := fun _ e ↦ (half_pos hr).trans e.1
  have i := (polar_integrable measurableSet_Ioo sub (density_measurable h a b d)
    (density_nonneg h a b d)).mpr (H.upper a hb bd).1
  have e := polar_ae measurableSet_Ioo sub (measurableSet_of_differentiableAt ℝ h) H.diff
  have j : (∫ z in band r, W z) =
      ∫ x in Ioo (r/2) 4 ×ˢ Ioo (-π) π, polar W x :=
    polar_integral measurableSet_Ioo sub W
  unfold IntegrableOn at i
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at i e j
  refine ⟨?_,?_,i.integral_prod_left,i.integral_prod_right,?_,?_⟩
  · filter_upwards [H.circles,Measure.ae_ae_of_ae_prod e,i.prod_right_ae,
      ae_restrict_mem measurableSet_Ioo] with s ac df it hs
    exact fun _ u _ v ↦ loop_bound a hb bd (le_of_lt (show 0 < s from sub hs)) ac df it u v
  · have u := Measure.measurePreserving_swap.quasiMeasurePreserving.ae e
    filter_upwards [H.rays,Measure.ae_ae_of_ae_prod u,i.prod_left_ae] with t ac df it
    exact fun _ x _ y ↦ line_bound a hb bd hr ac df it x y
  · exact (integral_prod _ i).symm.trans j.symm
  · exact (integral_prod_symm _ i).symm.trans j.symm

end
end MandelbrotArea.Periods.Distortion

/-!
# An explicit lower length estimate from the two crossing families
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {V : ℝ → ℝ → ℝ}

public lemma around_nonneg (nn : ∀ z, 0 ≤ W z) (hs : 0 ≤ s) : 0 ≤ around W s :=
  integral_nonneg fun _ ↦ mul_nonneg hs (nn _)

public lemma Slices.arcs (H : Slices r V W) (hr : 0 < r) (hr' : r ≤ 1)
    (nn : ∀ z, 0 ≤ W z)
    (hit₀ : ∀ s ∈ Ioo (r/2) r, ∃ u ∈ Icc (-π) π, V s u = A)
    (hit₁ : ∀ t ∈ Ioo 2 4, ∃ u ∈ Icc (-π) π, V t u = B) :
    ∃ s ∈ Ioo (r/2) r, ∃ t ∈ Ioo (2:ℝ) 4, ∀ v ∈ Icc (-π) π,
      r * (|V s v - A| + |V t v - B|) ≤ ∫ z in band r, W z := by
  have x : Ioo (r/2) r ⊆ Ioo (r/2) 4 := Ioo_subset_Ioo le_rfl (by linarith)
  have y : Ioo (2:ℝ) 4 ⊆ Ioo (r/2) 4 := Ioo_subset_Ioo (by linarith) le_rfl
  obtain ⟨s,hs,qs,as⟩ := good_slice (half_lt_self hr) (H.circles.mono_set x)
    (ae_restrict_of_ae_restrict_of_subset x H.loops)
  obtain ⟨t,ht,qt,at'⟩ := good_slice (show (2:ℝ) < 4 by norm_num) (H.circles.mono_set y)
    (ae_restrict_of_ae_restrict_of_subset y H.loops)
  obtain ⟨u,hu,eu⟩ := hit₀ s hs
  obtain ⟨w,hw,ew⟩ := hit₁ t ht
  have d : Disjoint (Ioo (r/2) r) (Ioo 2 4) :=
    Set.disjoint_left.mpr (fun _ hx hy ↦ by linarith [hx.2,hy.1])
  have n : 0 ≤ᵐ[volume.restrict (Ioo (r/2) 4)] around W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact around_nonneg nn ((half_pos hr).trans hz.1).le
  have h := setIntegral_mono_set H.circles n (Eventually.of_forall
    (show Ioo (r/2) r ∪ Ioo 2 4 ⊆ Ioo (r/2) 4 from union_subset x y))
  rw [setIntegral_union d measurableSet_Ioo (H.circles.mono_set x) (H.circles.mono_set y),
    H.first] at h
  refine ⟨s,hs,t,ht,?_⟩
  intro v hv
  have f := qs _ hu _ hv
  have g := qt _ hw _ hv
  rw [eu] at f
  rw [ew] at g
  rw [mul_add]
  refine (add_le_add ?_ ?_).trans h
  · linarith only [mul_le_mul_of_nonneg_left f hr.le,as]
  · linarith only [mul_le_mul_of_nonneg_right (show r ≤ 4 by linarith)
      (abs_nonneg (V t v - B)),g,at']

public theorem Slices.lower (H : Slices r V W) (hr : 0 < r) (hr' : r ≤ 1)
    (nn : ∀ z, 0 ≤ W z)
    (hit₀ : ∀ s ∈ Ioo (r/2) r, ∃ u ∈ Icc (-π) π, V s u = A)
    (hit₁ : ∀ t ∈ Ioo 2 4, ∃ u ∈ Icc (-π) π, V t u = B) :
    r * (B-A) ≤ (1 + 1/π) * ∫ z in band r, W z := by
  obtain ⟨s,hs,t,ht,l⟩ := H.arcs hr hr' nn hit₀ hit₁
  obtain ⟨v,hv,line,e⟩ := good_slice (by linarith [Real.pi_pos] : -π < π) H.rays H.lines
  have a := l v (Ioo_subset_Icc_self hv)
  have k := line s ⟨hs.1.le,by linarith [hs.2]⟩ t ⟨by linarith [ht.1],ht.2.le⟩
  rw [H.second] at e
  have b : r * |V t v - V s v| ≤ (1/π) * ∫ z in band r, W z := by
    rw [one_div,le_inv_mul_iff₀ Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left k Real.pi_pos.le,e]
  have c : B-A ≤ |V s v-A| + |V t v-B| + |V t v-V s v| := by
    linarith only [le_abs_self (V s v-A),neg_le_abs (V t v-B),le_abs_self (V t v-V s v)]
  exact (mul_le_mul_of_nonneg_left c hr.le).trans (by
    rw [mul_add,add_mul,one_mul]
    exact add_le_add a b)

end
end MandelbrotArea.Periods.Distortion

/-!
# Crossing radii by lifting straight lines through the chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- The lifted straight line, parametrized from the origin to the preimage
of the marked endpoint and continued beyond it. -/
@[expose] public def line (h : ℂ ≃ₜ ℂ) (z : ℂ) (t : ℝ) :=
  h.symm (h 0 + t • (h z - h 0))

public lemma line_zero (h : ℂ ≃ₜ ℂ) (z : ℂ) : line h z 0 = 0 := by simp [line]

public lemma line_one (h : ℂ ≃ₜ ℂ) (z : ℂ) : line h z 1 = z := by simp [line]

public lemma line_distance (h : ℂ ≃ₜ ℂ) (z : ℂ) (ht : 0 ≤ t) :
    dist (h 0) (h (line h z t)) = t * dist (h 0) (h z) := by
  rw [line,h.apply_symm_apply,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht,dist_comm,dist_eq_norm]

public lemma line_ivt (h : ℂ ≃ₜ ℂ) (z : ℂ) (pq : p ≤ q)
    (l : ‖line h z p‖ ≤ s) (u : s ≤ ‖line h z q‖) :
    ∃ w, ‖w‖ = s ∧ ∃ t ∈ Icc p q, w = line h z t := by
  have c : Continuous (fun t ↦ ‖line h z t‖) :=
    (h.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  obtain ⟨t,m,e⟩ := intermediate_value_Icc pq c.continuousOn (show s ∈ Icc _ _ from ⟨l,u⟩)
  exact ⟨_,e,t,m,rfl⟩

/-- The inradius is attained, and every smaller centred circle in the
source has a point at or below this physical radius. -/
public theorem reach (h : ℂ ≃ₜ ℂ) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ball (h 0) b ⊆ h '' ball 0 r ∧
      ∀ s ∈ Icc 0 r, ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h w) ≤ b := by
  have ne : (sphere (0:ℂ) r).Nonempty := ⟨_,circleMap_mem_sphere 0 hr.le 0⟩
  obtain ⟨z,hz,low⟩ := (isCompact_sphere _ _).exists_isMinOn ne
    (continuous_const.dist h.continuous).continuousOn (f := fun z ↦ dist (h 0) (h z))
  have zr : ‖z‖ = r := by simpa [mem_sphere] using hz
  have nz : 0 ≠ z := by rintro rfl; simp at zr; linarith
  refine ⟨dist (h 0) (h z),dist_pos.mpr (h.injective.ne nz),?_,?_⟩
  · intro w hw
    refine ⟨h.symm w,mem_ball_zero_iff.mpr ?_,h.apply_symm_apply _⟩
    by_contra! e
    obtain ⟨y,hy,t,m,rfl⟩ := line_ivt (s := r) h (h.symm w) zero_le_one
      (by rw [line_zero,norm_zero]; exact hr.le) (by rw [line_one];exact e)
    have l := low (show line h (h.symm w) t ∈ sphere (0:ℂ) r by simpa [mem_sphere] using hy)
    change dist (h 0) (h z) ≤ dist (h 0) (h (line h (h.symm w) t)) at l
    rw [line_distance h _ m.1,h.apply_symm_apply] at l
    have e' := l.trans (mul_le_of_le_one_left dist_nonneg m.2)
    exact (mem_ball.mp hw).not_ge (e'.trans_eq (dist_comm ..))
  · intro s hs
    obtain ⟨y,hy,t,m,rfl⟩ := line_ivt (s := s) h z zero_le_one
      (by rw [line_zero,norm_zero];exact hs.1) (by rw [line_one,zr];exact hs.2)
    exact ⟨_,hy,(line_distance h z m.1).le.trans (mul_le_of_le_one_left dist_nonneg m.2)⟩

/-- Continue the lifted line beyond the marked point. Compactness of
the image of the closed radius-four disk forces an exit. -/
public theorem beyond (h : ℂ ≃ₜ ℂ) (hx : ‖x‖ ≤ 2)
    (hd : 0 < dist (h 0) (h x)) (hs : s ∈ Icc (2:ℝ) 4) :
    ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h x) ≤ dist (h 0) (h w) := by
  have ne : (closedBall (0:ℂ) 4).Nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨z,_,high⟩ := (isCompact_closedBall _ _).exists_isMaxOn ne
    (continuous_const.dist h.continuous).continuousOn (f := fun z ↦ dist (h 0) (h z))
  let q := dist (h 0) (h z) / dist (h 0) (h x) + 1
  have u : 1 ≤ q := le_add_of_nonneg_left (div_nonneg dist_nonneg hd.le)
  have out : s ≤ ‖line h x q‖ := by
    by_contra! k
    have l := high (show line h x q ∈ closedBall 0 4 from
      mem_closedBall_zero_iff.mpr (k.le.trans hs.2))
    change dist (h 0) (h (line h x q)) ≤ dist (h 0) (h z) at l
    rw [line_distance h x (zero_le_one.trans u)] at l
    unfold q at l
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at l
    linarith
  obtain ⟨w,hw,t,m,rfl⟩ := line_ivt (s := s) h x u (by rw [line_one];exact hx.trans hs.1) out
  exact ⟨_,hw,(le_mul_of_one_le_left dist_nonneg m.1).trans_eq
    (line_distance h x (zero_le_one.trans m.1)).symm⟩

public theorem Regular.lower (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) (hb : 0 < b) (bd : b ≤ dist (h 0) (h x))
    (small : ∀ s ∈ Icc 0 r, ∃ w : ℂ, ‖w‖ = s ∧ dist (h 0) (h w) ≤ b) :
    r * Real.log (dist (h 0) (h x)/b) ≤
      (1 + 1/π) * ∫ z in band r, density h (h 0) b (dist (h 0) (h x)) z := by
  rw [Real.log_div (hb.trans_le bd).ne' hb.ne']
  apply (H.slices hr (h 0) hb bd).lower hr hr' (density_nonneg h _ _ _)
  · intro s hs
    obtain ⟨w,hw,kw⟩ := small s ⟨((half_pos hr).trans hs.1).le,hs.2.le⟩
    obtain ⟨u,hu,eu⟩ := arg_circle hw
    exact ⟨u,hu,by rw [value,eu,potential_low bd kw]⟩
  · intro s hs
    obtain ⟨w,hw,kw⟩ := beyond h hx (hb.trans_le bd) (Ioo_subset_Icc_self hs)
    obtain ⟨u,hu,eu⟩ := arg_circle hw
    exact ⟨u,hu,by rw [value,eu,potential_high kw]⟩

end
end MandelbrotArea.Periods.Distortion

/-!
# Integrated distortion controls the normalized distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- Coefficient of the accumulated distortion in the logarithmic area
comparison. Radii in the normalization are $r/2,r,2,4$. -/
@[expose] public def rate (r : ℝ) := 4 * π * (1 + 1/π)^2 / r^2

public lemma rate_pos (hr : 0 < r) : 0 < rate r := by unfold rate; positivity

private lemma log_bound (hr : 0 < r) (hl : 0 < L)
    (up : A^2 ≤ M * (2 * π * L)) (lo : r * L ≤ (1 + 1/π) * A) :
    2*L ≤ rate r * M := by
  have t : (r * L)^2 ≤ (1 + 1/π)^2 * (M * (2 * π * L)) := by
    refine (pow_le_pow_left₀ (mul_pos hr hl).le lo 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left up (sq_nonneg _)
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
  apply le_of_mul_le_mul_right _ hl
  linarith only [t]

public theorem Regular.radius (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) :
    ∃ b : ℝ, 0 < b ∧ ball (h 0) b ⊆ h '' ball 0 r ∧
      dist (h 0) (h x)^2 ≤ Real.exp (rate r * ∫ z in band r, κ z) * b^2 := by
  obtain ⟨b,hb,sub,small⟩ := reach h hr
  have nn : 0 ≤ ∫ z in band r, κ z := integral_nonneg_of_ae H.nonneg
  refine ⟨b,hb,sub,?_⟩
  rcases le_or_gt (dist (h 0) (h x)) b with e|e
  · exact (pow_le_pow_left₀ dist_nonneg e 2).trans (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_exp (mul_nonneg (rate_pos hr).le nn)))
  have hl := Real.log_pos ((one_lt_div hb).mpr e)
  have k := log_bound hr hl (H.upper (h 0) hb e.le).2 (H.lower hr hr' hx hb e.le small)
  have l := Real.exp_monotone k
  rw [two_mul,Real.exp_add,Real.exp_log (div_pos (hb.trans e) hb),← pow_two,div_pow] at l
  exact (div_le_iff₀ (sq_pos_of_pos hb)).mp l

public lemma ball_area (a : ℂ) (hb : 0 ≤ b) : volume.real (ball a b) = b^2 * π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb,ENNReal.coe_toReal,NNReal.coe_real_pi]

/-- Area comparison for an arbitrary finite-area set containing the chart
of the inner disk. No orientation or null-set preservation is assumed. -/
public theorem Regular.area (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤ Real.exp (rate r * ∫ z in band r, κ z) * volume.real U := by
  obtain ⟨b,hb,l,k⟩ := H.radius hr hr' hx
  have low := measureReal_mono (l.trans sub.image_subset) fin
  rw [ball_area _ hb.le] at low
  rw [dist_comm]
  refine (mul_le_mul_of_nonneg_right k Real.pi_pos.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left low (Real.exp_pos _).le

end
end MandelbrotArea.Periods.Distortion

/-!
# Coverage from charts with logarithmically growing cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {ι : Type*} {centres : ι → ℂ} {regions : ι → Set ℂ}

/-- The cost after multiplication by the geometric coefficient is allowed
to grow at unit logarithmic rate. No common radius is required. -/
@[expose] public def Witness (c a : ℂ) (U : Set ℂ) (B : ℝ) : Prop :=
  ∃ (r : ℝ) (h : ℂ ≃ₜ ℂ) (κ : ℂ → ℝ), 0 < r ∧ r ≤ 1 ∧ Regular h r κ ∧ h 0 = a ∧
    (∃ x : ℂ, ‖x‖ ≤ 2 ∧ h x = c) ∧ MapsTo h (ball 0 r) U ∧
    rate r * (∫ z in band r, κ z) ≤ B

public theorem Witness.area (k : Witness c a U B) (fin : volume U ≠ ∞) :
    dist c a^2 * π ≤ Real.exp B * volume.real U := by
  obtain ⟨r,h,κ,hr,u,H,rfl,⟨x,hx,rfl⟩,m,e⟩ := k
  exact (H.area hr u hx m fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone e) measureReal_nonneg)

/-- A count of distinct marked regions in terms of their own areas. -/
public theorem family_coverage (finite : ∀ i, volume (regions i) ≠ ∞)
    (v : ℕ → ι) (inj : Injective v)
    (charts : ∀ j, Witness c (centres (v j)) (regions (v j)) (B + Real.log ((j:ℝ)+1)))
    (n : ℕ) :
    ∃ s : Finset ι, s.card = n ∧
      ∀ i ∈ s, dist c (centres i)^2 * π ≤ Real.exp B * n * volume.real (regions i) := by
  classical
  refine ⟨(Finset.range n).image v,by rw [Finset.card_image_of_injective _ inj,
    Finset.card_range],?_⟩
  intro i m
  obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp m
  have e := (charts j).area (finite _)
  rw [Real.exp_add,Real.exp_log (by positivity : 0 < (j:ℝ)+1)] at e
  have l : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp t
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) measureReal_nonneg)

public theorem infinite_coverage (finite : ∀ i, volume (regions i) ≠ ∞)
    (charts : {i | Witness c (centres i) (regions i) B}.Infinite) (n : ℕ) :
    ∃ s : Finset ι, s.card = n ∧
      ∀ i ∈ s, dist c (centres i)^2 * π ≤ Real.exp B * n * volume.real (regions i) := by
  let e := charts.natEmbedding _
  refine family_coverage finite (fun j ↦ (e j).val) (Subtype.val_injective.comp e.injective)
    (fun j ↦ ?_) n
  obtain ⟨r,h,κ,hr,u,H,l,x,m,k⟩ := (e j).property
  exact ⟨r,h,κ,hr,u,H,l,x,m,k.trans (le_add_of_nonneg_right (Real.log_nonneg
    (le_add_of_nonneg_left (Nat.cast_nonneg _))))⟩

end
end MandelbrotArea.Periods.Distortion

/-!
# Dilatation under complex rescaling and real-linear composition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section


variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ}

public abbrev PlaneMap := ℂ →L[ℝ] ℂ

/-- The operator inequality also allows a vanishing real differential. -/
@[expose] public def Dilatation (A : PlaneMap) (B : ℝ) := ‖A‖^2 ≤ B * |A.det|

variable {F G : PlaneMap}

public lemma det_comp (F G : PlaneMap) : (F.comp G).det = F.det * G.det :=
  LinearMap.det_comp F.toLinearMap G.toLinearMap

public lemma complex_slope {a : ℂ} (d : HasDerivAt f a x) :
    fderiv ℝ f x = a • ContinuousLinearMap.id ℝ ℂ := by
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv]
  ext t
  simp [mul_comm]

public lemma det_scale (a : ℂ) :
    (a • ContinuousLinearMap.id ℝ ℂ).det = ‖a‖^2 := by
  change Algebra.norm ℝ a = ‖a‖^2
  rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

public lemma det_rescale (a : ℂ) (F : PlaneMap) : (a • F).det = ‖a‖^2 * F.det := by
  have e : a • F = (a • ContinuousLinearMap.id ℝ ℂ).comp F := rfl
  rw [e,det_comp,det_scale]

public lemma Dilatation.scale (u : Dilatation F B) (a : ℂ) : Dilatation (a • F) B := by
  unfold Dilatation
  rw [norm_smul,det_rescale,abs_mul,abs_sq,mul_pow,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left u (sq_nonneg _)

public lemma scale_iff (e : a ≠ 0) : Dilatation (a • F) B ↔ Dilatation F B := by
  refine ⟨fun d ↦ ?_,fun d ↦ d.scale _⟩
  simpa only [inv_smul_smul₀ e] using d.scale a⁻¹

public lemma Dilatation.one : Dilatation (ContinuousLinearMap.id ℝ ℂ) 1 := by
  simp [Dilatation,ContinuousLinearMap.det]

public lemma Dilatation.holomorphic (d : DifferentiableAt ℂ f x) :
    Dilatation (fderiv ℝ f x) 1 := by
  rw [complex_slope d.hasDerivAt]
  exact one.scale _

public lemma Dilatation.mono (u : Dilatation F B) (l : B ≤ M) :
    Dilatation F M :=
  le_trans u (mul_le_mul_of_nonneg_right l (abs_nonneg _))

public lemma Dilatation.comp (u : Dilatation F B) (v : Dilatation G M) :
    Dilatation (F.comp G) (B*M) := by
  unfold Dilatation at *
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (F.opNorm_comp_le G) 2) ?_
  rw [det_comp,abs_mul,mul_pow,mul_mul_mul_comm B M]
  exact mul_le_mul u v (sq_nonneg _) (le_trans (sq_nonneg _) u)

public lemma Dilatation.compose (d : DifferentiableAt ℝ f (g x))
    (e : DifferentiableAt ℝ g x)
    (u : Dilatation (fderiv ℝ f (g x)) B) (v : Dilatation (fderiv ℝ g x) M) :
    Dilatation (fderiv ℝ (f ∘ g) x) (B*M) := by
  rw [fderiv_comp x d e]
  exact u.comp v

end
end MandelbrotArea.Periods.Surgery

/-!
# Exact distortion transfer along an implicit parameter mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section


variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ}

open Asymptotics

variable {F : ℂ × ℂ → ℂ}

/-- Real differential of a slice, with the parameter held fixed. -/
@[expose] public def slice (F : ℂ × ℂ → ℂ) (t x : ℂ) : PlaneMap :=
  fderiv ℝ (fun w ↦ F (t,w)) x

/-- A local relation for a continuous parameter selection. Transversality
is required only at the selected point and only in the complex parameter. -/
public structure Mark (f : ℂ → ℂ) (x : ℂ) (F : ℂ × ℂ → ℂ) (a : ℂ) : Prop where
  graph : ∀ᶠ y in 𝓝 x, F (f y,y) = 0
  joint : DifferentiableAt ℝ F (f x,x)
  parameter : HasDerivAt (fun t ↦ F (t,x)) a (f x)
  regular : a ≠ 0

public lemma Mark.differential (g : Mark f x F a) (z w : ℂ) :
    fderiv ℝ F (f x,x) (z,w) = a*z + slice F (f x) x w := by
  have b := (g.joint.hasFDerivAt.comp (f x)
    ((hasFDerivAt_id (𝕜:=ℝ) (f x)).prodMk (hasFDerivAt_const x (f x)))).fderiv
  have d := (g.joint.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) (f x) x).prodMk (hasFDerivAt_id x))).fderiv
  have u := complex_slope g.parameter
  have e : fderiv ℝ F (f x,x) (z,0) = a*z := by
    have h := congrArg (fun L : PlaneMap ↦ L z) (b.symm.trans u)
    simpa using h
  have h : fderiv ℝ F (f x,x) (0,w) = slice F (f x) x w := by
    have h := congrArg (fun L : PlaneMap ↦ L w) d.symm
    simpa [slice,Function.comp_def] using h
  rw [← e,← h,← map_add]
  simp

public lemma Mark.error (g : Mark f x F a) (p : ContinuousAt f x) :
    (fun y ↦ a*(f y-f x) + slice F (f x) x (y-x)) =o[𝓝 x]
      (fun y ↦ (f y-f x,y-x)) := by
  have q : Tendsto (fun y ↦ (f y,y)) (𝓝 x) (𝓝 (f x,x)) :=
    p.prodMk continuousAt_id
  have e := (g.joint.hasFDerivAt.isLittleO.comp_tendsto q).neg_left
  refine e.congr' ?_ EventuallyEq.rfl
  filter_upwards [g.graph] with y hy
  simp only [comp_apply,hy,g.graph.self_of_nhds,sub_self,zero_sub,neg_neg]
  exact g.differential _ _

public lemma Mark.bound (g : Mark f x F a) (p : ContinuousAt f x) :
    (fun y ↦ (f y-f x,y-x)) =O[𝓝 x] (fun y ↦ y-x) := by
  let A := slice F (f x) x
  have b := norm_pos_iff.mpr g.regular
  apply isBigO_iff.mpr
  refine ⟨1 + 2*‖A‖/‖a‖,?_⟩
  filter_upwards [(g.error p).def (half_pos b)] with y e
  simp only [Prod.norm_mk] at e ⊢
  rcases le_total ‖f y-f x‖ ‖y-x‖ with s|s
  · rw [max_eq_right s]
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity)
  rw [max_eq_left s] at e ⊢
  have d := norm_le_norm_sub_add (a * (f y-f x)) (-A (y-x))
  rw [norm_mul, sub_neg_eq_add, norm_neg] at d
  have v := d.trans (add_le_add e (A.le_opNorm _))
  apply le_of_mul_le_mul_left _ b
  field_simp
  linarith only [v,mul_nonneg b.le (norm_nonneg (y-x))]

/-- The chosen parameter is differentiable without any regularity of the
motion away from the graph beyond the derivative at this point. -/
public theorem Mark.derivative (g : Mark f x F a) (p : ContinuousAt f x) :
    HasFDerivAt f ((-a⁻¹) • slice F (f x) x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have e := ((g.error p).trans_isBigO (g.bound p)).const_mul_left a⁻¹
  refine e.congr (fun y ↦ ?_) (fun _ ↦ rfl)
  rw [mul_add,inv_mul_cancel_left₀ g.regular,smul_apply,
    smul_eq_mul,neg_mul,sub_neg_eq_add]

/-- No lower bound on the transverse speed enters the distortion. -/
public theorem Mark.distortion (g : Mark f x F a) (p : ContinuousAt f x) :
    Dilatation (fderiv ℝ f x) B ↔ Dilatation (slice F (f x) x) B := by
  rw [(g.derivative p).fderiv]
  exact scale_iff (neg_ne_zero.mpr (inv_ne_zero g.regular))

end
end MandelbrotArea.Periods.Surgery

/-!
# Integrating finite families of charges on the annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section


variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ}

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


end
end MandelbrotArea.Periods.Surgery

/-!
# A sufficient local condition on implicit parameter charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section


variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ}

open Distortion

/-- The only Sobolev input on the parameter selection. The a.e. derivative
and distortion will come from the implicit equation. -/
public structure Polar (h : ℂ ≃ₜ ℂ) (r : ℝ) : Prop where
  circles : ∀ᵐ s ∂volume.restrict (Ioo (r/2) 4),
    AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π
  rays : ∀ᵐ t ∂volume.restrict (Ioo (-π) π),
    AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s t)) (r/2) 4

/-- Piecewise implicit relations are allowed, for instance on lifted sheets. -/
@[expose] public def Slices (h : ℂ ≃ₜ ℂ) (r : ℝ) (κ : ℂ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (band r), ∃ (F : ℂ × ℂ → ℂ) (a : ℂ),
    Mark h x F a ∧ Dilatation (slice F (h x) x) (κ x)

public theorem Slices.regular (q : Slices h r κ) (p : Polar h r) (m : Estimate r κ M) :
    Distortion.Regular h r κ := by
  refine ⟨p.circles,p.rays,?_,m.cost,m.nonneg,?_⟩
  · filter_upwards [q] with x e
    obtain ⟨_,_,b,_⟩ := e
    exact (b.derivative h.continuous.continuousAt).differentiableAt
  filter_upwards [q] with x e
  obtain ⟨_,_,b,y⟩ := e
  exact (b.distortion h.continuous.continuousAt).mpr y


end
end MandelbrotArea.Periods.Surgery

/-!
# Integrated distortion from two squared packing sums and implicit markings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Surgery

/-- Prices and two independent area accounts for a finite set of cuts. -/
public structure Payment (I : Finset ℕ) (P m t a : ℕ → ℝ) (C D : ℝ) : Prop where
  prices : ∀ j ∈ I, 0 ≤ P j
  product : ∀ j ∈ I, P j * (a j)^2 = 1024 * m j * t j
  mass : ∑ j ∈ I, (m j)^2 ≤ C
  widths : ∑ j ∈ I, (t j)^2 ≤ D

variable {I : Finset ℕ} {P m₀ t₀ a₀ : ℕ → ℝ} {C : ℝ} {w₀ : ℕ → ℂ → ℝ}

public theorem Payment.total (q : Payment I P m₀ t₀ a₀ C D) :
    ∑ j ∈ I, P j * (a₀ j)^2 ≤ 1024 * √C * √D := by
  calc
    _ = 1024 * ∑ j ∈ I, m₀ j * t₀ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j u ↦ (q.product j u).trans (mul_assoc ..)
    _ ≤ 1024 * (√C * √D) :=
      mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt I m₀ t₀).trans
        (mul_le_mul (Real.sqrt_le_sqrt q.mass) (Real.sqrt_le_sqrt q.widths)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
    _ = _ := (mul_assoc ..).symm

public lemma Payment.estimate (q : Payment I P m₀ t₀ a₀ C D) (b : 0 ≤ B) (y : 0 ≤ A)
    (e : ∀ j ∈ I, Estimate r (w₀ j) (A*(a₀ j)^2)) :
    Estimate r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x) (16*π*B + A*(1024*√C*√D)) := by
  have u := Estimate.sum (I:=I) (W:=fun j x ↦ P j * w₀ j x) (A₀:=fun j ↦ P j*(A*(a₀ j)^2))
    (fun j d ↦ (e j d).mul (q.prices j d))
  refine ((Estimate.constant r b).add u).mono (add_le_add_right ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.total y)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (mul_left_comm _ _ _).le

/-- The separate implicit equations are local and may depend on the point.
The prices multiply measurable profiles. The profiles may overlap. -/
public theorem Payment.area (q : Payment I P m₀ t₀ a₀ C D)
    (b : 0 ≤ B) (y : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1)
    (e : ∀ j ∈ I, Estimate r (w₀ j) (A*(a₀ j)^2))
    (ac : Surgery.Polar h r)
    (mark : Surgery.Slices h r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x))
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤
      Real.exp (rate r * (16*π*B + A*(1024*√C*√D))) * volume.real U := by
  have g := q.estimate b y e
  exact ((mark.regular ac g).area hr hr' hx sub fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone
      (mul_le_mul_of_nonneg_left g.upper (rate_pos hr).le)) measureReal_nonneg)

/-- If the normalized final conformal radius is y, the spent target area and
the loss at the origin bound each other in the following directions. -/
public structure Retained (I : Finset ℕ) (P a : ℕ → ℝ) (L D y : ℝ) : Prop where
  large : ∀ j ∈ I, L ≤ P j
  final : D + y^2 ≤ 1024^2
  loss : 1024 - y ≤ 2048 * ∑ j ∈ I, a j ^ 2

variable {y : ℝ}

public lemma Retained.control (r : Retained I P a₀ L D y) :
    L * (∑ j ∈ I, a₀ j ^ 2) ≤ ∑ j ∈ I, P j * (a₀ j)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j v ↦ mul_le_mul_of_nonneg_right (r.large j v) (sq_nonneg _)

/-- The price-weighted total is O(1/L), with no restriction on the number of cuts. -/
public theorem Payment.threshold (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L * (∑ j ∈ I, P j * (a₀ j)^2) ≤ 2^42 * C := by
  have k : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q.mass
  let T := ∑ j ∈ I, P j * (a₀ j)^2
  have w : T = 1024 * ∑ j ∈ I, m₀ j * t₀ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j u ↦ (q.product j u).trans (mul_assoc ..)
  have z : T ^ 2 ≤ 1024^2 * (C * D) := by
    rw [w,mul_pow]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq I m₀ t₀).trans
      (mul_le_mul q.mass q.widths (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) k)) (sq_nonneg _)
  have d : L * D ≤ 2^22 * T := by
    have t : D ≤ 2^22 * ∑ j ∈ I, a₀ j ^ 2 := by
      linarith only [r.final,r.loss,sq_nonneg (1024-y)]
    change _ ≤ 2^22 * (∑ j ∈ I, P j * (a₀ j)^2)
    linarith only [mul_le_mul_of_nonneg_left t l.le,r.control]
  change L*T ≤ 2^42*C
  by_cases v : 0 < T
  · apply le_of_mul_le_mul_right _ v
    linarith only [mul_le_mul_of_nonneg_left z l.le,mul_le_mul_of_nonneg_left d k]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos l.le (le_of_not_gt v)) (by positivity)

public theorem Payment.margins (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L^2 * (∑ j ∈ I, a₀ j ^ 2) ≤ 2^42 * C := by
  linarith only [mul_le_mul_of_nonneg_left r.control l.le,q.threshold r l]

public theorem Payment.shrink (q : Payment I P m₀ t₀ a₀ C D)
    (r : Retained I P a₀ L D y) (l : 0 < L) :
    L^2 * (1024 - y) ≤ 2^53 * C := by
  linarith only [mul_le_mul_of_nonneg_left r.loss (sq_nonneg L),q.margins r l]

/-- The integral allowed on each cut may now grow linearly in the threshold. -/
public theorem Payment.estimate_threshold (q : Payment I P m₀ t₀ a₀ C D)
    (u : Retained I P a₀ L D y) (l : 0 < L) (b : 0 ≤ B) (v : 0 ≤ A)
    (e : ∀ j ∈ I, Estimate r (w₀ j) ((A*L)*(a₀ j)^2)) :
    Estimate r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x) (16*π*B + A*(2^42*C)) := by
  have g := Estimate.sum (I:=I) (W:=fun j x ↦ P j * w₀ j x)
    (A₀:=fun j ↦ P j*((A*L)*(a₀ j)^2)) (fun j d ↦ (e j d).mul (q.prices j d))
  refine ((Estimate.constant r b).add g).mono (add_le_add_right ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.threshold u l) v)
  rw [← mul_assoc,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (mul_left_comm _ _ _).le

public theorem Payment.area_threshold (q : Payment I P m₀ t₀ a₀ C D)
    (u : Retained I P a₀ L D y) (l : 0 < L) (b : 0 ≤ B) (v : 0 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1)
    (e : ∀ j ∈ I, Estimate r (w₀ j) ((A*L)*(a₀ j)^2))
    (ac : Surgery.Polar h r)
    (mark : Surgery.Slices h r (fun x ↦ B + ∑ j ∈ I, P j * w₀ j x))
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤
      Real.exp (rate r * (16*π*B + A*(2^42*C))) * volume.real U := by
  have g := q.estimate_threshold u l b v e
  exact ((mark.regular ac g).area hr hr' hx sub fin).trans
    (mul_le_mul_of_nonneg_right (Real.exp_monotone
      (mul_le_mul_of_nonneg_left g.upper (rate_pos hr).le)) measureReal_nonneg)

end
end MandelbrotArea.Periods.Distortion
