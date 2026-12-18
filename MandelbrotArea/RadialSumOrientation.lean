module

public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Uniqueness of a scaled boundary velocity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

@[expose] public def velocity (U : ↑components) (w : ℂ) :=
  ((period U:ℂ)^2 * w) * deriv (extended U) w

public lemma inside {g : ℝ → ℂ} {v : ℝ} (h : 0 < v) (u : ‖g 0‖ = 1)
    (d : HasDerivAt g (-(v:ℂ) * g 0) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t ∈ ball 0 1 := by
  have t := d.tendsto_slope_zero_right
  filter_upwards [t.eventually (ball_mem_nhds _ h),
    Ioo_mem_nhdsGT (inv_pos.mpr h)] with a ha wa
  have p := wa.1
  have q : a * v < 1 := by
    rw [← lt_div_iff₀ h,one_div]
    exact wa.2
  rw [dist_eq_norm,zero_add,Complex.real_smul,Complex.ofReal_inv] at ha
  have f : 0 < (a:ℝ) := p
  have y := mul_lt_mul_of_pos_left ha f
  have e : ‖g a - (1 - (a:ℂ)*v)*g 0‖ < a*v := by
    calc
      _ = ‖(a:ℂ) * ((a:ℂ)⁻¹ * (g a - g 0) - -(v:ℂ) * g 0)‖ := by
        congr 1
        rw [mul_sub,mul_inv_cancel_left₀ (by exact_mod_cast f.ne')]
        ring
      _ < _ := by rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg f.le]
  have w : ‖(1 - (a:ℂ)*v)*g 0‖ = 1-a*v := by
    rw [norm_mul,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr q.le),u,mul_one]
  rw [mem_ball_zero_iff]
  have s := norm_le_norm_sub_add (g a) ((1 - (a:ℂ)*v)*g 0)
  linarith

public lemma enters (U : ↑components) (h : ‖w‖ = 1) (p : velocity U w ≠ 0) :
    ∃ g : ℝ → ℂ, Tendsto g (𝓝[>] 0) (𝓝 w) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), g t ∈ ball 0 1 ∧
        extended U (g t) = extended U w - (t:ℂ) * velocity U w := by
  have a := (at_circle U h.le).hasStrictDerivAt
  have d : deriv (extended U) w ≠ 0 := right_ne_zero_of_mul p
  let G := a.localInverse _ _ _ d
  let e := fun t : ℂ ↦ extended U w - t * velocity U w
  have he : HasDerivAt e (-velocity U w) 0 := by
    simpa only [zero_sub,one_mul] using ((hasDerivAt_const (0:ℂ) (extended U w)).fun_sub
      ((hasDerivAt_id' (0:ℂ)).mul_const (velocity U w)))
  have he0 : e 0 = extended U w := by simp [e]
  have hG : G (extended U w) = w := (a.eventually_left_inverse d).self_of_nhds
  let g := fun t : ℝ ↦ G (e t)
  have hg0 : g 0 = w := by rw [show g 0 = G (e (0:ℝ)) from rfl,Complex.ofReal_zero,he0,hG]
  have k : HasDerivAt g (-((period U:ℝ)^2:ℝ) * g 0) 0 := by
    have z := (a.to_localInverse d).hasDerivAt.comp_of_eq 0 he he0.symm
    rw [velocity,← neg_mul,mul_left_comm,inv_mul_cancel₀ d,mul_one] at z
    rw [hg0,Complex.ofReal_pow,Complex.ofReal_natCast,neg_mul]
    rw [← Complex.ofReal_zero] at z
    exact z.comp_ofReal
  have b : Tendsto g (𝓝[>] 0) (𝓝 w) := by
    rw [← hg0]
    exact k.continuousAt.continuousWithinAt
  refine ⟨g,b,?_⟩
  have l : Tendsto (fun t : ℝ ↦ e t) (𝓝[>] 0) (𝓝 (extended U w)) := by
    rw [← he0]
    exact (he.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_zero).continuousWithinAt
  exact (inside (sq_pos_of_pos (by exact_mod_cast period_pos U)) (by rwa [hg0]) k).and
    (l.eventually (a.eventually_right_inverse d))

public lemma interior (U : ↑components) (p : w ∈ ball (0:ℂ) 1) : extended U w ∈ U.val := by
  have b : period (componentOf (central U)) = index (central U)+1 :=
    (Nat.sub_add_cancel (period_pos _)).symm
  have h := (inverseBranch _).onto (center_mem (central U)) b
  rw [central_spec] at h
  rw [restrict U p,← h]
  exact mem_image_of_mem _ p

public lemma unique (h : ‖w‖ = 1) (i : ‖z‖ = 1) (e : extended U w = extended V z)
    (l : velocity U w = velocity V z) (p : velocity U w ≠ 0) : U = V ∧ w = z := by
  obtain ⟨F,a,f⟩ := enters U h p
  obtain ⟨G,b,g⟩ := enters V i (l ▸ p)
  have y : ∀ᶠ t in 𝓝[>] (0:ℝ), F t ∈ ball 0 1 ∧ G t ∈ ball 0 1 ∧
      extended U (F t) = extended V (G t) := by
    filter_upwards [f,g] with t v u
    exact ⟨v.1,u.1,v.2.trans (by rw [e,l,u.2])⟩
  have j : U = V := by
    by_contra n
    obtain ⟨t,u,v,k⟩ := y.exists
    have d := components_disjoint U.property V.property (fun q ↦ n (Subtype.ext q))
    exact disjoint_left.mp d (interior U u) (k.symm ▸ interior V v)
  subst V
  refine ⟨rfl,tendsto_nhds_unique_of_eventuallyEq a b ?_⟩
  filter_upwards [y] with t v
  exact (inverseBranch (central U)).injective v.1 v.2.1
    ((restrict U v.1).symm.trans (v.2.2.trans (restrict U v.2.1)))

end
end MandelbrotArea.Periods.RadialSum
