module

public import MandelbrotArea.StationarySpeed
public import MandelbrotArea.StationaryPrincipalLimit
public import MandelbrotArea.StationaryIntegratedPhase
public import MandelbrotArea.StationaryExtension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Reduction to the limiting product identity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
open Focus

/-- Simultaneous limits at a sequence of nearly neutral singular
marked systems. T extends the product with the squared displacement.
S extends the Lie derivative of the limiting differential. -/
public structure Configuration (ι : Type) where
  A : ι → Focus
  U : Ultrafilter ι
  q : ℂ → ℂ
  d : ℝ
  θ : ℂ
  v : ℂ → ℂ
  T : ℂ → ℂ
  S : ℂ → ℂ
  mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1)
  an : AnalyticOnNhd ℂ q (E A U)ᶜ
  t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ
  peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖
  td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d)
  dn : 0 ≤ d
  dir : Tendsto (fun i ↦ (A i).τ / (‖(A i).τ‖:ℂ)) (U : Filter ι) (𝓝 θ)
  unit : ‖θ‖ = 1
  conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ
  av : Differentiable ℂ v
  aT : Differentiable ℂ T
  aS : Differentiable ℂ S
  dt : ∀ x, deriv T x = v x * S x
  marked : ∀ a ∈ E A U, T a = d
  away : ∀ z ∈ (E A U)ᶜ, T z = v z ^ 2 * q z ∧ S z = 2 * deriv v z * q z + v z * deriv q z

namespace Configuration
variable {ι : Type}

/-- All the limits exist along the original ultrafilter. This
construction allows the limiting double pole coefficient to be zero. -/
public theorem obtain_data {A : ι → Focus} {U : Ultrafilter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1)) :
    ∃ L : Configuration ι, L.A = A ∧ L.U = U := by
  obtain ⟨q,an,t,dt,peak⟩ := Focus.model A U
  obtain ⟨v,conv,av⟩ := displacement mu an t dt peak
  have b (i : ι) : (A i).α ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg zero_le_one (A i).mp.le,(div_le_one (A i).mp).mpr (A i).prof.one⟩
  obtain ⟨d,hd,td⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun i ↦ (A i).α) (s := Icc (0:ℝ) 1) (by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact (show ∀ᶠ i in (U : Filter ι), (A i).α ∈ Icc (0:ℝ) 1 from Eventually.of_forall b))
  rw [Ultrafilter.coe_map] at td
  have sph (i : ι) : (A i).τ / (‖(A i).τ‖:ℂ) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (A i).tau_ne)]
  obtain ⟨θ,hθ,dir⟩ := take_limit (U := U) (isCompact_sphere _ _) (Eventually.of_forall sph)
  obtain ⟨T,S,aT,aS,dT,ma,off⟩ := extension (d := (d:ℂ)) (E_closed A U) (E_discrete A U)
    av an (fun _ m ↦ v_marks conv av m) (fun _ m ↦ principal_limit mu t td conv av m)
  exact ⟨⟨A,U,q,d,θ,v,T,S,mu,an,t,peak,td,hd.1,dir,mem_sphere_zero_iff_norm.mp hθ,
    conv,av,aT,aS,dT,ma,off⟩,rfl,rfl⟩

variable (L : Configuration ι)

public theorem initial : L.v 0 = 0 ∧ deriv L.v 0 = 1 :=
  v_marks L.conv L.av (zero_mem_E L.A L.U)

public theorem second : L.v 1 = 0 :=
  (v_marks L.conv L.av (one_mem_E L.A L.U)).1

/-- The integrated first variation holds for the entire extension S
on every compact regular patch with a known multiplicity. -/
public theorem mass {N : ℕ} (K : Set ℂ) (hk : IsCompact K)
    (sub : K ⊆ {z : ℂ | z ∉ E L.A L.U ∧ L.q z ≠ 0})
    (ov : ∀ᶠ i in (L.U : Filter ι), ForwardMultiplicity (L.A i).c (L.A i).p (L.A i).Ψ K N) :
    (∫ z in K, phase L.θ (L.S z) (L.q z)) ≤ N * (60 * π) * L.d := by
  refine le_trans (le_of_eq ?_) (integrated_phase L.mu L.an L.t L.td L.conv L.av L.dir K hk sub ov)
  apply setIntegral_congr_fun hk.measurableSet
  intro z m
  dsimp only
  rw [(L.away z (sub m).1).2]

public theorem product (vanish : ∀ x, L.S x = 0) :
    ∀ z ∈ (E L.A L.U)ᶜ, L.v z ^ 2 * L.q z = L.d := by
  have zero (z : ℂ) : deriv L.T z = 0 := by rw [L.dt,vanish,mul_zero]
  intro z hz
  rw [← (L.away z hz).1,is_const_of_deriv_eq_zero L.aT zero z 0,
    L.marked 0 (zero_mem_E L.A L.U)]

public theorem contradiction (prod : ∀ z ∈ (E L.A L.U)ᶜ, L.v z ^ 2 * L.q z = L.d) :
    False :=
  product_contradiction L.mu L.an L.t L.peak L.td L.conv L.av prod

end Configuration

/-- The displacement and direction have been constructed. Only
constancy of the product is required of a limiting configuration. -/
public theorem regular_of_product
    (prod : ∀ L : Configuration ℕ, ∀ z ∈ (E L.A L.U)ᶜ, L.v z ^ 2 * L.q z = L.d) :
    ∃ R : ℝ, 1 < R ∧ Sheets.Regular R := by
  apply Focus.regular
  intro A U mu
  obtain ⟨L,_,_⟩ := Configuration.obtain_data mu
  exact L.contradiction (prod L)

end
end MandelbrotArea.Periods.Stationary
