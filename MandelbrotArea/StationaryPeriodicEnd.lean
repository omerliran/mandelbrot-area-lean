module

public import MandelbrotArea.StationaryMarks
public import MandelbrotArea.StationaryTestLimit
import MandelbrotArea.StationaryReciprocal
import MandelbrotArea.StationaryTravel
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The periodic limiting configuration is impossible

Choose a violating depth and a point on the test circle for each
configuration. Along the ultrafilter the points approach a noninteger,
so the transported displacements stay nonzero. The reciprocal equation
then forces the test values to converge to the same nonzero constant.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {v q : ℂ → ℂ}

private lemma noninteger {z : ℂ} (hz : z ∈ sphere (0:ℂ) (3/2)) :
    z ∉ range (fun m : ℤ ↦ (m : ℂ)) := by
  rintro ⟨m,rfl⟩
  rw [mem_sphere_zero_iff_norm,Complex.norm_intCast,← Int.cast_abs] at hz
  have e : |m| * 2 = 3 := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mp hz
  omega

private lemma transported_test {k : ι → ℕ} {x : ι → ℂ} {z : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (an : Differentiable ℂ v) (aq : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (hk : ∀ᶠ i in (U : Filter ι), k i < (A i).p)
    (tr : TendstoLocallyUniformlyOn (fun i ↦ pull (A i).Q ((A i).Y (k i))) q
      (U : Filter ι) (E A U)ᶜ)
    (tx : Tendsto x (U : Filter ι) (𝓝 z)) (hz : z ∈ (E A U)ᶜ) (nz : v z ≠ 0) :
    Tendsto (fun i ↦ deriv ((A i).Y (k i)) (x i) * (A i).J ((A i).Y (k i) (x i)))
      (U : Filter ι) (𝓝 (q z * v z * (deriv v z - 1))) := by
  have txq : Tendsto x (U : Filter ι) (𝓝[(E A U)ᶜ] z) := by
    rwa [(E_closed A U).isOpen_compl.nhdsWithin_eq hz]
  have tq := tr.tendsto_comp (aq.continuousOn _ hz) hz txq
  have txv : Tendsto x (U : Filter ι) (𝓝[univ] z) := by rwa [nhdsWithin_univ]
  obtain ⟨u,d⟩ := U_limit mu conv an hk
  have tu := u.tendsto_comp (an.continuous.continuousOn _ (mem_univ _)) (mem_univ _) txv
  have du := d.tendsto_comp (an.deriv.continuous.continuousOn _ (mem_univ _)) (mem_univ _) txv
  have dw : Tendsto (fun i ↦ deriv ((A i).W (k i)) (x i)) (U : Filter ι) (𝓝 1) := by
    refine (approach mu (k := k) (hk.mono fun _ h ↦ h.le) tx).2.congr' ?_
    filter_upwards [hk] with i hi
    exact ((A i).W_deriv hi.le _).symm
  have t := ((tq.mul tu).mul (du.sub dw)).div (dw.pow 2) (pow_ne_zero _ one_ne_zero)
  rw [one_pow,div_one] at t
  apply t.congr'
  filter_upwards [hk,tu.eventually_ne nz,dw.eventually_ne one_ne_zero] with i hi ui wi
  refine ((A i).test_identity hi.le ?_ wi.symm).symm
  intro j _ eq
  apply ui
  rw [Focus.U,eq,Sample.V_mark,zero_div]

/-- The periodic branch contradicts the primitive test once the
displacement and all transported differentials converge. -/
public theorem periodic_end
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (an : Differentiable ℂ v) (marks : E A U = range (fun m : ℤ ↦ (m : ℂ)))
    (per : Periodic v 1) (zero : ∀ z : ℂ, v z = 0 ↔ ∃ m : ℤ, z = m)
    (slope : ∀ m : ℤ, deriv v m = 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖1 / v z‖^2 ≤ C * (1 + ‖z‖)^3)
    (aq : AnalyticOnNhd ℂ q (E A U)ᶜ) (prod : ∀ x ∈ (E A U)ᶜ, (v x)^2 * q x = 1)
    (tr : ∀ k : ι → ℕ, (∀ᶠ i in (U : Filter ι), k i < (A i).p) →
      TendstoLocallyUniformlyOn (fun i ↦ pull (A i).Q ((A i).Y (k i))) q
        (U : Filter ι) (E A U)ᶜ) : False := by
  obtain ⟨C,nc,solve⟩ := reciprocal (fun z _ ↦ an.analyticAt z) per zero slope growth
  have bad (i : ι) : ∃ k < (A i).p, ∃ x ∈ sphere (0:ℂ) (3/2),
      1/2 < ‖deriv ((A i).Y k) x * (A i).J ((A i).Y k x) / C - 1‖ := by
    by_contra! good
    exact (A i).test_chart nc good
  choose k hk x hx large using bad
  obtain ⟨z,hz,tx⟩ := take_limit (U := U) (isCompact_sphere _ _) (Eventually.of_forall hx)
  have away : z ∈ (E A U)ᶜ := by rw [marks]; exact noninteger hz
  have nz : v z ≠ 0 := by
    intro h
    have eq := prod z away
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    exact zero_ne_one eq
  have lt := Eventually.of_forall (f := (U : Filter ι)) hk
  have t := transported_test mu conv an aq lt (tr k lt) tx away nz
  have eq : q z * v z * (deriv v z - 1) = C := by
    rw [solve z]
    calc
      _ = C * ((v z)^2 * q z) := by ring
      _ = C := by rw [prod z away,mul_one]
  have limit := t.div_const C
  rw [eq,div_self nc] at limit
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp limit (1/2) (by norm_num)).exists
  rw [dist_eq_norm] at hi
  exact (large i).not_ge hi.le

end MandelbrotArea.Periods.Stationary.Focus
