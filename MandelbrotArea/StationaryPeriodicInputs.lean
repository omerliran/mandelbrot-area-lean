module

public import MandelbrotArea.StationaryPeriodicModel
public import MandelbrotArea.StationaryPrincipalLimit
public import MandelbrotArea.StationarySymmetry
import MandelbrotArea.StationaryKey
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.NormNum

/-!
# The translation case of the limiting differential

The first variation inherits the period of the displacement and the
differential. At the integer marks, the principal part at zero and the
growth estimate on the strip determine the quadratic kernel model.
-/

open Set Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q v S : ℂ → ℂ} {d : ℝ}

private lemma shift_derivative {f : ℂ → ℂ} {z : ℂ}
    (eq : (fun w ↦ f (w+1)) =ᶠ[𝓝 z] f) : deriv f (z+1) = deriv f z := by
  rw [← deriv_comp_add_const]
  exact eq.deriv_eq

private lemma variation_period (aS : Differentiable ℂ S)
    (seqn : ∀ z ∈ (E A U)ᶜ, S z = 2 * deriv v z * q z + v z * deriv q z)
    (marks : E A U = range (fun m : ℤ ↦ (m:ℂ))) (pv : Periodic v 1)
    (per : ∀ z ∈ (E A U)ᶜ, q (z+1) = q z) : Periodic S 1 := by
  have op := (E_closed A U).isOpen_compl
  have shift (z : ℂ) (hz : z ∈ (E A U)ᶜ) : S (z+1) = S z := by
    have hz' : z+1 ∈ (E A U)ᶜ := by
      rw [marks, mem_compl_iff, ← period_exp_eq_one_iff, add_mul, one_mul, Complex.exp_add,
        show Complex.exp periodL = 1 from Complex.exp_two_pi_mul_I, mul_one, period_exp_eq_one_iff,
        ← marks]
      exact hz
    have dq : deriv q (z+1) = deriv q z :=
      shift_derivative ((op.eventually_mem hz).mono fun w hw ↦ per w hw)
    have dv : deriv v (z+1) = deriv v z := shift_derivative (Eventually.of_forall pv)
    rw [seqn (z+1) hz', seqn z hz, dv, dq, pv z, per z hz]
  have off : Complex.I ∈ (E A U)ᶜ := by
    rw [marks]
    rintro ⟨m, e⟩
    have h := congrArg Complex.im e
    norm_num at h
  have a : AnalyticOnNhd ℂ (fun z ↦ S (z+1)) univ :=
    fun z _ ↦ (aS.analyticAt (z+1)).comp (f := fun z : ℂ ↦ z+1)
      (analyticAt_id.add analyticAt_const)
  have b : AnalyticOnNhd ℂ S univ := fun z _ ↦ aS.analyticAt z
  have eq := a.eq_of_eventuallyEq b (z₀ := Complex.I)
    ((op.eventually_mem off).mono fun z hz ↦ shift z hz)
  exact fun z ↦ congrFun eq z

/-- Translation gives periodicity of the first variation and the differential,
together with the quadratic period-kernel formula off the integer marks. -/
public theorem periodic_inputs
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v) (aS : Differentiable ℂ S)
    (seqn : ∀ z ∈ (E A U)ᶜ, S z = 2 * deriv v z * q z + v z * deriv q z)
    (tr : Translations A U) (marks : E A U = range (fun m : ℤ ↦ (m:ℂ)))
    (pv : Periodic v 1) :
    Periodic S 1 ∧ (∀ z ∈ (E A U)ᶜ, q (z+1) = q z) ∧
      ∃ B C : ℂ, ∀ z ∈ (E A U)ᶜ, q z = (d:ℂ)*periodKernel z^2 + B*periodKernel z + C := by
  have per := symmetric_one mu an t tr marks
  refine ⟨variation_period aS seqn marks pv per, per, ?_⟩
  obtain ⟨C, _, bound⟩ := limit_growth t zero_lt_one
  have growth (z : ℂ) (hz : 1 ≤ |z.im|) : ‖q z‖ ≤ C * (1+‖z‖)^3 := by
    apply bound
    rw [marks]
    rintro _ ⟨m, rfl⟩
    rw [dist_eq_norm]
    exact le_trans (by simpa using hz : 1 ≤ |(z - (m:ℂ)).im|) (Complex.abs_im_le_norm _)
  have part := principal_limit mu t td conv av (zero_mem_E A U)
  simp only [sub_zero] at part
  rw [marks] at an per ⊢
  exact periodic_model an per ⟨C, growth⟩ part

end MandelbrotArea.Periods.Stationary.Focus
