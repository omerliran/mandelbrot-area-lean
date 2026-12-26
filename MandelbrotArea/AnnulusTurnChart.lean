module

public import MandelbrotArea.AnnulusTurnBasic
import MandelbrotArea.ClosedChartFactor
import MandelbrotArea.EndStripLog

/-!
# A logarithm for a centered change of disk coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U K : Set ℂ} {g C : ℂ → ℂ}

public theorem chart_log (a : ClosedChart C K) (b : DiskMap g U)
    (m : K ⊆ U) (e : C 0 = g 0) :
    ∃ r : ℝ, 1 < r ∧ ∃ B : ℂ → ℂ, ContinuousOn B (ball 0 r) ∧
      ∀ z ∈ ball (0:ℂ) r, z * Complex.exp (B z) ∈ disk ∧
        g (z * Complex.exp (B z)) = C z := by
  have o : IsOpen U := b.bij.image_eq ▸ b.openImage _ isOpen_ball Subset.rfl
  obtain ⟨r, large, reg, inj, sub⟩ := a.grow o m
  have center : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self (zero_lt_one.trans large)
  let χ := invFunOn g disk ∘ C
  have an : AnalyticOnNhd ℂ (invFunOn g disk) U :=
    b.bij.image_eq ▸ chart_inverse isOpen_ball b.analytic b.bij.injOn
  have h : AnalyticOnNhd ℂ χ (ball 0 r) := an.comp reg sub
  have i : InjOn χ (ball 0 r) := b.bij.invOn_invFunOn.2.injOn.comp inj sub
  have zero : χ 0 = 0 := by
    rw [show χ 0 = invFunOn g disk (C 0) from rfl, e]
    exact b.bij.invOn_invFunOn.1 Charts.center_mem
  have eq (z : ℂ) : z * dslope χ 0 z = χ z := by
    simpa only [zero, sub_zero, smul_eq_mul] using sub_smul_dslope χ 0 z
  have nz : 0 ∉ dslope χ 0 '' ball 0 r := by
    rintro ⟨z, hz, t⟩
    have q := eq z
    rw [t, mul_zero] at q
    have z0 := i hz center (q.symm.trans zero.symm)
    rw [z0, dslope_same] at t
    exact i.deriv_ne_zero isOpen_ball center (h _ center) t
  have simple : IsSimplyConnected (ball (0:ℂ) r) := by
    let _ := (convex_ball (0:ℂ) r).contractibleSpace ⟨_, center⟩
    exact SimplyConnectedSpace.ofContractible _
  have d : AnalyticOnNhd ℂ (dslope χ 0) (ball 0 r) := fun z hz => (h z hz).dslope
  obtain ⟨B, c, l⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_ball d.continuousOn nz
  refine ⟨r, large, B, c, ?_⟩
  intro z hz
  rw [show Complex.exp (B z) = dslope χ 0 z from l hz, eq z]
  exact ⟨b.bij.surjOn.mapsTo_invFunOn (sub hz), b.bij.invOn_invFunOn.2 (sub hz)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
