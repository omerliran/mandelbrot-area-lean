module

public import MandelbrotArea.StationaryLocalMass
public import MandelbrotArea.StationaryFull
public import MandelbrotArea.StationaryInitialLimit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Local uniform convergence of normalized pullbacks

The final image avoids the cycle on compact sets away from the limiting
marks. Every earlier pullback is then analytic there, and its integrated
difference from the initial differential controls the local uniform error.
-/

open Set Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma prefix_local (S : Focus) {k : ℕ} {x : ℂ} (hk : k ≤ S.p)
    (away : ∀ j < S.p, S.Y S.p x ≠ S.X j) :
    AnalyticAt ℂ (fun w ↦ pull S.Q (S.Y k) w / (S.M:ℂ)) x := by
  have off : S.G k x ∉ S.Z := by
    rintro ⟨j,hj,eq⟩
    have e := congrArg S.Ψ eq
    rw [B,G,comp_apply,S.psi_back,S.psi_back] at e
    exact forward_avoids (Ψ:=S.Ψ) (w:=x) S.inv away hk j hj e.symm
  simp_rw [S.prefix_pull]
  have a := (S.G_entire k).analyticAt x
  exact (a.deriv.pow 2).mul ((S.q_local off).comp a)

/-- Pullbacks at arbitrary times through one complete return have the
same locally uniform limit as the initial normalized differential. -/
public theorem normalized_limit {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
    {q : ℂ → ℂ} (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    {k : ι → ℕ} (hk : ∀ᶠ i in (U : Filter ι), k i ≤ (A i).p) :
    TendstoLocallyUniformlyOn
      (fun i x ↦ pull (A i).Q ((A i).Y (k i)) x / ((A i).M:ℂ)) q (U : Filter ι) (E A U)ᶜ := by
  let F := fun i x ↦ pull (A i).Q ((A i).Y (k i)) x / ((A i).M:ℂ) - (A i).q x
  have h (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
      ∀ᶠ i in (U : Filter ι), AnalyticOnNhd ℂ (F i) K := by
    filter_upwards [hk,full_safe mu K c sub] with i hi safe x hx
    have d := safe.2 x hx
    have base := (A i).prefix_local (Nat.zero_le _) d
    rw [show (A i).Y 0 = (A i).Ψ by rfl] at base
    exact ((A i).prefix_local hi d).fun_sub base
  have e := local_mass (E_closed A U).isOpen_compl h (initial_limit mu an t hk)
  simpa only [F,sub_add_cancel,zero_add] using e.fun_add t

end MandelbrotArea.Periods.Stationary.Focus
