module

public import MandelbrotArea.StationaryMarks
public import MandelbrotArea.StationaryTravel
public import MandelbrotArea.StationaryTestLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Equivariance and unit slopes of the limiting displacement

The finite change of scale transports the displacement along every
prefix. Taking limits along a returning label gives equivariance.
At moving marks, both the value and the derivative pass to the limit.
-/

open Set Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

public lemma v_G (S : Focus) {k : ℕ} (hk : k ≤ S.p) (x : ℂ) :
    S.v (S.G k x) = S.d k * S.U k x := by
  rw [v,G,comp_apply,S.psi_back,U,D,← div_div,mul_div_cancel₀ _ (S.d_ne hk)]

public lemma v_at_mark (S : Focus) {x : ℂ} (m : x ∈ S.Z) :
    S.v x = 0 ∧ deriv S.v x = 1 := by
  obtain ⟨j,_,rfl⟩ := m
  have mark : S.Ψ (S.B j) = S.X j := S.psi_back _
  have d : HasDerivAt S.Ψ S.ℓ (S.B j) := by
    have h := ((hasDerivAt_id' (S.B j)).const_mul S.ℓ).const_add (S.X S.h)
    rw [mul_one] at h
    exact h
  constructor
  · rw [v,mark,Sample.V_mark,zero_div]
  · have t := (((S.V_entire _).hasDerivAt.comp _ d).div_const S.ℓ).deriv
    rw [mark,Sample.deriv_V_mark,one_mul,div_self S.scale_ne] at t
    exact t

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {v : ℂ → ℂ}

/-- The limiting displacement transforms as a vector under a returning
affine map, including at its fixed point. -/
public theorem equivariant {k : ι → ℕ} {a b : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (an : Differentiable ℂ v) (t : Track A (U : Filter ι) k a b) (x : ℂ) :
    v (a+b*x) = b*v x := by
  have tx : Tendsto (fun i ↦ (A i).G (k i) x) (U : Filter ι) (𝓝[univ] (a+b*x)) := by
    rw [nhdsWithin_univ]
    exact (t.travel mu (tendsto_const_nhds (x := x))).1
  have left := conv.tendsto_comp (an.continuous.continuousOn _ (mem_univ _)) (mem_univ _) tx
  have right := t.slope.mul ((U_limit mu conv an t.lt).1.tendsto_at (mem_univ x))
  exact tendsto_nhds_unique_of_eventuallyEq left right
    (t.lt.mono fun i hi ↦ (A i).v_G hi.le x)

/-- Every limiting mark is a zero with unit derivative. -/
public theorem v_marks
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (an : Differentiable ℂ v) {x : ℂ} (m : x ∈ E A U) :
    v x = 0 ∧ deriv v x = 1 := by
  obtain ⟨z,hz,t⟩ := m
  have tx : Tendsto z (U : Filter ι) (𝓝[univ] x) := by rwa [nhdsWithin_univ]
  have d := conv.deriv (Eventually.of_forall fun i ↦ (A i).v_entire.differentiableOn)
    isOpen_univ
  have val := conv.tendsto_comp (an.continuous.continuousOn _ (mem_univ _)) (mem_univ _) tx
  have der := d.tendsto_comp (an.deriv.continuous.continuousOn _ (mem_univ _)) (mem_univ _) tx
  exact ⟨tendsto_nhds_unique_of_eventuallyEq val tendsto_const_nhds
      (hz.mono fun i hi ↦ ((A i).v_at_mark hi).1),
    tendsto_nhds_unique_of_eventuallyEq der tendsto_const_nhds
      (hz.mono fun i hi ↦ ((A i).v_at_mark hi).2)⟩

end MandelbrotArea.Periods.Stationary.Focus
