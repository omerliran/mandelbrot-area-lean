module

public import MandelbrotArea.StationaryComparison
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

/-!
# Forcing equality of continued branches by mass
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ}

namespace Inverse
variable (u : Inverse c m f g V)
include u

/-- Agreement of two local solutions at a single point is enough.
Critical values from unrelated sheets need not be excluded. -/
public theorem agree (v : Inverse c m f G V) (con : IsPreconnected V)
    (hw : w ∈ V) (e : g w = G w) : EqOn g G V := by
  refine u.ana.eqOn_of_preconnected_of_eventuallyEq v.ana con hw ?_
  obtain ⟨r,p,sub⟩ := isOpen_iff.mp u.op w hw
  have i := u.injective (j := m) le_rfl
  rw [node_last] at i
  have nz := norm_pos_iff.mpr (i.deriv_ne_zero u.op hw (u.ana _ hw))
  have cov := koebe_quarter' (u.ana.mono sub) (i.mono sub)
  have small : ball (g w) (r * ‖deriv g w‖ / 4) ∈ 𝓝 (G w) := by
    rw [← e]
    exact ball_mem_nhds _ (by positivity)
  filter_upwards [u.op.mem_nhds hw,(v.ana _ hw).continuousAt.preimage_mem_nhds small]
    with a ha l
  obtain ⟨b,hb,d⟩ := cov l
  have eq := u.inj (sub hb) ha (by rw [← u.endpt _ (sub hb),d,v.endpt _ ha])
  exact eq ▸ d

/-- A competing continuation can only land at a different inverse if its
mass fits inside the transport error plus the integrated defects. -/
public theorem forced {L : ℕ} (v : Inverse c m f G V) (eq : Invariant c z p Q)
    (con : IsPreconnected V) (k : IsCompact K) (sub : K ⊆ V)
    (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i)
    (ov : Multiplicity c m g K N) (ov' : Multiplicity c m G K L)
    (strong : error Q f g K + ((N:ℝ)+L) * (∫ x, loss Q x) < mass Q G K) :
    EqOn g G V := by
  by_contra no
  have dis (w) (hw : w ∈ K) : g w ≠ G w := fun e ↦ no (u.agree v con (sub hw) e)
  have both := u.two v eq k sub a ov ov' dis
  obtain ⟨i,d⟩ := u.integrable eq k sub a
  have t : mass Q f K ≤ mass Q g K + error Q f g K := by
    have b : IntegrableOn (fun y ↦ ‖pull Q f y - pull Q g y‖) K := (i.sub d).norm
    unfold mass error
    rw [← integral_add d.norm b]
    exact setIntegral_mono_on i.norm (d.norm.add b) k.measurableSet fun x _ ↦ by
      simpa only [Pi.add_apply] using (show ‖pull Q f x‖ ≤ ‖pull Q g x‖ +
        ‖pull Q f x - pull Q g x‖ from by linarith [norm_sub_norm_le (pull Q f x) (pull Q g x)])
  linarith only [both,strong,t]

end Inverse

end
end MandelbrotArea.Periods.Stationary
