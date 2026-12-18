module

public import MandelbrotArea.PowerExpansion
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A sector of simultaneous attraction on the local sheets

An analytic family B with B(u) = 1 + u^d L(u) and L(0) nonzero
enters the unit disk along a ray. Rotate by any d-th root of unity.
Both rays are attracting, so a shared parameter forces identical
multipliers. Analytic uniqueness propagates that identity.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {d : ℕ} {B L Y : ℂ → ℂ} {ξ ω c : ℂ} {n : ℕ}

public lemma convex_step {w : ℂ} {t : ℝ} (h : ‖1+w‖ < 1) (p : 0 < t) (l : t < 1) :
    ‖1+(t:ℂ)*w‖ < 1 := by
  have e : 1+(t:ℂ)*w = ↑(1-t)+(t:ℂ)*(1+w) := by push_cast; ring
  rw [e]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg (sub_nonneg.mpr l.le)]
  nlinarith

@[expose] public def ray (ξ : ℂ) (t : ℝ) := (t:ℂ)*ξ

public lemma ray_limit (ξ : ℂ) : Tendsto (ray ξ) (𝓝[>] 0) (𝓝 0) := by
  have t : ContinuousAt (ray ξ) 0 := Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  exact (show ray ξ 0 = 0 by simp [ray]) ▸ t.continuousWithinAt

public lemma ray_ne (v : ξ ≠ 0) : Tendsto (ray ξ) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨ray_limit _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne') v

public structure OnCycle (c : ℂ) (n d : ℕ) (Y B : ℂ → ℂ) : Prop where
  along : ∀ᶠ u in 𝓝 (0:ℂ), point (c+u^d) (Y u) (n + 1) = Y u ∧
      mulAt (c+u^d) (Y u) (n+1) = B u

public theorem OnCycle.attracts (h : OnCycle c n d Y B) :
    ∀ᶠ u in 𝓝 (0:ℂ), ‖B u‖ < 1 → Attracts (c+u^d) (Y u) (n+1) := by
  filter_upwards [h.along] with u hu l
  exact ⟨Nat.succ_pos _,hu.1,_,(state _ _ _).2,by rw [← hu.2] at l; exact l⟩

namespace Expansion
variable (h : Expansion d B L)
include h

public lemma base : B 0 = 1 := by
  simpa [zero_pow h.pos.ne'] using h.form.self_of_nhds

public lemma direction : ∃ ξ : ℂ, ξ ≠ 0 ∧ ξ^d * L 0 = -1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1/L 0) h.pos
  have e : z^d * L 0 = -1 := by rw [hz,div_mul_cancel₀ _ h.nz]
  exact ⟨z,fun l ↦ by simp [l,zero_pow h.pos.ne'] at e,e⟩

public theorem enters (e : ξ^d * L 0 = -1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖B (ray ξ t)‖ < 1 := by
  have v : ContinuousAt (fun z ↦ ‖1+ξ^d * L z‖) 0 :=
    (continuousAt_const.add (continuousAt_const.mul h.ct)).norm
  have t := v.eventually (gt_mem_nhds (show ‖1+ξ^d * L 0‖ < 1 by simp [e]))
  have r := ray_limit ξ
  filter_upwards [r.eventually h.form,r.eventually t,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx h1 x0 x1
  have p : 0 < x := x0
  have y := convex_step (show ‖1+ξ^d * L (ray ξ x)‖ < 1 from h1)
    (pow_pos p d) (pow_lt_one₀ p.le (show x < 1 from x1) h.pos.ne')
  rw [Complex.ofReal_pow,← mul_assoc,← mul_pow] at y
  rw [hx]
  exact y

public theorem rotation (v : OnCycle c n d Y B) (l : ω^d = 1) :
    ∀ᶠ u in 𝓝 0, B (ω*u) = B u := by
  obtain ⟨ξ,ne,e⟩ := h.direction
  have an : AnalyticAt ℂ (fun u ↦ B (ω*u)) 0 :=
    h.an.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  apply (an.frequently_eq_iff_eventually_eq h.an).mp
  apply (ray_ne ne).frequently
  apply Eventually.frequently
  have u : (ω*ξ)^d * L 0 = -1 := by rw [mul_pow,l,one_mul,e]
  have r := ray_limit ξ
  have s := ray_limit (ω*ξ)
  filter_upwards [r.eventually v.attracts,s.eventually v.attracts,r.eventually v.along,
    s.eventually v.along,h.enters e,h.enters u] with t a b w x at1 at2
  specialize a at1
  specialize b at2
  have f : ray (ω*ξ) t = ω * ray ξ t := by unfold ray; ring
  have g : ray (ω*ξ) t ^ d = ray ξ t ^ d := by rw [f,mul_pow,l,one_mul]
  rw [g] at b x
  change B (ω * ray ξ t) = B (ray ξ t)
  rw [← f,← x.2,← w.2]
  exact same_multiplier b a

end Expansion

end NeutralCycle

end
end MandelbrotArea.Periods
