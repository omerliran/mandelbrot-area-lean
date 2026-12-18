module

public import MandelbrotArea.HyperbolicTime
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A change of origin along a radial path
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def moved (f : ℂ → ℂ) (u : ℂ) (s : ℝ) :=
  fun z : ℂ ↦ f (mobius (flow u s) (-(u*z)))

public lemma moved_zero : moved f u s 0 = f (flow u s) := by simp [moved]

public lemma moved_clock (e : ‖u‖ = 1) (a : 1 ≤ s) (b : 1 ≤ t) :
    moved f u s (clock t) = f (flow u (s*t)) := by rw [moved,shift_flow e a b]

public lemma spun (e : ‖u‖ = 1) :
    MapsTo (fun z ↦ -(u*z)) (ball 0 1) (ball (0:ℂ) 1) :=
  fun _ h ↦ mem_ball_zero_iff.mpr (by rw [norm_neg,norm_mul,e,one_mul]; exact mem_ball_zero_iff.mp h)

public lemma moved_omit (m : p ∉ f '' ball 0 1) (e : ‖u‖ = 1) (a : 1 ≤ s) :
    p ∉ moved f u s '' ball 0 1 := by
  rintro ⟨z,b,d⟩
  exact m ⟨_,mapsTo_mobius (flow_inside e a) (spun e b),d⟩

public lemma Sheet.motion (h : Sheet f) (e : ‖u‖ = 1) (a : 1 ≤ s) :
    Sheet (moved f u s) := by
  have d := h.shifted (flow_inside e a)
  refine ⟨?_,d.inj.comp ?_ (spun e)⟩
  · have v : AnalyticOnNhd ℂ (fun z ↦ -(u*z)) (ball 0 1) :=
      fun _ _ ↦ (analyticAt_const.mul analyticAt_id).neg
    exact fun z b ↦ (d.ana _ (spun e b)).comp (f:=fun z ↦ -(u*z)) (v _ b)
  intro z _ w _ h
  exact mul_left_cancel₀ (norm_pos_iff.mp (by linarith : 0 < ‖u‖)) (neg_injective h)

public lemma Sheet.forward (h : Sheet f) (m : p ∉ f '' ball 0 1) (e : ‖u‖ = 1)
    (a : 1 ≤ s) (b : 1 ≤ t) :
    dist (f (flow u (s*t))) p ≤ t^2 * dist (f (flow u s)) p := by
  have d : ‖(clock t:ℂ)‖ = clock t := by
    rw [Complex.norm_real,Real.norm_of_nonneg (clock_bounds b).1]
  have v := (h.motion e a).outside (moved_omit m e a)
    (d.trans_lt (clock_bounds b).2)
  rwa [moved_clock e a b,moved_zero,d,clock_stretch b] at v

@[expose] public def load (f : ℂ → ℂ) (u p : ℂ) (s : ℝ) :=
  dist (f (flow u s)) p / s^2

public lemma load_zero : load f u p 1 = dist (f 0) p := by simp [load,flow_one]

public lemma load_nn : 0 ≤ load f u p s := by unfold load; positivity

public lemma Sheet.falling (h : Sheet f) (m : p ∉ f '' ball 0 1) (e : ‖u‖ = 1)
    (a : 1 ≤ s) (b : s ≤ t) : load f u p t ≤ load f u p s := by
  have r : 0 < s := by linarith
  have q : 0 < t := by linarith
  have v := h.forward m e a ((one_le_div r).mpr b)
  rw [mul_div_cancel₀ _ r.ne',div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at v
  unfold load
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

@[expose] public def atMark (f : ℂ → ℂ) (p : ℂ) : ℂ → ℂ :=
  fun z ↦ (f z-p)/(f 0-p)

public lemma Sheet.normalize (h : Sheet f) (m : p ∉ f '' ball 0 1) :
    Slit (atMark f p) := by
  have ne := sub_ne_zero.mpr (Sheet.no_point m (z:=0) (by simp))
  refine ⟨⟨fun z t ↦ ((h.ana z t).fun_sub analyticAt_const).div_const,?_⟩,div_self ne,?_⟩
  · intro x a y b d
    exact h.inj a b (sub_left_injective ((div_left_inj' ne).mp d))
  rintro ⟨x,b,t⟩
  exact div_ne_zero (sub_ne_zero.mpr (fun u ↦ m ⟨x,b,u⟩)) ne t

public lemma avoid_mark (m : p ∉ f '' ball 0 1) (v : q ∉ f '' ball 0 1) :
    (q-p)/(f 0-p) ∉ atMark f p '' ball 0 1 := by
  have ne := sub_ne_zero.mpr (Sheet.no_point m (z:=0) (by simp))
  rintro ⟨x,b,d⟩
  exact v ⟨x,b,sub_left_injective ((div_left_inj' ne).mp d)⟩

end
end MandelbrotArea.Univalent
