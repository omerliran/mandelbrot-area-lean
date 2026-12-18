module

public import MandelbrotArea.InverseRadius
public import MandelbrotArea.FreeCharts
public import MandelbrotArea.KoebeGrowth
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lifting a separated complex return

An empty disk about the final critical value gives a marked analytic
inverse. On any connected set through zero whose return lies in this
disk, this one inverse undoes every step after the first.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Clear
noncomputable section


variable {c z y : ℂ} {g : ℂ → ℂ} {n q i : ℕ} {R r : ℝ} {K U V : Set ℂ}

@[expose] public def target (c : ℂ) (n : ℕ) (r : ℝ) (w : ℂ) :=
  critical n c + (r:ℂ)*w

@[expose] public def coordinate (c : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :=
  ((quad c)^[n+1] z - critical n c) / (r:ℂ)

public structure Lift (c : ℂ) (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  ana : AnalyticOnNhd ℂ g disk
  mark : g 0 = c
  solves : ∀ w ∈ disk, (quad c)^[n] (g w) = target c n r w

public theorem lift (p : 0 < r) (h : ∀ i < n, r ≤ ‖critical i c - critical n c‖) :
    ∃ g, Lift c n r g := by
  have a : AnalyticOnNhd ℂ (target c n r) disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have e : (quad c)^[n] c = target c n r 0 := by simp [target,critical_eq]
  have o (i) (l : i < n) : critical i c ∉ target c n r '' disk := by
    rintro ⟨w,v,y⟩
    have k := h i l
    rw [← y,target,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at k
    exact k.not_gt (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp v))
  obtain ⟨f,b,d,s⟩ := ReturnJet.regular_lift a o le_rfl e
  exact ⟨f,p,b,d,s⟩

namespace Lift
variable (l : Lift c n r g)
include l

public lemma injective : InjOn g disk := by
  intro x hx y hy e
  have a := (l.solves x hx).symm
  rw [e,l.solves y hy,target,target] at a
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr l.pos.ne') (add_left_cancel a)

public lemma chart : DiskMap g (g '' disk) :=
  DiskMap.of_bij l.ana ⟨mapsTo_image _ _,l.injective,surjOn_image _ _⟩

public lemma slope : dyn c n * deriv g 0 = r := by
  have h := (state c (g 0) n).2.comp 0 (l.ana _ Charts.center_mem).differentiableAt.hasDerivAt
  have t : HasDerivAt (target c n r) r 0 := by
    unfold target
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)).const_add (critical n c)
  have v := h.unique (t.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds Charts.center_mem] with w hw using l.solves _ hw))
  rw [l.mark] at v
  exact v

public lemma restore (h : quad c z ∈ g '' disk) :
    g (coordinate c n r z) = quad c z := by
  obtain ⟨w,v,e⟩ := h
  rw [coordinate,iterate_succ_apply,← e,l.solves w v,target,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr l.pos.ne')]

public theorem along (a : IsPreconnected K) (b : 0 ∈ K)
    (h : MapsTo (coordinate c n r) K disk) (hz : z ∈ K) :
    g (coordinate c n r z) = quad c z := by
  let P (y) := g (coordinate c n r y) = quad c y
  have u (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝[K] x, (P x → P y) ∧ (P y → P x) := by
    have f : Continuous (quad c) := continuous_iff_continuousAt.mpr
      fun z ↦ (quad_deriv c z).continuousAt
    by_cases e : P x
    · have v : quad c x ∈ g '' disk := ⟨_,h hx,e⟩
      have o := l.chart.openImage _ isOpen_ball Subset.rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((f.tendsto x).eventually (o.eventually_mem v))]
        with y hy using ⟨fun _ ↦ l.restore hy,fun _ ↦ e⟩
    · have j : Continuous (coordinate c n r) :=
        ((f.iterate _).sub continuous_const).div_const _
      have m := ((l.ana _ (h hx)).continuousAt.comp (j.continuousAt (x := x))).sub f.continuousAt
      have v : ∀ᶠ y in 𝓝 x, ¬ P y := (m.eventually_ne (sub_ne_zero.mpr e)).mono
        fun _ hy ↦ sub_ne_zero.mp hy
      filter_upwards [mem_nhdsWithin_of_mem_nhds v] with y hy using
        ⟨fun t ↦ (e t).elim,fun t ↦ (hy t).elim⟩
  refine a.induction₂' (fun x y ↦ P x → P y) u
    (fun _ _ _ _ _ _ t v ↦ v ∘ t) b hz ?_
  exact l.restore (by simpa [quad] using (show c ∈ g '' disk from ⟨_,Charts.center_mem,l.mark⟩))

end Lift

end
end MandelbrotArea.Periods.Renorm.Clear
