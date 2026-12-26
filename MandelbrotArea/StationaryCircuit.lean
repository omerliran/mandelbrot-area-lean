module

public import MandelbrotArea.StationaryChart
public import MandelbrotArea.StationaryLift
public import MandelbrotArea.StationaryFill
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.UnitInterval

/-!
# Continuing an inverse up a stem and around a circle

If the circle lift closes, its analytic filling agrees with the prescribed
initial lift. Otherwise the second lift down the stem must finish at a
different preimage by uniqueness along the stem.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

local notation "I" => Icc (0:ℝ) 1

/-- A continuous lift in the original plane of a path in chart coordinates. -/
@[expose] public def Along (c : ℂ) (m : ℕ) (a : ℂ) (r : ℝ) (γ x : ℝ → ℂ) :=
  ContinuousOn x I ∧ ∀ t ∈ I, point c (x t) m = chart a r (γ t)

variable {c a w : ℂ} {m : ℕ} {R r : ℝ} {γ σ x : ℝ → ℂ}

private lemma forward_lift (g : ContinuousOn γ I)
    (avoid : ∀ i < m, critical i c ∉ (chart a r ∘ γ) '' I)
    (e : point c w m = chart a r (γ 0)) :
    ∃ x, Along c m a r γ x ∧ x 0 = w := by
  have u : Continuous (chart a r) :=
    continuous_iff_continuousAt.mpr fun z ↦ (chart_analytic a r z).continuousAt
  obtain ⟨x,d,h,k⟩ := interval_lift (u.comp_continuousOn g) avoid e
  exact ⟨x,⟨d,k⟩,h⟩

private lemma backward_lift (g : ContinuousOn γ I)
    (avoid : ∀ i < m, critical i c ∉ (chart a r ∘ γ) '' I)
    (e : point c w m = chart a r (γ 1)) :
    ∃ x, Along c m a r γ x ∧ x 1 = w := by
  let rev (t : ℝ) := 1-t
  have u : ContinuousOn rev I := (continuous_const.sub continuous_id).continuousOn
  have h : MapsTo rev I I := fun _ ht ↦ Icc.mem_iff_one_sub_mem.mp ht
  have o (i) (hi : i < m) : critical i c ∉ (chart a r ∘ (γ ∘ rev)) '' I := by
    rintro ⟨t,ht,k⟩
    exact avoid i hi ⟨rev t,h ht,k⟩
  obtain ⟨z,⟨d,k⟩,b⟩ := forward_lift (g.comp u h) o
    (w := w) (by simpa only [comp_apply,rev,sub_zero] using e)
  refine ⟨z ∘ rev,⟨d.comp u h,fun t ht ↦ ?_⟩,?_⟩
  · simpa only [comp_apply,rev,sub_sub_cancel] using k (rev t) (h ht)
  · simpa only [comp_apply,rev,sub_self] using b

private lemma Along.regular (d : Along c m a r γ x) (b : 0 < r)
    (avoid : ∀ i < m, critical i c ∉ (chart a r ∘ γ) '' I) :
    ∀ t ∈ I, deriv (coord a r ∘ (quad c)^[m]) (x t) ≠ 0 := by
  intro t ht
  have ne : deriv ((quad c)^[m]) (x t) ≠ 0 := lift_regular fun i hi e ↦
    avoid i hi ⟨t,ht,(d.2 t ht).symm.trans e.symm⟩
  have k := (Renorm.iterate_entire c m (x t) (mem_univ _)).differentiableAt.hasDerivAt
  rw [((coord_deriv a r _).comp _ k).deriv]
  exact mul_ne_zero (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr b.ne')) ne

/-- An inverse continuing around a regular circle either extends over the
disk or returns along the stem to a different initial value. Both stem
lifts in the second case use the original orientation of the parameter. -/
public theorem circuit (p : 0 < R) (b : 0 < r)
    (g : ContinuousOn γ I) (s : ContinuousOn σ I)
    (inside : MapsTo γ (Ico 0 1) (ball 0 R)) (join : γ 1 = σ 0) (close : σ 1 = σ 0)
    (circle : BijOn σ (Ico 0 1) (sphere 0 R))
    (stem_clear : ∀ i < m, critical i c ∉ (chart a r ∘ γ) '' I)
    (circle_clear : ∀ i < m, critical i c ∉ (chart a r ∘ σ) '' I)
    (start : point c w m = chart a r (γ 0)) :
    (∃ g, Inverse c m (chart a r) g (ball 0 R) ∧ g (γ 0) = w) ∨
      ∃ x y z : ℝ → ℂ, Along c m a r γ x ∧ Along c m a r σ y ∧ Along c m a r γ z ∧
        x 0 = w ∧ y 0 = x 1 ∧ z 1 = y 1 ∧ z 0 ≠ w := by
  have last : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨x,hx,x₀⟩ := forward_lift g stem_clear start
  obtain ⟨y,hy,y₀⟩ := forward_lift s circle_clear (w := x 1) (by rw [hx.2 _ last,join])
  by_cases closed : y 1 = y 0
  · left
    let J := coord a r ∘ (quad c)^[m]
    have d : Differentiable ℂ J := fun v ↦ (coord_analytic a r _).differentiableAt.comp v
      (Renorm.iterate_entire c m v (mem_univ _)).differentiableAt
    have solve {δ u} (h : Along c m a r δ u) (t) (ht : t ∈ I) : J (u t) = δ t := by
      change coord a r (point c (u t) m) = δ t
      rw [h.2 t ht,coord_chart _ _ b]
    obtain ⟨G,ana,inv,same⟩ := fill_track p d g hx.1 s hy.1 inside join close circle
      y₀.symm closed (solve hx) (solve hy) (hy.regular b circle_clear)
    refine ⟨G,⟨isOpen_ball,(chart_injective a b).injOn,ana,?_⟩,
      (same (left_mem_Ico.mpr zero_lt_one)).trans x₀⟩
    intro v hv
    exact coord_injective a b ((inv hv).trans (coord_chart a v b).symm)
  · right
    obtain ⟨z,hz,z₁⟩ := backward_lift g stem_clear (w := y 1)
      (by rw [hy.2 _ last,join,close])
    refine ⟨x,y,z,hx,hy,hz,x₀,y₀,z₁,fun eq ↦ closed ?_⟩
    have same := interval_unique stem_clear hz.1 hx.1 hz.2 hx.2
      (left_mem_Icc.mpr zero_le_one) (eq.trans x₀.symm)
    exact z₁.symm.trans ((same last).trans y₀.symm)

end
end MandelbrotArea.Periods.Stationary
