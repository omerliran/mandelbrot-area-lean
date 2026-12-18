module

public import MandelbrotArea.SatelliteChart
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

/-!
# Analytic parameter continuation at every multiplier angle

Use full-period transversality or the satellite chart according to
the exact period at a limit of marked inverse images. The parameter
map continues even where the marked point need not.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p b : ℂ} {m k : ℕ} {F : ℂ → ℂ}

public theorem Drop.at_root (h : Drop a c p m k) :
    ∃ F, AtRoot a c p F ∧ deriv F 1 ≠ 0 := by
  obtain ⟨G,u⟩ := h.parametrizes
  obtain ⟨d,φ,Y,s⟩ := coordinate u.analytic u.base u.varies
  obtain ⟨F,w,e⟩ := u.inverse s
  exact ⟨F,w,left_ne_zero_of_mul (e.symm ▸ one_ne_zero)⟩

public theorem AtRoot.extend (h : AtRoot a c p F)
    (v : (c,p) ∈ closure (graph (inverseBranch a))) (e : mulAt c p (index a+1) = 1) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ AnalyticOnNhd ℂ F (ball 1 r) ∧
      EqOn F (inverseBranch a).g (ball 1 r ∩ ball 0 1) ∧
      ∀ z ∈ ball (1:ℂ) r, ∃ y : ℂ, cycleSystem (index a) (F z,y) = (0,z) := by
  let B := inverseBranch a
  obtain ⟨s,p0,t⟩ := Metric.eventually_nhds_iff.mp
    (h.analytic.eventually_analyticAt.and h.right)
  let r := min s 1
  have pos := lt_min p0 zero_lt_one
  have an : AnalyticOnNhd ℂ F (ball 1 r) :=
    fun _ hz ↦ (t ((mem_ball.mp hz).trans_le (min_le_left _ _))).1
  refine ⟨r,pos,min_le_right _ _,an,?_,
    fun _ hz ↦ (t ((mem_ball.mp hz).trans_le (min_le_left _ _))).2⟩
  have u := (an_weight (index a+1) (c,p)).continuousAt
  have y : ∀ᶠ x in 𝓝 (c,p), weight (index a+1) x ∈ ball 1 r :=
    u.eventually (show ball (1:ℂ) r ∈ 𝓝 (weight (index a+1) (c,p)) by
      rw [show weight (index a+1) (c,p) = 1 from e]; exact ball_mem_nhds _ pos)
  obtain ⟨_,⟨z,hz,rfl⟩,eq,hz'⟩ := ((mem_closure_iff_frequently.mp v).and_eventually
    (h.left.eventually_nhds.and y)).exists
  have j (w) (hw : w ∈ ball (0:ℂ) 1) : weight (index a+1) (lift B w) = w :=
    (B.multiplier hw).2
  have z0 : z ∈ ball (1:ℂ) r := by rw [← j z hz]; exact hz'
  apply (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (B.analytic.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    (show z ∈ _ from ⟨z0,hz⟩)
  have l : ContinuousAt (lift B) z :=
    (B.analytic z hz).continuousAt.prodMk (B.cycle z hz).continuousAt
  filter_upwards [isOpen_ball.eventually_mem hz,l.eventually eq] with w hw k
  exact (congrArg F (j w hw).symm).trans (k (mem_image_of_mem _ hw))

public theorem split_period (v : (c,p) ∈ closure (graph (inverseBranch a)))
    (f : point c p (index a + 1) = p) :
    ExactMark c p (index a+1) ∨ ∃ m k, Drop a c p m k := by
  let q := index a + 1
  let m := minimalPeriod (quad c) p
  have z : IsPeriodicPt (quad c) q p := f
  have h : 0 < m := z.minimalPeriod_pos (Nat.succ_pos _)
  have early : ExactMark c p m := by
    refine ⟨isPeriodicPt_minimalPeriod _ _,fun i hi l e ↦ ?_⟩
    have j : IsPeriodicPt (quad c) i p := e
    exact l.not_ge (j.minimalPeriod_le hi)
  rcases (z.minimalPeriod_le (Nat.succ_pos _)).eq_or_lt with e|l
  · left
    change ExactMark c p q
    rw [← show m = q from e]
    exact early
  · obtain ⟨k,hk⟩ := z.minimalPeriod_dvd
    exact Or.inr ⟨m,k,v,h,l,hk,early⟩

public theorem root_angle (U : ↑components) : ∃ r F, Arc U 1 r F := by
  let a := central U
  let B := inverseBranch a
  obtain ⟨⟨c,p⟩,v,s⟩ := exists_boundary B (norm_one (α:=ℂ))
  have z := s
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at z
  have f : point c p (index a+1) = p := (state _ _ _).1.symm.trans z.1
  have t : mulAt c p (index a+1) = 1 := z.2
  have l : index a = period U-1 := by rw [index,show componentOf a = U from central_spec _]
  rcases split_period v f with h|⟨m,k,d⟩
  · have o : Orbit c p (index a+1) :=
      ⟨((compact B).2 v).1,Nat.succ_pos _,f,by rw [t,norm_one]⟩
    obtain ⟨r,pos,q,g,j,_,w,e⟩ := extend B v s (o.parabolic_regular t h.2)
    refine ⟨r,fun z ↦ (g z).1,norm_one,pos,q,fun _ hz ↦ analyticAt_fst.comp (j _ hz),
      fun _ hz ↦ congrArg Prod.fst (e hz),fun z hz ↦ ⟨(g z).2,?_⟩⟩
    rw [← l]
    exact w z hz
  · obtain ⟨F,h,_⟩ := d.at_root
    obtain ⟨r,pos,q,g,j,w⟩ := h.extend v t
    refine ⟨r,F,norm_one,pos,q,g,j,?_⟩
    rw [← l]
    exact w

public theorem every_angle (U : ↑components) (h : ‖b‖ = 1) :
    ∃ r F, Arc U b r F := by
  by_cases l : b = 1
  · subst b
    exact root_angle U
  exact angle U h l

end NeutralCycle

end
end MandelbrotArea.Periods
