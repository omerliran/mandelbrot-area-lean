module

public import MandelbrotArea.SatelliteSource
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
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
Attracting cycles born at every primitive angle

The quotient cuts out a smooth curve. The neutral multiplier
varies along this curve, so it has modulus less than one arbitrarily
nearby. No lower-period cycles can account for those points.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c p : ℂ} {m k : ℕ} {f : ℂ → ℂ × ℂ}

private lemma changes {T : ℂ → ℂ × ℂ} {z : ℂ} {g : ℂ × ℂ → ℂ}
    (h : ∀ᶠ u in 𝓝 z, g (T u) = u) : ¬ ∀ᶠ u in 𝓝 z, T u = T z := by
  intro e
  obtain ⟨y,hy,w,l⟩ := ((show ∀ᶠ y in 𝓝[≠] z, y ≠ z from self_mem_nhdsWithin).and
    ((e.and h).filter_mono nhdsWithin_le_nhds)).exists
  exact hy (l.symm.trans ((congrArg g w).trans h.self_of_nhds))

private lemma moving_quotient {T : ℂ → ℂ × ℂ} {z : ℂ} (h : 0 < m*k)
    (t : AnalyticAt ℂ T z) (e : ¬ ∀ᶠ u in 𝓝 z, T u = T z)
    (l : ∀ᶠ u in 𝓝 z, quotient m k (T u) = 0) : Moving (m*k) T z := by
  refine ⟨h,t,e,?_⟩
  filter_upwards [l] with u v
  have y := factor m k (T u).1 (T u).2
  rw [Prod.mk.eta,v,mul_zero] at y
  exact sub_eq_zero.mp y

namespace Source
variable (h : Source c p m k f)
include h

public theorem curve : ∃ (z : ℂ) (T : ℂ → ℂ × ℂ), T z = (c,p) ∧
    Moving (m*k) T z ∧ ∀ᶠ u in 𝓝 z, quotient m k (T u) = 0 := by
  have a := an_quotient m k (c,p)
  have t := Nat.mul_pos h.positive (zero_lt_one.trans h.many)
  rcases h.regular with d|d
  · obtain ⟨G,g,e,_,s⟩ := chart_mark a h.root d
    refine ⟨p,fun u ↦ (G u,u),Prod.ext e rfl,?_,s⟩
    exact moving_quotient t (g.prod analyticAt_id) (changes (g:=Prod.snd)
      (Eventually.of_forall fun _ ↦ rfl)) s
  · obtain ⟨T,g,e,_,s⟩ := chart_parameter a h.root d
    have l := s.mono fun _ u ↦ (Prod.mk.inj u).1
    exact ⟨c,T,e,moving_quotient t g (changes (g:=Prod.fst)
      (s.mono fun _ u ↦ (Prod.mk.inj u).2)) l,l⟩

public lemma shorter {i : ℕ} (a : 0 < i) (d : i < m*k) :
    ∀ᶠ x in 𝓝 (c,p), quotient m k x = 0 → ‖weight (m*k) x‖ < 1 → move i x ≠ x.2 := by
  by_cases z : point c p i = p
  · have s : IsPeriodicPt (quad c) m p := h.exact.1
    have l : minimalPeriod (quad c) p = m :=
      le_antisymm (s.minimalPeriod_le h.positive) (le_of_not_gt
        (fun t ↦ h.exact.2 _ (s.minimalPeriod_pos h.positive) t (isPeriodicPt_minimalPeriod _ _)))
    obtain ⟨j,rfl⟩ : m ∣ i := l ▸ (show IsPeriodicPt (quad c) i p from z).minimalPeriod_dvd
    have w : quotient m j (c,p) ≠ 0 := by
      intro v
      rw [at_short h.exact.1] at v
      have r := geom_sum_mul (mulAt c p m) j
      rw [v,zero_mul] at r
      exact h.primitive.pow_ne_one_of_pos_of_lt (right_ne_zero_of_mul a.ne')
        (Nat.lt_of_mul_lt_mul_left d) (sub_eq_zero.mp r.symm)
    filter_upwards [(an_quotient m j (c,p)).continuousAt.eventually
      (eventually_ne_nhds w)] with x u e y eq
    have t := factor m j x.1 x.2
    rw [Prod.mk.eta,show point x.1 x.2 (m*j) = x.2 from eq,sub_self] at t
    have f0 := sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right u)
    change quotient m k (x.1,x.2) = 0 at e
    rw [at_short f0] at e
    have v := geom_sum_mul (mulAt x.1 x.2 m) k
    rw [e,zero_mul] at v
    rw [weight,weight_pow f0,sub_eq_zero.mp v.symm,norm_one] at y
    exact lt_irrefl _ y
  · have t : move i (c,p) ≠ (c,p).2 := z
    filter_upwards [((an_move i _).continuousAt.sub continuousAt_snd).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr t))] with x e _ _
    exact sub_ne_zero.mp e

public theorem birth :
    ∃ᶠ x in 𝓝 (c,p), ExactMark x.1 x.2 (m*k) ∧ ‖weight (m*k) x‖ < 1 := by
  obtain ⟨z,T,w,l,y⟩ := h.curve
  have d := l.frequent (by rw [w]; exact h.inside)
    (by rw [w,weight,h.weight_at,norm_one])
  have v : ∀ᶠ x in 𝓝 (c,p), ∀ i ∈ Finset.Ioo 0 (m*k),
      quotient m k x = 0 → ‖weight (m*k) x‖ < 1 → move i x ≠ x.2 :=
    (eventually_all_finset _).mpr fun _ h' ↦
      h.shorter (Finset.mem_Ioo.mp h').1 (Finset.mem_Ioo.mp h').2
  have j : Tendsto T (𝓝 z) (𝓝 (c,p)) := w ▸ l.analytic.continuousAt
  apply j.frequently
  refine (d.and_eventually (y.and (l.period.and (j.eventually v)))).mono ?_
  exact fun _ ⟨a,b,r,s⟩ ↦ ⟨⟨r,fun i hi hi' ↦ s i (Finset.mem_Ioo.mpr ⟨hi,hi'⟩) b a⟩,a⟩

end Source

end NeutralCycle

end
end MandelbrotArea.Periods
