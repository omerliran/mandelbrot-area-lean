module

public import MandelbrotArea.DyadicTouch
public import MandelbrotArea.Satellite
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Satellite period doubling in the quadratic family

All translates of the little filled Julia sets have the required
disjointness or single-point intersection. The repelling meeting
orbit has the exact half period. Together with the parameter estimates
this gives coverage at the unique parameter with the signed itinerary.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

namespace Itinerary

variable {t : ℝ} (v : Itinerary t)
include v

public lemma no_early (j : ℕ) :
    ∀ i : ℕ, 0 < i → i < 2^j → ∀ x ∈ little t j, (quad (-(t:ℂ)))^[i] x ∉ little t (j+1) := by
  induction j with
  | zero => intro i p l; simp at l; omega
  | succ j ih =>
    intro i p l x hx m
    rw [pow_succ] at l
    rcases lt_trichotomy i (2^j) with k|rfl|k
    · exact ih i p k x (v.nest_little j hx) (v.nest_little _ m)
    · obtain ⟨z,hz⟩ := v.meeting j
      have y : halfReturn t j x ∈ overlap t j := ⟨v.nest_little _ m,x,hx,rfl⟩
      rw [v.overlap_eq hz,mem_singleton_iff] at y
      exact hz.outer (y ▸ little_source m : z ∈ source t (j+2))
    · rw [← Nat.sub_add_cancel k.le,iterate_add_apply] at m
      exact ih (i-2^j) (by omega) (by omega) _ (little_maps _ _ (v.nest_little j hx))
        (v.nest_little _ m)

public lemma meeting_period {j : ℕ} {z : ℂ} (hz : Meeting t j z) :
    minimalPeriod (quad (-(t:ℂ))) z = 2^j := by
  have h : IsPeriodicPt (quad (-(t:ℂ))) (2^j) z := hz.fixed
  have p : (0:ℕ) < 2^j := by positivity
  have a := h.minimalPeriod_pos p
  apply (Nat.le_of_dvd p h.minimalPeriod_dvd).eq_of_not_lt
  intro l
  apply v.no_early j _ a l z (v.nest_little j hz.shared.1)
  rw [(isPeriodicPt_minimalPeriod _ _).eq]
  exact hz.shared.1

private lemma central {j : ℕ} {z : ℂ} (hz : Meeting t j z)
    (i : ℕ) (p : 0 < i) (l : i < 2*2^j) (x : ℂ) (hx : x ∈ little t (j+1))
    (m : (quad (-(t:ℂ)))^[i] x ∈ little t (j+1)) :
    i = 2^j ∧ (quad (-(t:ℂ)))^[i] x = z := by
  rcases lt_trichotomy i (2^j) with k|rfl|k
  · exact (v.no_early j i p k x (v.nest_little j hx) m).elim
  · exact ⟨rfl,v.overlap_unique j ⟨m,x,hx,rfl⟩ hz.shared⟩
  · rw [← Nat.sub_add_cancel k.le,iterate_add_apply] at m
    exact (v.no_early j (i-2^j) (by omega) (by omega) _ (little_maps _ _ (v.nest_little j hx)) m).elim

public theorem satellite (j : ℕ) : DoubleSatellite (-(t:ℂ)) (2^j)
    (source t (j+1)) (ball 0 (targetRadius t (j+1))) := by
  have b : 2 * 2^j = (2:ℕ)^(j+1) := by rw [pow_succ,mul_comm]
  have r := v.restriction (j+1)
  have c := v.critical_little (j+1)
  have k := r.connected (continuous_iff_continuousAt.mpr fun x ↦
    (iterate_entire _ _ x (mem_univ _)).continuousAt) (iterate_open _ _) c
  have s : QuadraticLike ((quad (-(t:ℂ)))^[2*2^j]) (source t (j+1))
      (ball 0 (targetRadius t (j+1))) := by rwa [b]
  obtain ⟨z,hz⟩ := v.meeting j
  refine ⟨by positivity,s,by rw [b]; exact c,s.compact,by rw [b]; exact k,
    z,v.meeting_period hz,hz.repels,?_⟩
  have w := orbit_meet s (by positivity) (K := little t (j+1)) little_source
    (by rw [b]; exact little_maps _ _) hz.shared.1 hz.fixed (v.central hz)
  simpa only [b,little] using w

public theorem satellites : SatelliteDoublings (-(t:ℂ)) := by
  refine ⟨1,fun j ↦ source t (j+1),fun j ↦ ball 0 (targetRadius t (j+1)),one_pos,?_,?_⟩
  · intro j; rw [one_mul]; exact v.satellite j
  · intro j
    rw [one_mul,one_mul,← pow_succ',← pow_succ']
    exact v.nest_little (j+1)

end Itinerary

public theorem dyadic_satellite_coverage :
    ∃! t, Itinerary t ∧ SatelliteDoublings (-(t:ℂ)) ∧ (-(t:ℂ)) ∈ exceptional ∧
      Ample (-(t:ℂ)) := by
  obtain ⟨t,v⟩ := exists_itinerary
  exact ⟨t,⟨v,v.satellites,v.coverage⟩,fun _ h ↦ h.1.unique v⟩

end
end MandelbrotArea.Periods.Doubling
