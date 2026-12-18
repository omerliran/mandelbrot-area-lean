module

public import MandelbrotArea.ReturnRotation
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
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# The local degree equals the period ratio

Every short return rotates the markings by a d-th root of unity.
Conversely every such root is realized by a return, since the
rotated and original markings belong to the same attracting orbit
on a ray. The rotation scalar is the multiplier of the return.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p ω : ℂ} {m k d i : ℕ} {G φ Y : ℂ → ℂ}

public lemma Drop.period_dvd (h : Drop a c p m k) (f : point c p i = p) : m ∣ i := by
  have e : IsPeriodicPt (quad c) m p := h.exact.1
  have r : IsPeriodicPt (quad c) i p := f
  have l : minimalPeriod (quad c) p = m :=
    le_antisymm (e.minimalPeriod_le h.positive) (le_of_not_gt
      (fun t ↦ h.exact.2 _ (e.minimalPeriod_pos h.positive) t (isPeriodicPt_minimalPeriod _ _)))
  rw [← l]
  exact r.minimalPeriod_dvd

namespace Parametrizes
variable (h : Parametrizes a c p m k G) (s : Coordinate G c p d φ Y)
include h s

public lemma rotation_return (t : ω^d = 1) : ∃ i < index a+1, Rotate c d Y i ω := by
  obtain ⟨L,b,_⟩ := h.expansion s
  have w : OnCycle c (index a) d Y (liftedWeight a G Y) := ⟨h.along s⟩
  obtain ⟨ξ,v,l⟩ := b.direction
  have j : ∃ᶠ u in 𝓝[≠] (0:ℂ), ∃ i ∈ Iio (index a+1),
      point (c+u^d) (Y u) i = Y (ω*u) := by
    apply (ray_ne v).frequently
    apply Eventually.frequently
    have e : (ω*ξ)^d * L 0 = -1 := by rw [mul_pow,t,one_mul,l]
    filter_upwards [(ray_limit ξ).eventually w.attracts,
      (ray_limit (ω*ξ)).eventually w.attracts,b.enters l,b.enters e] with x ax y z r
    specialize y r
    have g : ray (ω*ξ) x = ω * ray ξ x := by unfold ray; ring
    rw [g,mul_pow,t,one_mul] at y
    exact (ax z).same_orbit y
  obtain ⟨i,hi,e⟩ := (finite_Iio _).frequently_exists.mp j
  exact ⟨i,hi,(s.rotate_iff _ _).mp e⟩

public theorem primitive : IsPrimitiveRoot (mulAt c p m) k := by
  refine (IsPrimitiveRoot.iff (zero_lt_one.trans h.many)).mpr ⟨h.power,?_⟩
  intro i ip hi z
  have per : IsPeriodicPt (quad c) m p := h.exact.1
  have t : m*i < index a+1 := h.divides.symm ▸ Nat.mul_lt_mul_of_pos_left hi h.positive
  have j := Nat.mul_pos h.positive ip
  obtain ⟨ω,_,w⟩ := h.return_rotation s j (per.mul_const i) t
  have e := s.coefficient (s.branch h.analytic h.slope) w
  rw [weight_pow h.exact.1,z] at e
  obtain ⟨u,x,v⟩ := ((h.exact_near s).and_eventually
    (w.filter_mono nhdsWithin_le_nhds)).exists
  rw [← e,one_mul] at v
  exact x.2 (m*i) j t v

public theorem degree : d = k := by
  have t := s.branch h.analytic h.slope
  apply Nat.dvd_antisymm
  · have r := Complex.isPrimitiveRoot_exp d s.pos.ne'
    obtain ⟨i,_,w⟩ := h.rotation_return s r.pow_eq_one
    obtain ⟨j,rfl⟩ := h.period_dvd (s.fixed w)
    apply (r.pow_eq_one_iff_dvd _).mp
    rw [← s.coefficient t w,weight_pow h.exact.1,← pow_mul,Nat.mul_comm,pow_mul,h.power,one_pow]
  · obtain ⟨ω,l,w⟩ := h.return_rotation s h.positive h.exact.1 h.shorter
    exact ((h.primitive s).pow_eq_one_iff_dvd d).mp (by rw [s.coefficient t w,l])

end Parametrizes

public theorem Drop.scale (h : Drop a c p m k) :
    IsPrimitiveRoot (mulAt c p m) k ∧
      ∃ F, AtRoot a c p F ∧ ∀ f : ℂ → ℂ × ℂ,
        AnalyticAt ℂ f (mulAt c p m) → f (mulAt c p m) = (c,p) →
        (∀ᶠ v in 𝓝 (mulAt c p m),
          point (f v).1 (f v).2 m = (f v).2 ∧ mulAt (f v).1 (f v).2 m = v) →
        deriv F 1 * (k:ℂ)^2 = -mulAt c p m * deriv (fun v ↦ (f v).1) (mulAt c p m) := by
  obtain ⟨G,u⟩ := h.parametrizes
  obtain ⟨d,φ,Y,s⟩ := coordinate u.analytic u.base u.varies
  obtain ⟨F,w,e⟩ := u.inverse s
  refine ⟨u.primitive s,F,w,fun f an z j ↦ ?_⟩
  have b := h.attachment an z j
  rw [u.degree s,rate] at e
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h.different) h.transverse)
  linear_combination -(k:ℂ)*e + b

end NeutralCycle

end
end MandelbrotArea.Periods
