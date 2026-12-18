module

public import MandelbrotArea.CauchyPayment
public import MandelbrotArea.CyclePoles
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transferring a summable family of simple poles

When the sum of the weights is zero, the extra pole at the
critical value cancels exactly. This calculation also works for
orbits with collisions.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

@[expose] public def track (c : ℂ) (i : ℕ) := critical i c

public lemma forward (a : c ∈ M) (h : Esc c z) : Esc c (quad c z) := by
  obtain ⟨j,hj,l⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((h.large a).eventually (eventually_ge_atTop 3))).exists
  refine ⟨j-1,?_⟩
  rwa [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hj]

public lemma step {α β y : ℂ} (s : α = 2*y*β)
    (e : z-y ≠ 0) (u : -z-y ≠ 0) (m : quad c z - quad c y ≠ 0)
    (n : quad c z - c ≠ 0) :
    α / (z-y) + α / (-z-y) =
      (2*z)^2 * (β / (quad c z - quad c y) - β / (quad c z - c)) := by
  rw [s]
  field_simp
  unfold quad
  ring

public theorem invariant (a : c ∈ M) (s : HasSum b 0)
    (v : ∀ i, b i = 2*track c i*b (i+1)) (z : ℂ) (h : Esc c z) :
    transform (track c) b z + transform (track c) b (-z) =
      (2*z)^2 * transform (track c) b (quad c z) := by
  have w : Inside c (track c) := crit_inside a
  have g := forward a h
  have t : Esc c (-z) := Esc.back (by simpa [quad] using g)
  have u := s.summable.norm
  have m := ((terms w u h).hasSum.add (terms w u t).hasSum)
  have k := (hasSum_nat_add_iff' 1).mpr
    ((terms w u g).hasSum.sub (s.div_const (quad c z - c)))
  simp only [Finset.sum_range_one,show track c 0 = c from rfl,sub_self,zero_div,sub_zero] at k
  apply m.unique
  refine (k.mul_left ((2*z)^2)).congr_fun ?_
  intro i
  exact (step (v i) (w.ne h i) (w.ne t i) (w.ne g (i+1)) (w.ne g 0))

public theorem zero_annulus (a : c ∈ M) (s : HasSum b 0)
    (v : ∀ i, b i = 2*track c i*b (i+1)) (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) :
    transform (track c) b w = 0 :=
  zero a (crit_inside a) s.summable.norm (invariant a s v) lo hi

end
end MandelbrotArea.Periods.SummableOrbit
