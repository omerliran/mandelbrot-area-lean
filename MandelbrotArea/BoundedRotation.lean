module

public import MandelbrotArea.TileContacts
public import MandelbrotArea.ArmBound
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Large return periods force small multipliers

A fixed point of an iterate with derivative norm above two can belong
to a tower only if its period of renormalization is bounded. The
estimate applies to all parameters with the same exterior chain rate.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Separation

public lemma small_radius {ι : Type} [Finite ι] (f : ι → ℝ)
    (t : 0 < R) (h : ∀ i, 0 < f i) : ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ 1 ∧ ∀ i, r ≤ f i := by
  have d : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, r ≤ f i :=
    eventually_all.mpr fun i ↦
      ((eventually_lt_nhds (h i)).filter_mono nhdsWithin_le_nhds).mono fun _ j ↦ j.le
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds t).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,d] with r u v w z
  exact ⟨u,v.le,w.le,z⟩

public lemma two_points (s : Level c q U V) (d : x ∈ filled ((quad c)^[q]) U)
    (u : x ≠ 0) (l : i < q) (e : (quad c)^[i] x = x) : (quad c)^[i] 0 ≠ x := by
  intro a
  have b : (quad c)^[q] x = (quad c)^[q] 0 := by
    have v := congrArg ((quad c)^[q-i]) (e.trans a.symm)
    rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l.le] at v
  exact u (s.restriction.critical_fiber (d 0) b)

public theorem central_bound {L : ℕ} (s : Level c q U V) (a : Rate c L)
    (d : x ∈ filled ((quad c)^[q]) U) (p : 0 < m) (e : point c x m = x)
    (u : 2 < ‖mulAt c x m‖) : q ≤ capacity m L * m := by
  classical
  obtain ⟨R,g,C⟩ := chart_at e u
  by_contra! b
  let ι := Fin (capacity m L + 1)
  let j (i : ι) := i.val*m
  have t (i : ι) : j i < q :=
    (Nat.mul_le_mul_right m (Nat.le_of_lt_succ i.isLt)).trans_lt b
  have y (i : ι) : (quad c)^[j i] x = x := by
    rw [show j i = m*i.val by unfold j; rw [mul_comm],iterate_mul]
    exact iterate_fixed e _
  have v : x ≠ 0 := point_nonzero
    (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 2).trans u)) 0 p
  let Y (i : ι) := tile c q U (j i)
  have center (i) : x ∈ Y i := ⟨x,d,y i⟩
  have large (i) : 0 < dist ((quad c)^[j i] 0) x :=
    dist_pos.mpr (two_points s d v (t i) (y i))
  obtain ⟨r,h,k,l,z⟩ := small_radius _ C.pos large
  have F (i) : Family (Julia.body c) (Y i) := tile_family s (t i).le
  have arms : Arms Y x r := by
    refine ⟨h,fun i ↦ (F i).finite,fun i ↦ (tile_conn s _).isPreconnected,center,
      fun i ↦ ⟨_,⟨0,s.critical,rfl⟩,z i⟩,fun i i' f w b c ↦ ?_⟩
    have r : j i ≠ j i' := fun a ↦ f (Fin.ext (Nat.eq_of_mul_eq_mul_right p a))
    exact thin_pair s (t _) (t _) r ⟨b,c⟩ ⟨center _,center _⟩
  have out := boundary e ((by norm_num : (1:ℝ) < 2).trans u)
  have B := arms.bound (param s) a C (Family.iUnion F) out k l s.pos (fun i ↦ tile_next _)
  rw [show Fintype.card ι = capacity m L + 1 from Fintype.card_fin _] at B
  omega

public theorem rotation_bound {L : ℕ} (s : Level c q U V) (a : Rate c L)
    (d : x ∈ tower c q U) (p : 0 < m) (e : point c x m = x)
    (u : 2 < ‖mulAt c x m‖) : q ≤ capacity m L * m := by
  obtain ⟨i,l,h⟩ := d
  rw [← NeutralCycle.weight_turn p e (q-i)] at u
  exact central_bound s a (wrap h l.le) p
    ((show IsPeriodicPt (quad c) m _ from e).apply_iterate _).eq u

end
end MandelbrotArea.Periods.Renorm.Envelope
