module

public import MandelbrotArea.OrbitBottleneck
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every larger radius detects an exact shorter period on the same orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky
open scoped ComplexConjugate
variable {R r b y : ℝ} {n j m : ℕ} {g : ℂ → ℂ} {u : ℂ}

open Route
variable {S δ : ℝ}

/-- Failure on a small disk produces an actual earlier meeting at every larger scale. -/
public lemma touches_above (w : Row c q) (l : t ∈ Icc c w.record.root)
    (p : 0 < r) (e : Collision t (mark q (q-1) t) (q-1) r) (v : r ≤ R) :
    ∃ i < q-1, ∃ z, Touch q i t R z := by
  have a := (mark_shadow w l).ends
  rcases continue_or_collide (p.trans_le v) a with ⟨g,k,b⟩|⟨j,i,g,z,u,d,k,b,m,h⟩
  · exact (e.blocks p (restrict k (ball_subset_ball v)) b).elim
  exact ⟨i,by omega,z,m,g,k,b.trans (point_mark w l d),h⟩

public theorem Touch.earlier (w : Row c q) (l : t ∈ Icc c w.record.root)
    (h : Touch q i t R z) (d : conj z ≠ z) (b : j ≤ q-1) (k : Touch q j t S u)
    (v : reach*R ≤ S) (f : S ≤ 2) : j < i := by
  obtain ⟨_,g,a,b',_⟩ := k
  have p := pos_of_mem_ball h.1
  have r : R ≤ S := by linarith only [p,v,width p]
  refine lt_of_le_of_ne (h.deepest w l b r a b') ?_
  rintro rfl
  obtain ⟨m,F,o,t',y⟩ := h
  have e := restrict a (ball_subset_ball r)
  have q' : F z = g z :=
    Route.identify (β:=id) (convex_ball (t:ℂ) R).isPreconnected continuousOn_id
      e.ana.continuousOn (mapsTo_id _) o e.ends (mem_ball_self p) (t'.trans b'.symm) _ m
  have s := contact_shell (p.trans_le r) f a (by rw [b',Complex.conj_ofReal])
    (ball_subset_ball r m) (q'.symm.trans y) d
  exact (mul_lt_mul_of_pos_left (mem_ball.mp m) reach_pos).not_ge (v.trans s)

/-- The same base point works for every radius above the prescribed relative scale. -/
public theorem scale_obstacles (s : ¬Ample (c:ℂ)) (p : 0 < δ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Icc c w.record.root,
      ∀ R, δ*(w.record.root-c) ≤ R → R ≤ 2 →
      ∃ i < q-1, ∃ z, Touch q i t R z ∧ Visits.FirstHit z i ∧
      ((∃ x : ℝ, z = x ∧ w.record.root < x) ∨
       (conj z ≠ z ∧ R ≤ reach*dist z t ∧ Touch q i t R (conj z))) := by
  filter_upwards [extension_obstruction s p] with q v w
  obtain ⟨t,l,e⟩ := v w
  refine ⟨t,l,fun R d u ↦ ?_⟩
  obtain ⟨i,b,z,h⟩ := touches_above w l (mul_pos p (sub_pos.mpr w.record.leg.lt)) e d
  exact ⟨i,b,z,h,h.location w l b u⟩

end
end MandelbrotArea.Rigidity.Segment
