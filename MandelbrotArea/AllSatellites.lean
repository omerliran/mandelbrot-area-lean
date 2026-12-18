module

public import MandelbrotArea.SatelliteGraph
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
Every primitive angle has a satellite

The rotated short branch keeps exactly the original parameter germ.
Combining this fact with the period drop at the child gives a
transition which intertwines the two inverse multipliers.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc
variable {c p b : ℂ} {m k : ℕ} {U V : ↑components} {f : ℂ → ℂ × ℂ}

public lemma weight_add (c p : ℂ) (i j : ℕ) :
    mulAt c p (i+j) = mulAt c (point c p j) i * mulAt c p j := by
  have d := (state c (point c p j) i).2.comp p (state c p j).2
  rw [← iterate_add] at d
  exact (state c p _).2.unique d

public lemma weight_turn (h : 0 < m) (e : point c p m = p) (i : ℕ) :
    mulAt c (point c p i) m = mulAt c p m := by
  let j := i%m
  have y : point c p j = point c p i :=
    (show IsPeriodicPt (quad c) m p from e).iterate_mod_apply i
  have l : m-j+j=m := Nat.sub_add_cancel (Nat.mod_lt _ h).le
  have a := weight_add c p (m-j) j
  have d := weight_add c (point c p j) j (m-j)
  have w : point c (point c p j) (m-j) = p := by
    unfold point
    rw [← iterate_add_apply,l]
    exact e
  rw [l] at a
  rw [Nat.add_comm,l,w,mul_comm] at d
  rw [← y,d,a]

public lemma ShortPath.turn (u : ShortPath c p m f) (n : 0 < m) (e : point c p m = p) (i : ℕ) :
    ShortPath c (point c p i) m (NeutralCycle.turn i ∘ f) := by
  constructor
  · rw [weight_turn n e]
    exact (turn_analytic i _).comp u.an
  · rw [weight_turn n e,comp_apply,u.base]
    rfl
  · rw [weight_turn n e]
    filter_upwards [u.eq] with t h
    have z : IsPeriodicPt (quad (f t).1) m (f t).2 := h.1
    exact ⟨z.apply_iterate i,(weight_turn n h.1 i).trans h.2⟩

public structure Child (U V : ↑components) (b : ℂ) (k : ℕ) : Prop where
  attached : ∃ c p f d, Drop (central V) c p (period U) k ∧
    ShortPath c p (period U) f ∧ mulAt c p (period U) = b ∧ Arc U b d (proj f)

public theorem child (U : ↑components) (h : IsPrimitiveRoot b k) (l : 1 < k) :
    ∃ V, Child U V b k := by
  obtain ⟨c,p,f,d,s,w,a⟩ := source U h l
  obtain ⟨V,i,_,_,t⟩ := s.drop
  refine ⟨V,⟨c,point c p i,turn i ∘ f,d,t,s.toShortPath.turn s.positive s.exact.1 i,?_,a⟩⟩
  exact (weight_turn s.positive s.exact.1 i).trans w

public theorem Child.contact (h : Child U V b k) : ∃ R, Contact U V b k R := by
  obtain ⟨c,p,f,d,t,u,rfl,s⟩ := h.attached
  obtain ⟨F,R,e,r,w,_⟩ := t.repelling u
  obtain ⟨j,l⟩ := e.arc t
  rw [central_spec] at l
  refine ⟨R,r,?_,t.scale.1,?_⟩
  · have y := t.divides
    rwa [index,central_spec,Nat.sub_add_cancel (period_pos _)] at y
  · have v : Tendsto R (𝓝 1) (𝓝 (mulAt c p (period U))) := r.attachment ▸ r.regular.continuousAt
    filter_upwards [v.eventually (ball_mem_nhds _ s.pos),w,ball_mem_nhds _ l.pos]
      with z hz wz kz
    exact (s.local_eq hz).trans (wz.trans (l.local_eq kz).symm)

public theorem all_satellites (U : ↑components) (h : IsPrimitiveRoot b k) (l : 1 < k) :
    ∃ V R, Child U V b k ∧ Contact U V b k R := by
  obtain ⟨V,t⟩ := child U h l
  obtain ⟨R,r⟩ := t.contact
  exact ⟨V,R,t,r⟩

end NeutralCycle

end
end MandelbrotArea.Periods
