module

public import MandelbrotArea.InverseChart
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# When the limiting marking loses period

The quotient and its marked-point partial vanish. If that partial
were nonzero, two approaching markings differing by the shorter
period would coincide by the implicit function theorem.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

public structure Drop (a : ↑centers) (c p : ℂ) (m k : ℕ) : Prop where
  limit : (c,p) ∈ closure (graph (inverseBranch a))
  positive : 0 < m
  shorter : m < index a + 1
  divides : index a + 1 = m*k
  exact : ExactMark c p m

namespace Drop

variable {a : ↑centers} {c p : ℂ} {m k : ℕ} (h : Drop a c p m k)
include h

public lemma many : 1 < k := by
  have l := h.shorter
  rw [h.divides] at l
  exact lt_of_not_ge fun t ↦ l.not_ge (by simpa using Nat.mul_le_mul_left m t)

public lemma approaching : ∃ᶠ x in 𝓝 (c,p), ExactMark x.1 x.2 (index a + 1) :=
  (mem_closure_iff_frequently.mp h.limit).mono fun _ ↦ graph_exact a

public lemma inside : c ∈ M := ((compact (inverseBranch a)).2 h.limit).1

public lemma root : quotient m k (c,p) = 0 := by
  by_contra ne
  have t := (an_quotient m k (c,p)).continuousAt.eventually (eventually_ne_nhds ne)
  obtain ⟨_,s,l⟩ := (h.approaching.and_eventually t).exists
  exact l (quotient_zero h.divides s h.positive h.shorter)

public lemma flat : dz (quotient m k) (c,p) = 0 := by
  by_contra n
  obtain ⟨g,_,_,v,_⟩ := chart_parameter (an_quotient m k (c,p)) h.root n
  let T (x : ℂ × ℂ) := (x.1,move m x)
  have t : ContinuousAt T (c,p) := continuousAt_fst.prodMk (an_move m _).continuousAt
  have l : T (c,p) = (c,p) := Prod.ext rfl h.exact.1
  have s := t.eventually (l.symm ▸ v : ∀ᶠ u in 𝓝 (T (c,p)),
    quotient m k u = 0 → g u.1 = u)
  obtain ⟨x,e,w,t'⟩ := (h.approaching.and_eventually (v.and s)).exists
  have m1 := w (quotient_zero h.divides e h.positive h.shorter)
  have m2 := t' (quotient_zero h.divides (short_twice e h.positive h.shorter)
    h.positive h.shorter)
  exact e.2 m h.positive h.shorter (congrArg Prod.snd (m2.symm.trans m1))

public lemma geometric : ∑ i ∈ Finset.range k, mulAt c p m ^ i = 0 :=
  (at_short h.exact.1 k).symm.trans h.root

public lemma different : mulAt c p m ≠ 1 := by
  intro e
  have t := h.geometric
  rw [e] at t
  have ne : k ≠ 0 := (zero_lt_one.trans h.many).ne'
  simp [ne] at t

public lemma power : mulAt c p m ^ k = 1 := by
  have t := geom_sum_mul (mulAt c p m) k
  rw [h.geometric,zero_mul] at t
  exact sub_eq_zero.mp t.symm

public lemma unit : ‖mulAt c p m‖ = 1 := by
  have t := congrArg norm h.power
  rw [norm_pow,norm_one,← one_pow k] at t
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (zero_lt_one.trans h.many).ne').mp t

public lemma shortOrbit : Orbit c p m := ⟨h.inside,h.positive,h.exact.1,h.unit⟩

public lemma at_one : mulAt c p (index a + 1) = 1 := by
  rw [h.divides,weight_pow h.exact.1,h.power]

public lemma local_short :
    ∃ F : ℂ → ℂ × ℂ, AnalyticAt ℂ F (mulAt c p m) ∧ F (mulAt c p m) = (c,p) ∧
      ∀ᶠ v in 𝓝 (mulAt c p m),
        point (F v).1 (F v).2 m = (F v).2 ∧ mulAt (F v).1 (F v).2 m = v := by
  obtain _ | n := m
  · exact (Nat.lt_irrefl 0 h.positive).elim
  have r := h.shortOrbit.regular h.different
  have l : cycleSystem n (c,p) = (0,mulAt c p (n+1)) :=
    Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans h.exact.1)) rfl
  obtain ⟨F,b,w,_,t⟩ := chart (cycleSystem_analytic n _) l
    (fun z hz ↦ r.1 (hz.trans (map_zero _).symm))
  refine ⟨F,b,w,t.mono fun v e ↦ ?_⟩
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  exact ⟨(state _ _ _).1.symm.trans e.1,e.2⟩

end Drop

end NeutralCycle

end
end MandelbrotArea.Periods
