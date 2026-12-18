module

public import MandelbrotArea.EndpointCrossing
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
# Existence of an infinite period-doubling itinerary

Keep a closed parameter interval with zero at its left end and
ratio 21/50 at its right end. The next return crosses both values
and cuts out a new interval. No parameter approximations or limiting
renormalization results enter the construction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

public structure Bracket (j : ℕ) where
  a : ℝ
  b : ℝ
  interval : Branch (j+1) a b
  top : p (j+1) b = 42/100*p j b

namespace Bracket

public def first : Bracket 0 where
  a := 1
  b := 142/100
  interval := by
    refine ⟨by norm_num,by norm_num [p,G],?_,?_⟩
    · intro x hx i hi
      have e : i = 0 := by omega
      rw [e]
      refine ⟨?_,?_,?_⟩ <;> norm_num [p,G] <;> nlinarith [hx.1,hx.2]
    · intro x hx
      norm_num [p,G]
      nlinarith [hx.1]
  top := by norm_num [p,G]

variable {j : ℕ} (B : Bracket j)

public lemma positive : 0 < p (j+1) B.b := B.interval.height

public lemma crosses : 42/100 * p (j+1) B.b ≤ p (j+2) B.b := by
  have s := (B.interval.history _ (right_mem_Icc.mpr B.interval.lt.le)).previous.1
  exact s.crossing ((div_eq_iff s.pos.ne').mpr B.top)

public lemma next_exists : ∃ C : Bracket (j+1), B.a < C.a ∧ C.b ≤ B.b := by
  have e := B.crosses
  have pos := (mul_pos (by norm_num) B.positive).trans_le e
  obtain ⟨a,ha,z,h⟩ := B.interval.last pos
  let Q := fun x ↦ p (j+2) x - 42/100*p (j+1) x
  have c : Continuous Q := (p_continuous _).sub (continuous_const.mul (p_continuous _))
  have lo : Q a < 0 := by
    unfold Q
    linarith [B.interval.pos a ⟨ha.1,ha.2.le⟩]
  have hi : 0 ≤ Q B.b := sub_nonneg.mpr e
  obtain ⟨b,hb,eq⟩ := intermediate_value_Icc ha.2.le c.continuousOn
    (show (0:ℝ) ∈ Icc (Q a) (Q B.b) from ⟨lo.le,hi⟩)
  have ab : a < b := hb.1.lt_of_ne (by rintro rfl; linarith)
  have top : p (j+2) b = 42/100*p (j+1) b := sub_eq_zero.mp eq
  have int (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Ioc B.a B.b :=
    ⟨ha.1.trans_le hx.1,hx.2.trans hb.2⟩
  have old (x : ℝ) (hx : x ∈ Icc a b) := B.interval.history x (Ioc_subset_Icc_self (int x hx))
  have u (x : ℝ) (hx : x ∈ Icc a b) := B.interval.pos x (int x hx)
  have v (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ p (j+2) x := by
    rcases hx.1.eq_or_lt with rfl|g
    · exact z.ge
    exact (h x ⟨g,hx.2.trans hb.2⟩).le
  have m := ratio_increases old u v
  have k := right_mem_Icc.mpr ab.le
  have d : Branch (j+2) a b := by
    refine ⟨ab,z,?_,fun x hx ↦ h x ⟨hx.1,hx.2.trans hb.2⟩⟩
    intro x hx
    refine (old x hx).succ (u x hx) ⟨v x hx,(div_le_iff₀ (u x hx)).mp ?_⟩
    exact (m.monotoneOn hx k hx.2).trans ((div_le_iff₀ (u _ k)).mpr top.le)
  exact ⟨⟨a,b,d,top⟩,ha.1,hb.2⟩

public def nested : (j : ℕ) → Bracket j
  | 0 => first
  | j+1 => (nested j).next_exists.choose

public lemma nested_step (j : ℕ) :
    (nested j).a < (nested (j+1)).a ∧ (nested (j+1)).b ≤ (nested j).b :=
  (nested j).next_exists.choose_spec

public lemma common : ∃ t, ∀ j, t ∈ Icc (nested j).a (nested j).b := by
  let I := fun j ↦ Icc (nested j).a (nested j).b
  have n (j : ℕ) : I (j+1) ⊆ I j :=
    Icc_subset_Icc (nested_step j).1.le (nested_step j).2
  have k := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I n
    (fun j ↦ nonempty_Icc.mpr (nested j).interval.lt.le) isCompact_Icc (fun _ ↦ isClosed_Icc)
  obtain ⟨t,ht⟩ := k
  exact ⟨t,mem_iInter.mp ht⟩

end Bracket

public theorem exists_itinerary : ∃ t, Itinerary t := by
  obtain ⟨t,h⟩ := Bracket.common
  refine ⟨t,fun j ↦ ?_⟩
  obtain ⟨b,r⟩ := (Bracket.nested j).interval.history t (h j) j (Nat.lt_succ_self _)
  exact ⟨b,r.bound⟩

end
end MandelbrotArea.Periods.Doubling
