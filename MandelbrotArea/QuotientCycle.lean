module

public import MandelbrotArea.ParabolicRegular
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Factoring the long return equation at a short cycle

The quotient is defined everywhere by a sum of polynomial divided
differences. At a short cycle it is exactly the geometric sum in
the short multiplier.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c p : ℂ} {m k : ℕ}

@[expose] public def move (m : ℕ) (x : ℂ × ℂ) := point x.1 x.2 m
@[expose] public def weight (m : ℕ) (x : ℂ × ℂ) := mulAt x.1 x.2 m
@[expose] public def quotient (m k : ℕ) (x : ℂ × ℂ) :=
  ∑ j ∈ Finset.range k, secant x.1 (move m x) x.2 (m*j)

public lemma an_move (m : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (move m) x := by
  induction m with
  | zero => exact analyticAt_snd
  | succ m ih =>
    have e : move (m+1) = fun y ↦ (move m y)^2+y.1 :=
      funext fun _ ↦ point_step _ _ _
    rw [e]
    exact (ih.pow 2).add analyticAt_fst

public lemma an_weight (m : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (weight m) x := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    have e : weight (m+1) = fun y ↦ 2 * move m y * weight m y :=
      funext fun _ ↦ mulAt_step _ _ _
    rw [e]
    exact (analyticAt_const.mul (an_move m x)).mul ih

public lemma an_quotient (m k : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (quotient m k) x := by
  have step (j : ℕ) : AnalyticAt ℂ (fun y : ℂ × ℂ ↦ secant y.1 (move m y) y.2 j) x := by
    induction j with
    | zero => exact analyticAt_const
    | succ j ih =>
      have v := (an_move j (x.1,move m x)).comp_of_eq (analyticAt_fst.prod (an_move m x)) rfl
      have e (a b) : (orbit a b j).1 = point a b j := (state a b j).1
      simp only [secant,e]
      exact (v.add (an_move j x)).mul ih
  exact Finset.analyticAt_fun_sum _ (fun i _ ↦ step (m*i))

public lemma divided (c x y : ℂ) (q : ℕ) :
    (quad c)^[q] x - (quad c)^[q] y = secant c x y q * (x-y) := by
  induction q with
  | zero => simp [secant]
  | succ n ih =>
    rw [secant,iterate_succ_apply',iterate_succ_apply',(state _ _ _).1,
      (state _ _ _).1,mul_assoc,← ih]
    unfold quad
    ring

public theorem factor (m k : ℕ) (c p : ℂ) :
    point c p (m*k) - p = (point c p m - p) * quotient m k (c,p) := by
  let F (i) := point c p (m*i)
  have e (i) : F (i+1) - F i =
      (point c p m - p) * secant c (point c p m) p (m*i) := by
    unfold F point
    rw [Nat.mul_succ,iterate_add_apply,divided,mul_comm]
  have t := Finset.sum_range_sub F k
  simp only [e,← Finset.mul_sum] at t
  have z : F 0 = p := by simp [F,point]
  rw [z] at t
  exact t.symm

public lemma weight_pow (e : point c p m = p) (k : ℕ) :
    mulAt c p (m*k) = mulAt c p m ^ k := by
  have d := (state c p m).2.iterate p e k
  rw [← iterate_mul] at d
  exact (state _ _ _).2.unique d

public lemma at_short (e : point c p m = p) (k : ℕ) :
    quotient m k (c,p) = ∑ i ∈ Finset.range k, mulAt c p m ^ i := by
  apply Finset.sum_congr rfl
  intro i _
  change secant c (point c p m) p (m*i) = _
  rw [e,secant_diag]
  exact weight_pow e i

public lemma graph_exact (a : ↑centers) {x : ℂ × ℂ} (s : x ∈ graph (inverseBranch a)) :
    ExactMark x.1 x.2 (index a + 1) := by
  obtain ⟨t,ht,rfl⟩ := s
  let B := inverseBranch a
  have l : B.g t ∈ layer (index a + 1) := by
    have m := period_spec _ (B.image (center_mem a) (mem_image_of_mem _ ht))
    rw [show index a+1 = period (componentOf a) from Nat.sub_add_cancel (period_pos _)]
    exact m
  have u := (B.multiplier ht).1
  refine ⟨u.fix,fun i p y h ↦ ?_⟩
  have v : IsPeriodicPt (quad (B.g t)) i (B.p t) := h
  have k := v.minimalPeriod_dvd
  rw [layer_minimal l u] at k
  exact y.not_ge (Nat.le_of_dvd p k)

public lemma quotient_zero {q : ℕ} (e : q = m*k) (a : ExactMark c p q)
    (s : 0 < m) (l : m < q) : quotient m k (c,p) = 0 := by
  have t := factor m k c p
  rw [← e,a.1,sub_self] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (sub_ne_zero.mpr (a.2 m s l))

public lemma short_twice {q : ℕ} (a : ExactMark c p q)
    (_s : 0 < m) (l : m < q) : ExactMark c (point c p m) q := by
  have z : IsPeriodicPt (quad c) q p := a.1
  refine ⟨z.apply_iterate m,fun i hi u eq ↦ a.2 i hi u ?_⟩
  have v := congrArg ((quad c)^[q-m]) eq
  unfold point at v ⊢
  rw [← iterate_add_apply,Nat.add_comm (q-m) i,← iterate_add_apply,
    ← iterate_add_apply,Nat.add_assoc,Nat.sub_add_cancel l.le,iterate_add_apply,z.eq] at v
  exact v

end NeutralCycle

end
end MandelbrotArea.Periods
