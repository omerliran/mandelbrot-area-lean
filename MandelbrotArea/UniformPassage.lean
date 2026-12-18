module

public import MandelbrotArea.BackwardChain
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Passage from the moving critical value to zero

On a fixed bidisk there are inverse branches of arbitrarily large
order converging uniformly to a graph transverse to the diagonal.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}

public structure Passage (c : ℂ) (b : ℂ → ℂ) (R d : ℝ) : Prop where
  analytic : AnalyticAt ℂ b c
  fixed : b c = c
  cross : 1 - deriv b c ≠ 0
  radius : 0 < R
  gap : 0 < d
  branches : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ (m : ℕ) (H : ℂ × ℂ → ℂ), N ≤ m ∧
    ∀ s z, dist s c < R → ‖z‖ < R → Back H m d s z ∧ dist (H (s,z)) (b s) < ε

public theorem Base.passage (h : Base c q) : ∃ b R d, Passage c b R d := by
  obtain ⟨b,a⟩ := h.cycle
  obtain ⟨G,A,d,k,p,g,l,v,t⟩ := h.disk a
  obtain ⟨y,f,m,u,j⟩ := h.preimage p
  obtain ⟨H,r,e,w,bk⟩ := inverse u j
  have i : ContinuousAt (fun x : ℂ × ℂ ↦ dist (H x) (b x.1)) (c,0) :=
    bk.self_of_nhds.analytic.continuousAt.dist (a.analytic.continuousAt.comp continuousAt_fst)
  have y0 : dist (H (c,0)) (b c) < A := by rw [w,a.start]; exact f
  obtain ⟨R,hR,x⟩ := Metric.eventually_nhds_iff.mp
    ((bk.and (i.tendsto.eventually_lt_const y0)).and (continuousAt_fst.eventually t))
  refine ⟨-b,R,min d r,a.analytic.neg,by simp only [Pi.neg_apply,a.start,neg_neg],?_,
    hR,lt_min g e,fun ε pe N ↦ ?_⟩
  · rw [deriv.neg,sub_neg_eq_add,add_comm]; exact a.slope
  have lim : Tendsto (fun n : ℕ ↦ k^n*A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one l.le v).mul_const A
  obtain ⟨n,pn,o⟩ := ((eventually_ge_atTop (N+1)).and (lim.eventually_lt_const pe)).exists
  have ma : n ≤ q*n := Nat.le_mul_of_pos_left _ h.pos
  refine ⟨q*n+m,-chain G H n,by omega,fun s z hs hz ↦ ?_⟩
  obtain ⟨⟨o1,o2⟩,o3⟩ := x (y := (s,z)) (by
    rw [Prod.dist_eq]; exact max_lt hs (by simpa using hz))
  obtain ⟨x1,x2⟩ := o3.chain_bounds l v p o1 o2.le n
  refine ⟨x1.reflect (by omega),?_⟩
  rw [Pi.neg_apply,Pi.neg_apply,dist_neg_neg]
  exact x2.trans_lt o

end
end MandelbrotArea.Periods.Renorm.Landing
