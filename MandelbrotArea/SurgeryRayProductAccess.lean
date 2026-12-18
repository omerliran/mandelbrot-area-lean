module

public import MandelbrotArea.SurgeryCompanionAlternative
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Depth along the segment protected by a nearest center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}

public lemma retained (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (q : Edge.radius H ≤ 2*T) (b : T ≤ dist c (central H).val)
    (w : 10^20*T*period H ≤ n*Edge.radius H)
    (v : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c) :
    Parabola.Profile H z T := by
  have p : 0 < T := by linarith only [q,Edge.pos H]
  refine ⟨v,p,q,?_⟩
  intro u a d
  have r : T*u^2 ≤ T := mul_le_of_le_one_right p.le (pow_le_one₀ a.le d)
  have l : T*u^2-(T*u^2)^2/(128*T) ≤ Cone.insideRadius H z (T*u^2) := by
    by_contra! y
    obtain ⟨t,j,k⟩ := Parabola.cross v (by positivity) r y.le
    obtain ⟨G,m⟩ := Parabola.progress k s (by
      simpa only [e] using Cone.distance H v (j.trans (r.trans b)))
    exact Parabola.impossible h p w m
  have f : T*u^2*(1-u^2/128) = T*u^2-(T*u^2)^2/(128*T) := by field_simp
  rw [f]
  exact (ball_subset_ball l).trans ball_infDist_compl_subset

public lemma dynamics (u : Parabola.Profile H z T) (q : T = 10^12*Edge.radius H) :
    ‖dyn (Cone.along H z T) (4*period H)‖ ≤ 10^34 := by
  have p := u.pos
  have y := u.retained 1 one_pos le_rfl
  rw [one_pow,mul_one] at y
  obtain ⟨h,e⟩ := Tangent.inside (y (mem_ball_self (by linarith only [p])))
  have l := Flow.cycles H h 4
  rw [e] at l
  have k : 1 ≤ 10^16 * (1-‖Tangent.mark H (Cone.along H z T)‖) := by
    have t := u.depth
    rw [Tangent.depth] at t
    apply le_of_mul_le_mul_left _ (Edge.pos H)
    have a := mul_nonneg (Edge.pos H).le (sub_nonneg.mpr h.le)
    rw [q] at t a ⊢
    linarith only [t,a]
  have b := pow_le_one₀ (by linarith only [norm_nonneg (Tangent.mark H (Cone.along H z T))] :
      0 ≤ 1-(1-‖Tangent.mark H (Cone.along H z T)‖)/2) (by linarith only [h]) (n:=4)
  linarith only [l,b,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one k 2)
    (norm_nonneg (dyn (Cone.along H z T) (4*period H)))]

@[expose] public def offset (H : ↑components) := 10^12 * Edge.radius H

public lemma offset_pos (H : ↑components) : 0 < offset H :=
  mul_pos (by norm_num) (Edge.pos H)

public lemma period_bound (k : 10^34 ≤ times n H) :
    4*period H ≤ n ∧ 10^20*(2*offset H)*period H ≤ n*Edge.radius H := by
  have p := (mul_le_mul_of_nonneg_right k
    (Nat.cast_nonneg (α:=ℝ) (period H))).trans (Approach.period_upper n H)
  have q := Nat.cast_nonneg (α:=ℝ) (period H)
  have r := Edge.pos H
  constructor
  · exact_mod_cast (show (4:ℝ)*period H ≤ n by linarith only [p,q])
  rw [offset]
  linarith only [mul_le_mul_of_nonneg_right p r.le,mul_nonneg q r.le]

public lemma separation (u : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) : 2 * offset H ≤ dist c (central H).val := by
  have p := offset_pos H
  obtain ⟨x,_,e,_⟩ := Parabola.nearest u h (by positivity) (period_bound k).2
  linarith only [e,dist_nonneg (x:=c) (y:=x)]

public lemma value (u : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H)
    (v : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c) :
    ‖dyn (Cone.along H z (offset H)) (4*period H)‖ ≤ 10^34 := by
  have p := offset_pos H
  apply dynamics (T:=offset H) _ rfl
  refine retained u h ?_ (by linarith only [p,separation u h k]) ?_ v e
  · rw [offset]
    linarith only [Edge.pos H]
  linarith only [(period_bound k).2,
    mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (period H))]

end RayProduct

end
end MandelbrotArea.Periods.Surgery
