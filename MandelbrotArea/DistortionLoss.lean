module

public import MandelbrotArea.DistortionCharges
public import MandelbrotArea.DistortionCoverage
public import MandelbrotArea.BasinPacking
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Decay of the weighted area of the actual backward orbit cuts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Surgery Renorm
open Renorm.Contraction

variable {R τ C : ℝ} {Q : Cuts} {G : ℂ → ℂ} {V : ↑components}


/-- Lower bound from the first Taylor coefficient of the retained target. -/
public lemma chart_area (b : Carve.Chart c R i F G) (p : 0 < R) :
    (‖deriv F 0‖ / R)^2 ≤ Univalent.Cut.area F R := by
  have t := ReturnJet.Cover.first b.target.ana b.target.inj
    (measure_ne_top_of_subset b.bound.image_subset measure_ball_lt_top.ne)
  rw [Univalent.Cut.area,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  change π*‖deriv F 0‖^2 ≤ volume.real (F '' ball 0 1) at t
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg R)]

public lemma paid (u : Carve.Budget C) (p : 0 < R) (q : 0 < τ)
    (b : History c R τ L n S i F Q) :
    Payment Q.indices (price c R τ) (fun j ↦ (Q.data j).mass R τ)
      (fun j ↦ (Q.data j).width R) (fun j ↦ (Q.data j).margin) C
      (Q.sum (fun _ d ↦ (d.width R)^2)) :=
  ⟨fun _ _ ↦ price_nonneg p q,fun j a ↦ (b.entries j a).product p,u.2 b.account,le_rfl⟩

public lemma retained (p : 0 < R) (b : History c R τ L n S i F Q)
    (w : Carve.Chart c R i F G) :
    Retained Q.indices (price c R τ) (fun j ↦ (Q.data j).margin) L
      (Q.sum (fun _ d ↦ (d.width R)^2)) (‖deriv F 0‖ / R) := by
  refine ⟨fun j a ↦ (b.entries j a).expensive,?_,?_⟩
  · linarith only [b.area,chart_area w p]
  change _ ≤ 2048 * Q.sum (fun _ d ↦ d.margin ^ 2)
  rw [sub_le_comm,le_div_iff₀ p]
  linarith only [b.loss]

/-- Only the dynamical assumptions are used. In particular this estimate does
not require an extension or a holomorphic motion in parameter space. -/
public theorem decay (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L) :
    L * p.cuts.cost c R τ ≤ 2^42*C :=
  (paid u p.first.pos p.first.rate p.history).threshold
    (retained p.first.pos p.history p.visit.chart) l

public theorem decay_margins (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L) :
    L^2 * p.cuts.sum (fun _ d ↦ d.margin^2) ≤ 2^42*C :=
  (paid u p.first.pos p.first.rate p.history).margins
    (retained p.first.pos p.history p.visit.chart) l

public theorem decay_radius (u : Carve.Budget C) (l : 0 < L) (p : Run c R τ L) :
    L^2 * (1024 * R - ‖deriv p.target 0‖) ≤ 2^53*C*R := by
  have t := (paid u p.first.pos p.first.rate p.history).shrink
    (retained p.first.pos p.history p.visit.chart) l
  have k := p.first.pos
  field_simp at t
  linarith only [t]

/-- A deformation with linearly growing profile estimates has uniformly
bounded integrated distortion. The threshold can change at every scale. -/
public theorem charged_chart {p : Run c R τ L} (u : Carve.Budget C) (l : 0 < L)
    (b : 0 ≤ B) (v : 0 ≤ A) (t : p.realized V r B (A*L)) :
    Chart c V r (16*π*B + A*(2^42*C)) := by
  obtain ⟨h,W,g,q,s⟩ := t
  exact q.chart g ((paid u p.first.pos p.first.rate p.history).estimate_threshold
    (retained p.first.pos p.history p.visit.chart) l b v s)

/-- It suffices to produce arbitrarily late placements. The price threshold,
scale, first return time and placement may all vary. -/
public theorem charged_coverage (u : Carve.Budget C) (b : 0 ≤ B) (v : 0 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1)
    (t : ∀ m : ℕ, ∃ R τ L, 0 < L ∧ ∃ p : Run c R τ L, ∃ V : ↑components,
      m ≤ period V ∧ p.realized V r B (A*L)) : Ample c := by
  refine uniform (M:=16*π*B + A*(2^42*C)) hr hr' ?_
  intro f
  obtain ⟨m,g⟩ := ((f.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))).exists
  obtain ⟨_,_,_,l,_,V,s,q⟩ := t m
  exact (g V (charged_chart u l b v q)).not_ge s

/-- Cost as small as prescribed, simultaneously with as late a start and as
small a scale as prescribed. All the cuts, not only the stop, are late. -/
public theorem small_cost (b : Available τ C) (w : InfiniteReturns c)
    (e : 0 < ε) (δ : ℝ) (d : 0 < δ) (m : ℕ) (A : ℝ) :
    ∃ L, A ≤ L ∧ Carve.limit C ≤ L ∧ ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ p : Run c R τ L,
      m ≤ p.i ∧ (∀ j ∈ p.cuts.indices, m ≤ j) ∧ p.cuts.cost c R τ < ε := by
  obtain ⟨L,t⟩ := exists_gt (max (max A (Carve.limit C)) (2^42*C/ε))
  have g := (le_max_left ..).trans t.le
  have u := (le_max_right ..).trans g
  have l := (Carve.limit_pos b.2.1).trans_le u
  obtain ⟨R,q,j,p,i,k,_⟩ := b.2.2 c w L u δ d m
  refine ⟨L,(le_max_left ..).trans g,u,R,q,j,p,i,k,?_⟩
  exact lt_of_mul_lt_mul_left ((decay b.2.1 l p).trans_lt
    ((div_lt_iff₀ e).mp ((le_max_right ..).trans_lt t))) l.le

end
end MandelbrotArea.Periods.Distortion
