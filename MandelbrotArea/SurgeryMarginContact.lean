module

public import MandelbrotArea.SurgeryThresholdThick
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
# A contact test from an arbitrary interior mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open ReturnRatio

@[expose] public def radius (H : ↑components) (x : ℂ) := infDist x H.valᶜ

public lemma positive (s : c ∉ attracting) (h : x ∈ H.val) :
    0 < radius H x := by
  have q : (H.valᶜ : Set ℂ).Nonempty := ⟨c,outside_component s H⟩
  obtain ⟨b,p,e⟩ := (component_open H.property).isClosed_compl.exists_infDist_eq_dist q x
  rw [radius,e]
  exact dist_pos.mpr (fun y ↦ p (y ▸ h))

public lemma inside (p : 0 < radius H x) : x ∈ H.val :=
  ball_infDist_compl_subset (mem_ball_self p)

public lemma boundary (s : c ∉ attracting) (p : 0 < radius H x) :
    ∃ b : ℂ, b ∉ attracting ∧ dist x b = radius H x := by
  have q : (H.valᶜ : Set ℂ).Nonempty := ⟨c,outside_component s H⟩
  obtain ⟨b,j,e⟩ := (component_open H.property).isClosed_compl.exists_infDist_eq_dist q x
  have y : dist x b = radius H x := e.symm
  have h : b ∈ closure H.val :=
    closure_mono (show ball x (radius H x) ⊆ H.val from ball_infDist_compl_subset)
      (by rw [closure_ball _ p.ne',mem_closedBall,dist_comm,y])
  have a : b ∈ frontier H.val := by
    rw [frontier,(component_open H.property).interior_eq]
    exact ⟨h,j⟩
  have k := component_frontier (central H)
  rw [central_spec] at k
  exact ⟨b,Edge.outside (k a),y⟩

public lemma contact (s : c ∉ attracting) (h : Schottky.clear c d n)
    (q : 0 < t) (w : dist c x = d-t) (r : 0 < radius H x)
    (e : radius H x ≤ t-t^2/(128*d)) :
    n*t*Tangent.depth H x < 10^18*d*period H := by
  have v : t ≤ d := by linarith only [w,dist_nonneg (x:=c) (y:=x)]
  have p := q.trans_le v
  have k : t/(256*d) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [v,p]
  obtain ⟨b,g,l⟩ := boundary s r
  obtain ⟨G,a,z⟩ := Tangent.location g r ball_infDist_compl_subset l
    (by positivity : 0 < t/(256*d)) k
  have f : n < period G := by
    by_contra! m
    have b₀ : radius H x ≤ t := e.trans (sub_le_self _ (by positivity))
    have v₀ := a.trans (mul_le_mul_of_nonneg_left b₀ (by positivity))
    rw [div_mul_eq_mul_div,← sq] at v₀
    have d₀ : t^2/(128*d) = 2*(t^2/(256*d)) := by field_simp; ring
    linarith only [Threshold.away h m,w,l,e,v₀,d₀,dist_triangle c x b,dist_triangle c b (central G).val,
      show 0 < t^2/(256*d) by positivity]
  have t₀ := Tangent.depth_pos (inside r)
  have m := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr f) (mul_pos q t₀)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at z
  linarith only [z,m,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (period H))]

end Margin

end
end MandelbrotArea.Periods.Surgery
