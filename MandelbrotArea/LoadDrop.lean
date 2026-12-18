module

public import MandelbrotArea.CornerGap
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A definite decrease in the normalized growth along the path
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma Gain.step (d : Gain a M ε) (h : Sheet f)
    (p₀ : p ∉ f '' ball 0 1) (q₀ : q ∉ f '' ball 0 1) (l : 1 ≤ s)
    (u : ‖(q-p)/(f (flow 1 s)-p)‖ ≤ M)
    (b : ε ≤ ((q-p)/(f (flow 1 s)-p)).re + ‖(q-p)/(f (flow 1 s)-p)‖) :
    load f 1 p (s*2) ≤ a * load f 1 p s := by
  have v := h.motion norm_one l
  have m := moved_omit p₀ norm_one l
  have n := avoid_mark m (moved_omit q₀ norm_one l)
  rw [moved_zero] at n
  have e := d.test (v.normalize m) n u b
  rw [atMark,moved_zero,moved_clock norm_one l (by norm_num),norm_div,← dist_eq_norm,
    ← dist_eq_norm,div_le_iff₀ (dist_pos.mpr (Sheet.no_point p₀ (flow_inside norm_one l)))] at e
  have j : 0 < s := by linarith
  unfold load
  field_simp
  linarith

public lemma Sheet.reaches (h : Sheet f) (w : 1 ≤ t)
    (l : dist (f 0) p ≤ R) (b : R ≤ dist (f (flow 1 t)) p) :
    ∃ s ∈ Icc (1:ℝ) t, dist (f (flow 1 s)) p = R := by
  have v : ContinuousOn (fun s ↦ dist (f (flow 1 s)) p) (Icc 1 t) := by
    simp only [dist_eq_norm]
    apply ContinuousOn.norm
    apply ContinuousOn.sub _ continuousOn_const
    exact (h.ana.continuousOn.comp ((flow_cont 1).mono Icc_subset_Ici_self)
      (fun _ m ↦ mem_ball_zero_iff.mpr (flow_inside norm_one m.1)))
  exact intermediate_value_Icc w v ⟨by simpa only [flow_one] using l,b⟩

public lemma Sheet.doubles (h : Sheet f) (m : p ∉ f '' ball 0 1)
    (l : 1 ≤ s) (v : s ≤ t) (pR : 0 < R)
    (u : dist (f (flow 1 s)) p = R) (b : 4*R ≤ dist (f (flow 1 t)) p) : s*2 ≤ t := by
  have e := h.falling m norm_one l v
  have w : 0 < s := by linarith
  have y : 0 < t := by linarith
  rw [load,load,u,div_le_div_iff₀ (by positivity) (by positivity)] at e
  apply le_of_sq_le_sq _ y.le
  apply le_of_mul_le_mul_left _ pR
  linarith [mul_le_mul_of_nonneg_right b (sq_nonneg s)]

/-- The path reaches distance at least four times the side of the
square, while retaining the indicated normalized load. -/
@[expose] public def Reaches (f : ℂ → ℂ) (p : ℂ) (R w : ℝ) :=
  ∃ t : ℝ, 1 ≤ t ∧ 4*R ≤ dist (f (flow 1 t)) p ∧ w ≤ load f 1 p t

variable {W : ℝ}

public lemma Reaches.shrink (h : Reaches f p R W) (d : r ≤ R) : Reaches f p r W := by
  obtain ⟨t,l,k,u⟩ := h
  exact ⟨t,l,by linarith,u⟩

public lemma Reaches.bound (h : Reaches f p R W) (m : Sheet f)
    (b : p ∉ f '' ball 0 1) : W ≤ dist (f 0) p := by
  obtain ⟨t,l,_,e⟩ := h
  exact (e.trans (m.falling b norm_one le_rfl l)).trans_eq load_zero

public theorem Reaches.reduce (d : Gain a 2 (1/100)) (h : Reaches f p R W)
    (g : Sheet f) (m : p ∉ f '' ball 0 1) (pR : 0 < R)
    (v : dist (f 0) p ≤ R)
    (u : dist x p ∈ Icc (7*R/8) (13*R/8))
    (w : dist y p ∈ Icc (7*R/8) (13*R/8))
    (l : 15*R/16 ≤ dist x y)
    (e : x ∉ f '' ball 0 1) (k : y ∉ f '' ball 0 1) :
    Reaches f p (R/64) (W/a) := by
  obtain ⟨t,j,b,o⟩ := h
  obtain ⟨s,⟨q,r⟩,c⟩ := g.reaches j v (by linarith)
  obtain ⟨z,H,n,i⟩ := corner_angle pR c u w l
  have N : z ∉ f '' ball 0 1 := by rcases H with rfl | rfl <;> assumption
  have G := d.step g m N q n i
  have D := g.falling m norm_one (by linarith : 1 ≤ s*2) (g.doubles m q r pR c b)
  exact ⟨s,q,by linarith,(div_le_iff₀' d.pos).mpr (o.trans (D.trans G))⟩

end
end MandelbrotArea.Univalent
