module

public import MandelbrotArea.SlitExtremal
public import MandelbrotArea.SlitCompactness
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
# Any sequence attaining the extremal growth converges to the slit map
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma ref_norm : ‖(clock 2:ℂ)‖ = clock 2 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (clock_bounds (by norm_num : (1:ℝ) ≤ 2)).1]

public lemma ref_lt : ‖(clock 2:ℂ)‖ < 1 := ref_norm.trans_lt (clock_bounds (by norm_num)).2

public lemma ref_scale : stretch ‖(clock 2:ℂ)‖ = 4 := by
  rw [ref_norm,clock_stretch (by norm_num)]
  norm_num

public lemma Slit.compare (h : Slit f) (a : 0 < t) (b : t < 1/3) :
    ‖f (clock 2)‖ * stretch t ≤ 4 * ‖f t‖ := by
  let s := (1+t)/(1-t)
  have l := clock_inv a.le (by linarith : t < 1)
  have u : s ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have m := h.falling h.omit_zero (norm_one (α:=ℂ)) l.1 u
  rw [load,load,flow,flow,one_mul,one_mul,l.2,dist_zero_right,dist_zero_right,
    div_le_div_iff₀ (by norm_num) (by have := l.1; positivity)] at m
  unfold stretch
  linarith

variable {ι : Type} {L : Filter ι} [L.NeBot] {F : ι → ℂ → ℂ} {Q : ι → ℂ}

public lemma slit_rigidity (h : ∀ i, Slit (F i))
    (v : AnalyticOnNhd ℂ g (ball 0 1))
    (t : ∀ z, ‖z‖ < 1 → Tendsto (fun i ↦ F i z) L (𝓝 (g z)))
    (m : ‖g (clock 2)‖ = 4) : EqOn g slitMap (ball 0 1) := by
  apply slit_unique v
  intro x a b
  have d : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg a.le]
  have q : ‖(x:ℂ)‖ < 1 := by rw [d]; linarith
  have z := t _ q
  have k := le_of_tendsto_of_tendsto
    ((t _ ref_lt).norm.mul_const (stretch x)) (z.norm.const_mul 4)
    (Eventually.of_forall fun i ↦ (h i).compare a b)
  have l := le_of_tendsto z.norm (Eventually.of_forall fun i ↦ (h i).up q)
  have e := le_of_tendsto (z.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm
    (Eventually.of_forall fun i ↦ (h i).move q)
  rw [m] at k
  rw [d] at l e
  exact real_rigid (by linarith) e

public lemma limit_omission (h : ∀ i, Slit (F i)) (m : ∀ i, Q i ∉ F i '' ball 0 1)
    (t : ∀ z, ‖z‖ < 1 → Tendsto (fun i ↦ F i z) L (𝓝 (g z)))
    (v : Tendsto Q L (𝓝 q)) (e : ‖g (clock 2)‖ = 4) :
    q ∉ g '' ball 0 1 := by
  rintro ⟨x,r,rfl⟩
  have a := mem_ball_zero_iff.mp r
  have b := le_of_tendsto_of_tendsto ((t 0 (by simp)).dist v)
    (((t _ a).dist v).const_mul (stretch ‖x‖))
    (Eventually.of_forall fun i ↦ (h i).opposite (m i) a)
  rw [dist_self,mul_zero] at b
  have o := le_of_tendsto_of_tendsto ((t _ ref_lt).dist v)
    (((t _ (by simp : ‖(0:ℂ)‖ < 1)).dist v).const_mul (stretch ‖(clock 2:ℂ)‖))
    (Eventually.of_forall fun i ↦ (h i).outside (m i) ref_lt)
  have u := dist_le_zero.mp b
  rw [u,dist_self,mul_zero] at o
  have w : g 0 = 1 := tendsto_nhds_unique (t _ (by simp))
    (tendsto_const_nhds.congr (fun i ↦ (h i).base.symm))
  rw [dist_le_zero.mp o,← u,w,norm_one] at e
  norm_num at e

end
end MandelbrotArea.Univalent
