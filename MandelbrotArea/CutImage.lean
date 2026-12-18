module

public import MandelbrotArea.RoundCut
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
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Geometric control of the disk lost from an arbitrary image
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma slope_bound (b : Sheet f) (m : MapsTo f (ball 0 1) (ball 0 M))
    (t : ‖v‖ < 1) : (1-‖v‖)*‖deriv f v‖ ≤ 2*M := by
  have s : ball v (1-‖v‖) ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have y := m (mem_ball_zero_iff.mpr t)
  have k : MapsTo f (ball v (1-‖v‖)) (closedBall (f v) (2*M)) := by
    intro x j
    apply mem_closedBall.mpr
    linarith [mem_ball.mp (m (s j)),mem_ball.mp y,dist_triangle (f x) 0 (f v),
      dist_comm (f v) 0]
  exact (le_div_iff₀' (sub_pos.mpr t)).mp
    (Complex.norm_deriv_le_div_of_mapsTo_ball (b.ana.differentiableOn.mono s) k (sub_pos.mpr t))

public lemma origin_bound (b : Sheet f) (m : MapsTo f (ball 0 1) (ball 0 M)) (e : f 0 = 0) :
    ‖deriv f 0‖ ≤ M := by
  have q : MapsTo f (ball 0 1) (closedBall (f 0) M) := by
    rw [e]
    exact m.mono_right ball_subset_closedBall
  simpa using Complex.norm_deriv_le_div_of_mapsTo_ball b.ana.differentiableOn q one_pos

public lemma on_inner (b : Sheet f) (e : f 0 = 0) (k : 256*R ≤ ‖deriv f 0‖) :
    ball 0 R ⊆ f '' ball 0 (1/64) := by
  have s : ball (0:ℂ) (1/64) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine subset_trans ?_ (koebe_quarter' (b.ana.mono s) (b.inj.mono s))
  rw [e]
  exact ball_subset_ball (by linarith)

public lemma Trim.central (h : Trim v g) :
    ball 0 (1/64) ⊆ g '' ball 0 1 := by
  have b := koebe_quarter h.sheet.ana h.sheet.inj
  rw [h.zero] at b
  exact subset_trans (ball_subset_ball (by linarith [h.lower])) b

public lemma Trim.remaining (h : Trim v g) (b : Sheet f) : Sheet (f ∘ g) := by
  exact ⟨fun z m ↦ (b.ana _ (h.into m)).comp (f:=g) (h.sheet.ana z m),
    b.inj.comp h.sheet.inj h.into⟩

public lemma Trim.change (h : Trim v g) (b : Sheet f) :
    ‖deriv (f ∘ g) 0‖ = ‖deriv f 0‖ * ‖deriv g 0‖ := by
  have t : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  rw [deriv_comp 0 (b.ana _ (h.into t)).differentiableAt
    (h.sheet.ana _ t).differentiableAt,h.zero,norm_mul]

@[expose] public def radius (f : ℂ → ℂ) (v : ℂ) := (1-‖v‖)*‖deriv f v‖/32

public lemma Trim.removed (h : Trim v g) (b : Sheet f) (l : ‖v‖ < 1) :
    Disjoint ((f ∘ g) '' ball 0 1) (ball (f v) (radius f v)) ∧
    (f ∘ g) '' ball 0 1 ∪ ball (f v) (radius f v) ⊆ f '' ball 0 1 := by
  have t : ball v ((1-‖v‖)/8) ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have w := koebe_quarter' (b.ana.mono t) (b.inj.mono t)
  rw [show (1-‖v‖)/8*‖deriv f v‖/4 = radius f v by unfold radius; ring] at w
  refine ⟨disjoint_left.mpr ?_,union_subset ?_ (w.trans (image_mono t))⟩
  · rintro _ ⟨x,m,rfl⟩ d
    obtain ⟨y,j,a⟩ := w d
    have e := b.inj (t j) (h.into m) a
    rw [e] at j
    exact (h.avoids _ m).not_gt (mem_ball.mp j)
  rw [image_comp]
  exact image_mono h.into.image_subset

end
end MandelbrotArea.Univalent.Cut
