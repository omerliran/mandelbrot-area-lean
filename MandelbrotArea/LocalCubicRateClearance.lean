module

public import MandelbrotArea.LocalCubicRateContraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Parameter bounds from the distance to the nearest center, without excluding attraction
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery Surgery.Capture
variable {p : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

variable {H : ↑components} {L : ℝ}

/-- In each component through this cutoff the primary multiplier stays away from zero. -/
@[expose] public def Away (x : ℂ) (N : ℕ) (B : ℝ) : Prop :=
  ∀ G : ↑components, period G ≤ N → ∀ z, ‖z‖ < 1 →
    Dirichlet.g G z = x → 1 ≤ B*‖z‖

public theorem away (s : c ∉ attracting) (h : Schottky.clear x d N)
    (u : 0 < d) (l : 1 ≤ L) (v : dist c x ≤ L*d) :
    Away x N (512*(L+1)) := by
  rintro G e z _ rfl
  have b := Threshold.away h e
  let a := (central G).val
  let y := Dirichlet.g G z
  rcases le_or_gt ‖z‖ (1/2) with r|r
  · have j : Edge.radius G ≤ (L+1)*dist y a := by
      have m : Edge.radius G ≤ dist a c := Edge.off s G
      linarith only [m,v,dist_triangle_right a c y,dist_comm a y,dist_comm c y,
        mul_le_mul_of_nonneg_left b (zero_le_one.trans l)]
    have k := Margin.increment G r
    apply le_of_mul_le_mul_right _ (u.trans_le b)
    change 1 * dist y a ≤ _ * dist y a
    have T := mul_le_mul_of_nonneg_left j (norm_nonneg z)
    have Y : 0 ≤ ‖z‖*Edge.radius G := mul_nonneg (norm_nonneg _) (Edge.pos _).le
    change dist y a ≤ 16*‖z‖*Edge.radius G at k
    linarith only [T,Y,k]
  linarith only [r,mul_le_mul_of_nonneg_right l (norm_nonneg z)]

public theorem Away.safe (w : Away x (N+1) B) (b : 512 ≤ B)
    (u : 0 < q) (j : Delayed x N q) (t : 0 < θ) (h : θ ≤ 1)
    (v : B^(16*q)*θ^(N+1) = 1) : Safe x (N+1) θ := by
  refine ⟨t,h,?_⟩
  intro m l y e
  rcases le_or_gt 1 ‖mulAt x y m‖ with r|r
  · exact (pow_le_one₀ t.le h).trans r
  have a : x ∈ test m := ⟨y,(state _ _ _).1.trans e,r⟩
  have c₀ : x ∈ attracting := mem_iUnion.mpr ⟨m,a⟩
  rw [← components_cover] at c₀
  obtain ⟨G,g⟩ := mem_iUnion.mp c₀
  obtain ⟨i,k⟩ := (test_of_layer (period_spec G g) _).mp a
  have R : Attracts x y m := ⟨i,e,_,(state _ _ _).2,r⟩
  have A := (Nat.le_of_dvd i k).trans l
  rw [← Dirichlet.image] at g
  obtain ⟨z,o,rfl⟩ := g
  have U := mem_ball_zero_iff.mp o
  obtain ⟨p,n,F,d,Y⟩ := Shield.phase G U
  obtain ⟨f,V,J⟩ := large F
  have W := w G A z U rfl
  rw [← d] at W
  rw [Y] at A
  exact common R F.cycle t (contraction J W b u A j t h v)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
