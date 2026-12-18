module

public import MandelbrotArea.FiniteDiameters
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two shrinking estimates for a univalent segment

First shrink the target scale uniformly over every inverse depth,
using a finite set of escaping points close to the Julia set.
Then fix a scale and use a single escaping point to obtain shrinking
as the inverse depth increases.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

public theorem prezero (h : InfiniteReturns c) (a : (quad c)^[n] x = 0) :
    x ∈ frontier (body c) := by
  have j := h.exceptional_mem.1
  have k := (body_iff j).mp (origin j)
  have w : value c x ^ 2^n = 1 := by
    rw [← value_iter,point,a,k]
  have u := (body_iff j).mpr (lt_or_eq_of_le (value_le c x) |>.resolve_left
    fun l ↦ (pow_lt_one₀ (value_pos c x).le l (show (2:ℕ)^n ≠ 0 by positivity)).ne w)
  exact ⟨subset_closure u,fun t ↦ (on_julia h).2
    (a ▸ (show (quad c)^[n] x ∈ interior (body c) from interior_forward t n))⟩

public lemma regular_bound (v : Pullback c 0 n r g) (h : S ⊆ g '' closedBall 0 (1/64))
    (b : ‖deriv g 0‖ < 8*ε) : Narrow S ε := by
  have j (x) (l : x ∈ S) : 32*dist x (g 0) ≤ ‖deriv g 0‖ := by
    obtain ⟨u,m,rfl⟩ := h l
    exact short_growth v.ana v.inj (mem_closedBall_zero_iff.mp m)
  intro x a y t
  linarith [j _ a,j _ t,dist_triangle_right x y (g 0),norm_nonneg (deriv g 0)]

public theorem regular_small (h : InfiniteReturns c) (p : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ R ≤ η, ∀ n S, RegularPart c R n S → Narrow S ε := by
  obtain ⟨U,o,s,w⟩ := shelter_all h.exceptional_mem.1 p
  obtain ⟨r,b,j⟩ := Metric.isOpen_iff.mp o _ (s (origin h.exceptional_mem.1))
  refine ⟨r/128,by positivity,fun R a n S k ↦ ?_⟩
  obtain ⟨d,g,_,l,v,t⟩ := k
  have m : (quad c)^[n] (g 0) = 0 := by simpa using v.solves 0 Charts.center_mem
  obtain ⟨z,e,u⟩ := w _ (prezero h m)
  have f : z ∉ g '' disk := by
    rintro ⟨x,y,rfl⟩
    exact u n (j (ball_subset_ball (by linarith : d ≤ r) ((plain v).target y)))
  have H := not_lt.mp (fun t ↦ f (koebe_quarter v.ana v.inj (mem_ball.mpr t)))
  exact regular_bound v t (by linarith [mem_ball.mp e])

public theorem regular_deep (h : InfiniteReturns c) (p : 0 < R) (b : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, RegularPart c R n S → Narrow S ε := by
  obtain ⟨w,m,v⟩ := escape_near (on_julia h) p
  have a := h.exceptional_mem.1
  filter_upwards [(Recurrence.region a).large a v (16*(128*R/ε)) (by positivity)] with n j S k
  obtain ⟨d,g,l,u,t,e⟩ := k
  obtain ⟨z,_,f,q⟩ := t.locate (v:=w) (by linarith [mem_ball.mp m])
  have y : 128*R/ε < ‖mulAt c (g 0) n‖ := lt_of_mul_lt_mul_left ((j _ f).trans_le q) (by norm_num)
  have w := lt_of_mul_lt_mul_left ((t.slope Charts.center_mem).le.trans_lt
    (u.trans_lt ((div_lt_iff₀ b).mp y))) (norm_nonneg _)
  exact regular_bound t e (by linarith)

end
end MandelbrotArea.Periods.Renorm.Contraction
