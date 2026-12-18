module

public import MandelbrotArea.RaySegments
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# From short segments to whole tails

Cut off a fixed multiplicative range at the outer endpoint.
A fixed iterate sends the rest to a shorter interval measured
in those ranges. The small pullback theorem then controls the
entire remaining segment at once.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma Shrinking.short (h : Shrinking c) (B : ℝ)
    (p : 0 < ε) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ a → u ≤ B*t →
      dist (path c w t) (path c w u) < ε := by
  obtain ⟨n,b⟩ := eventually_atTop.1
    (Shrinking.annulus h (by norm_num : (0:ℝ) < 1/2) B p)
  have A : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  refine ⟨1/2^n,by positivity,one_div_le_one_div_of_le one_pos A |>.trans
    (by norm_num),?_⟩
  intro w k t u v l q g
  have D := le_one_div v (one_pos.trans_le A) |>.mp (l.trans q)
  obtain ⟨m,f,d⟩ := exists_nat_pow_near (A.trans D) (by norm_num : (1:ℝ) < 2)
  have r : n ≤ m := Nat.lt_succ_iff.mp
    ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (D.trans_lt d))
  have F := (le_div_iff₀ v).mp f
  have T := (div_lt_iff₀ v).mp d
  rw [pow_succ'] at T
  apply b m r w k t u (by linarith) l
  have M : 0 < B := pos_of_mul_pos_left ((v.trans_le l).trans_le g) v.le
  calc
    _ ≤ 2^m * (B*t) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = B*(2^m*t) := by ring
    _ ≤ B := mul_le_of_le_one_right M.le F

public lemma Shrinking.long (h : Shrinking c) (p : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ a →
      dist (path c w t) (path c w u) < ε := by
  obtain ⟨δ,d,F⟩ := h.compact (value_compact c (Real.exp_pos (-1)))
  let r := min ε δ
  have g : 0 < r := lt_min p d
  obtain ⟨n,v,H⟩ := F.pull (half_pos g)
  let B : ℝ := 2^n
  have l : 1 < B := one_lt_pow₀ (by norm_num) v.ne'
  have D := one_pos.trans l
  obtain ⟨a,y,k,Q⟩ := Shrinking.short h B (half_pos g)
  have I (m : ℕ) : ∀ w : ℂ, ‖w‖ = 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ a →
      u ≤ B^m*t → dist (path c w t) (path c w u) < r := by
    induction m with
    | zero =>
      intro w _ t u _ z _ j
      rw [pow_zero,one_mul] at j
      rwa [le_antisymm z j,dist_self]
    | succ m ih =>
      intro w hw t u ht z ha j
      by_cases f : u ≤ B*t
      · exact (Q w hw t u ht z ha f).trans (half_lt_self g)
      have i : t ≤ u/B := (le_div_iff₀ D).mpr (by rw [mul_comm]; exact (not_le.mp f).le)
      have hu := ht.trans_le z
      have b : u/B ≤ u := div_le_self hu.le l.le
      let W := w^(2^n:ℕ)
      have E : path c W u ∈ {x | Real.exp (-1) ≤ value c x} := by
        change Real.exp (-1) ≤ value c _
        rw [path_value h.mem (elevated hw n) hu]
        exact Real.exp_le_exp.mpr (neg_le_neg (ha.trans k))
      have A : MapsTo (fun z ↦ point c z n) (path c w '' Icc t (u/B))
          (ball (path c W u) δ) := by
        rintro _ ⟨s,⟨a',q⟩,rfl⟩
        dsimp only
        rw [path_iter h.mem hw (ht.trans_le a'),mem_ball]
        have J : B*s ≤ u := by rw [mul_comm]; exact (le_div_iff₀ D).mp q
        have L : u ≤ B^m*(B*s) := by
          rw [pow_succ,mul_assoc] at j
          exact j.trans (by gcongr)
        exact (ih W (elevated hw n) (B*s) u (mul_pos D (ht.trans_le a'))
          J ha L).trans_le (min_le_right _ _)
      have Z := H _ E _ (isPreconnected_Icc.image _ (path_on h.mem hw ht)) A
        _ (mem_image_of_mem _ (left_mem_Icc.mpr i))
        _ (mem_image_of_mem _ (right_mem_Icc.mpr i))
      have P := Q w hw (u/B) u (div_pos hu D) b ha (by rw [mul_div_cancel₀ _ D.ne'])
      exact (dist_triangle _ (path c w (u/B)) _).trans_lt (by linarith)
  refine ⟨a,y,fun w hw t u ht z ha ↦ ?_⟩
  obtain ⟨m,s⟩ := pow_unbounded_of_one_lt (u/t) l
  exact (I m w hw t u ht z ha ((div_lt_iff₀ ht).mp s).le).trans_le (min_le_left _ _)

public lemma short (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (B : ℝ)
    (p : 0 < ε) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ a → u ≤ B*t →
      dist (path c w t) (path c w u) < ε :=
  Shrinking.short (finite_shrinking h e) B p

public lemma long (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (p : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℂ, ‖w‖ = 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ a →
      dist (path c w t) (path c w u) < ε :=
  Shrinking.long (finite_shrinking h e) p

end
end MandelbrotArea.Periods.Renorm.Julia
