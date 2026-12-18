module

public import MandelbrotArea.SurgeryMovingProductGain
public import MandelbrotArea.RimReturnGapVisitCenter
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Propagating the prefix derivative along an accessible corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace AdaptiveProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking MovingProduct

public theorem move (K : ℝ) (o : 0 < η) (v : η ≤ 1) (k : 8*η < ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {d : ℝ} {S : Set ℂ} {f : ℂ → ℂ},
      0 < d → (∀ z ∈ S, dist z c ≤ K*d) → Growth.Crossing S (η*d) c x →
      AnalyticOnNhd ℂ f univ →
      (∀ z, Growth.Crossing S (η*d) c z → InjOn f (ball z (ι*d))) →
      dist (f x) (f c) ≤ C*d*‖deriv f c‖ ∧ ‖deriv f x‖ ≤ C*‖deriv f c‖ := by
  obtain ⟨N,a⟩ := Contacts.capacity K o
  refine ⟨3^(2*N+1),one_le_pow₀ (by norm_num),?_⟩
  intro c x d S f t h q l u
  let P := fun (n : ℕ) (z : ℂ) ↦ Growth.Crossing S (η*d) c z ∧
    dist (f z) (f c) ≤ 3^n*d*‖deriv f c‖ ∧ ‖deriv f z‖ ≤ 3^n*‖deriv f c‖
  suffices r : P (2*N+1) x from r.2
  apply Growth.propagate (P:=P) a t h q
  · exact ⟨fun _ p _ ↦ p,by rw [dist_self];positivity,by rw [pow_zero,one_mul]⟩
  · intro i z y
    refine ⟨y.1,?_,?_⟩
    · rw [pow_succ]
      linarith only [y.2.1,mul_nonneg (by positivity : 0 ≤ (3:ℝ)^i*d) (norm_nonneg (deriv f c))]
    rw [pow_succ]
    linarith only [y.2.2,norm_nonneg (deriv f z)]
  intro i z m w p b y
  have g : 8*dist w z < ι*d := by
    rw [dist_comm]
    linarith only [b,mul_lt_mul_of_pos_right k t]
  have r : dist w z ≤ d := (by rw [dist_comm];exact b : dist w z ≤ η*d).trans
    (mul_le_of_le_one_left t.le v)
  obtain ⟨U,V⟩ := physical_growth (l.mono (subset_univ _)) (u z y.1) g
  refine ⟨fun Q e j ↦ j z m w p b (y.1 Q e j),?_,?_⟩
  · rw [pow_succ]
    linarith only [dist_triangle (f w) (f z) (f c),y.2.1,U,
      mul_le_mul r y.2.2 (norm_nonneg _) t.le]
  rw [pow_succ]
  linarith only [V,y.2.2,norm_nonneg (deriv f z)]

end AdaptiveProduct

end
end MandelbrotArea.Periods.Surgery
