module

public import MandelbrotArea.SurgeryInnerBridgeTube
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
# Propagating derivative bounds at arbitrarily small displacements
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public theorem flow_product (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1) (a : 0 < ι) (A : ℝ) :
    ∃ B α : ℝ, 1 ≤ B ∧ 0 < α ∧
    ∀ {c x w : ℂ} {m : ℕ} {M d : ℝ}, 0 < M → 0 < d →
      (∀ i k, i+k < m → ι*d*M ≤ ‖critical k c‖^2*‖dyn c i‖) →
      M ≤ ‖deriv ((quad c)^[m]) x‖ → ‖deriv ((quad c)^[m]) x‖ ≤ A*M → w ≠ x →
      (∀ δ : ℝ, 0 < δ → Crossing (Tube x {z | Earlier c m z} K η d) (δ*d) x w) →
      ‖deriv ((quad c)^[m]) w‖ ≤ B*M ∧ InjOn ((quad c)^[m]) (ball w (α*d)) := by
  have p := half_pos e
  have u : η/2 ≤ 1 := by linarith only [v]
  obtain ⟨L,_,h⟩ := tube_product k e v a
  let T := max (Real.exp 10) (max A (L/(η/2)))
  have y : Real.exp 10 ≤ T := le_max_left _ _
  have t : A ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have r : L ≤ T*(η/2) := (div_le_iff₀ p).mp
    (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨B,b,g⟩ := Growth.connected K p y
  obtain ⟨α,j,f⟩ := Growth.connected_inj K p y
  refine ⟨B/(η/2),α, (one_le_div p).mpr (u.trans ((large_one y).trans b)),j,?_⟩
  intro c x w m M d P D U V Z w' X
  let F := fun z ↦ (quad c)^[m] z - (quad c)^[m] x
  have E := iterate_entire c m
  have Y : AnalyticOnNhd ℂ F univ := E.sub analyticOnNhd_const
  have W (z : ℂ) : deriv F z = deriv ((quad c)^[m]) z :=
    ((E z (mem_univ _)).differentiableAt.hasDerivAt.sub_const _).deriv
  have T' := one_pos.trans_le (large_one y)
  have N : Growth.Control F x (η/2*d) (d*M) T := by
    constructor
    · simp only [F,sub_self,norm_zero]; positivity
    rw [W,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) u).trans
      ((mul_le_mul_of_nonneg_left (Z.trans (mul_le_mul_of_nonneg_right t P.le))
        D.le).trans_eq (by ring))
  have G (z) (m' : z ∈ Tube x {z | Earlier c m z} K η d) (y) (q' : y ∈ closedBall z (η/2*d)) :
      Growth.Floor F y (η/2*d) (d*M) T := by
    have I := (h D U P V m' q').trans
      (mul_le_mul_of_nonneg_right r (norm_nonneg (deriv ((quad c)^[m]) y)))
    rw [Growth.Floor,W,sq]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left I D.le).trans_eq (by ring))
      (le_add_of_nonneg_right (norm_nonneg _)) (by positivity) (by positivity)
  have X' := X _ (mul_pos step_pos p)
  rw [mul_assoc] at X'
  have C := g Y (mul_pos D P) D (fun _ b ↦ b.1) X' N G
  have I := f Y (mul_pos D P) D w' (fun _ b ↦ b.1) X' N G
  refine ⟨?_,fun _ m' _ n' h' ↦ I m' n' (congrArg (· - (quad c)^[m] x) h')⟩
  have h' := C.2
  rw [W] at h'
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  exact le_of_mul_le_mul_left (by linarith only [h']) D

public theorem flow (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1) (a : 0 < ι) (A : ℝ) :
    ∃ B α : ℝ, 1 ≤ B ∧ 0 < α ∧
    ∀ {c x w : ℂ} {m : ℕ} {M d : ℝ}, 0 < M → (∀ i ≤ m, M ≤ ‖dyn c i‖) →
      0 < d → (∀ i < m, ι*d ≤ ‖critical i c‖^2) →
      M ≤ ‖deriv ((quad c)^[m]) x‖ → ‖deriv ((quad c)^[m]) x‖ ≤ A*M → w ≠ x →
      (∀ δ : ℝ, 0 < δ → Crossing (Tube x {z | Earlier c m z} K η d) (δ*d) x w) →
      ‖deriv ((quad c)^[m]) w‖ ≤ B*M ∧ InjOn ((quad c)^[m]) (ball w (α*d)) := by
  obtain ⟨B,α,u,p,h⟩ := flow_product k e v a A
  refine ⟨B,α,u,p,?_⟩
  intro c x w m M d P H D U V Z E G
  exact h P D (widen P H U) V Z E G

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
