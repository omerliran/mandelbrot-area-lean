module

public import MandelbrotArea.SurgeryShiftBridgeRate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Transporting upper derivatives along a shifted corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem flow (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1)
    (a : 0 < ι) (l : ι ≤ η/2) (q : ℕ) (A : ℝ) :
    ∃ B α : ℝ, 1 ≤ B ∧ 0 < α ∧
    ∀ {c x w : ℂ} {m J : ℕ} {M d : ℝ}, c ∉ attracting → m < q*(J+1) →
      0 < M → (∀ i ≤ m, M ≤ ‖dyn c i‖) → 0 < d →
      (∀ y, Earlier c J y → 10^126*ι*d ≤ dist y c) →
      dist x c ≤ K*d → ‖deriv ((quad c)^[m]) x‖ ≤ A*M → w ≠ x →
      (∀ δ : ℝ, 0 < δ → Crossing (Tube x (marks c m) K η d) (δ*d) x w) →
      ‖deriv ((quad c)^[m]) w‖ ≤ B*M ∧ InjOn ((quad c)^[m]) (ball w (α*d)) := by
  have p := half_pos e
  have u : η/2 ≤ 1 := by linarith only [v]
  obtain ⟨β,o,h⟩ := rate (by linarith only [k] : 1 ≤ K+1) p u a l q
  let T := max (Real.exp 10) (max A (8*(K+1)/(β*(η/2))))
  have y : Real.exp 10 ≤ T := le_max_left _ _
  have t : A ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have r : 8*(K+1) ≤ T*(β*(η/2)) := (div_le_iff₀ (by positivity)).mp
    (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨B,b,g⟩ := Growth.connected K p y
  obtain ⟨α,j,f⟩ := Growth.connected_inj K p y
  refine ⟨B/(η/2),α, (one_le_div p).mpr (u.trans ((large_one y).trans b)),j,?_⟩
  intro c x w m J M d s L P H D U V Z w' X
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
  have G (z) (m' : z ∈ Tube x (marks c m) K η d) (y) (q' : y ∈ closedBall z (η/2*d)) :
      Growth.Floor F y (η/2*d) (d*M) T := by
    have O := h s L P H D U (by linarith only [V,D] : dist x c ≤ (K+1)*d)
      (expand_tube D v m' q')
    have I : M ≤ T*(η/2)*‖deriv ((quad c)^[m]) y‖ := by
      apply le_of_mul_le_mul_left _ o
      linarith only [O,mul_le_mul_of_nonneg_right r (norm_nonneg (deriv ((quad c)^[m]) y))]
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

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
