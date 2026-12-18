module

public import MandelbrotArea.SurgerySingleDeepHalf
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
# Derivative control from precritical clearance through half the depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


namespace Half
variable (a₀ : Half c m r)
include a₀

public theorem control (s : c ∉ attracting) (o : 0 < r)
    (a : 0 < A) (w : Low c A (p+m)) (u : 0 < R)
    (x : 0 < dist (critical p c) c) (v : 0 < η) (t : η ≤ 1)
    (b : ∀ y, Earlier c m y → η * dist (critical p c) c ≤ dist (critical p c) y)
    (d : 10^6*R ≤ η^2*r)
    (y : ∀ j < m, ‖critical j c‖ ≤ r → 10^4*R ≤ dist (critical p c) c * ‖dyn c j‖) :
    Control c p m A ((η*R)^2) := by
  by_cases h : ∃ i < m, ‖critical i c‖ ≤ r
  · obtain ⟨i,l,g⟩ := h
    exact (a₀.simple s o l g).control a w u x v t l b d (y i l g)
  push Not at h
  have c' : 32*R ≤ r := by
    linarith only [d,u,mul_le_of_le_one_left o.le (pow_le_one₀ v.le t (n:=2))]
  have Y : critical p c ∈ Tube c {y | Earlier c m y} 1 η (dist (critical p c) c) :=
    ⟨by rw [one_mul],fun z l ↦ b z l⟩
  apply from_separated s a (by positivity) x w
  have k : (η*R)^2/4 ≤ (η*R)^2 := by linarith only [sq_nonneg (η*R)]
  refine ⟨fun _ l ↦ k.trans (pow_le_pow_left₀ (by positivity) ?_ _),
    fun i l ↦ k.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  · linarith only [c',u,h _ l,mul_le_of_le_one_left u.le t]
  simpa only [div_one] using earlier_lower v t x Y u (fun _ q ↦ c'.trans (h _ q).le) l

end Half

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
