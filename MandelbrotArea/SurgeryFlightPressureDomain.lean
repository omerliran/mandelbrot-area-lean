module

public import MandelbrotArea.SurgeryFlightPressureSaturate
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Regular patches meeting both branches over the critical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}

public lemma patch (a : Family G K) (i : ‖p‖ < 1) (z : G p = 0)
    (m : v ≠ 0) (o : IsOpen U) (u : Dense U) (r : 0 < ρ) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ ball 0 1 ∧
      ∀ y ∈ V, v*y ∈ U ∧ ∀ x : ℂ, x^2 = G y → 0 < ‖x‖ ∧ ‖x‖ < ρ := by
  have p₀ := mem_ball_zero_iff.mpr i
  have h := (a.analytic _ p₀).continuousAt
  have t : ball (0:ℂ) 1 ∩ G ⁻¹' ball 0 (ρ^2) ∈ 𝓝 p :=
    inter_mem (isOpen_ball.mem_nhds p₀) (h (by rw [z]; exact ball_mem_nhds _ (by positivity)))
  obtain ⟨η,d,T⟩ := Metric.mem_nhds_iff.mp t
  let W := ball p η \ {p}
  have A : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  have B : W.Nonempty := by
    by_contra y
    have C : ball p η ⊆ {p} := by
      intro x l
      exact by_contra fun e ↦ y ⟨x,l,e⟩
    exact (infinite_of_mem_nhds _ (ball_mem_nhds p d)) ((finite_singleton p).subset C)
  have Q : ((fun w : ℂ ↦ w/v) ⁻¹' W).Nonempty := by
    obtain ⟨x,q⟩ := B
    exact ⟨x*v,show x*v/v ∈ W by rwa [mul_div_cancel_right₀ _ m]⟩
  obtain ⟨w,l,k⟩ := u.inter_open_nonempty _ (A.preimage (continuous_id'.div_const v)) Q
  refine ⟨W ∩ (fun x ↦ v*x) ⁻¹' U,
    A.inter (o.preimage (continuous_const.mul continuous_id')),
    ⟨w/v,l,show v*(w/v) ∈ U by rwa [mul_div_cancel₀ _ m]⟩,
    fun _ t ↦ (T t.1.1).1,?_⟩
  intro y f
  refine ⟨f.2,?_⟩
  intro x e
  obtain ⟨l,k⟩ := T f.1.1
  have j : ‖x‖^2 < ρ^2 := by
    rw [← norm_pow,e]
    exact mem_ball_zero_iff.mp k
  refine ⟨norm_pos_iff.mpr ?_,lt_of_pow_lt_pow_left₀ 2 r.le j⟩
  intro b
  rw [b,zero_pow (by decide),← z] at e
  exact f.1.2 (a.injective l p₀ e.symm)

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
