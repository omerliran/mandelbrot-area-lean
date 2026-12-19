module

public import MandelbrotArea.BackwardUniform
public import MandelbrotArea.QuadFlightLanding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A one-sided cost for adding a puncture to a lifted disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public lemma narrow (p : Projection c U F) (r : S ⊆ U) : Projection c S F :=
  ⟨p.ana,p.at_zero,fun f h e m ↦ p.lifts f h e (m.mono_right r)⟩

public lemma price (p : Projection c U F) (h : Sheet g)
    (m : MapsTo g disk U) (d : v ∈ disk) (e : g v = c) :
    ∃ G : ℂ → ℂ, Projection c (U \ {g 0}) G ∧
      ‖deriv G 0‖ ≤ ‖deriv F 0‖*(1-Punctured.loss v/32) := by
  have t := mem_ball_zero_iff.mp d
  obtain ⟨H,b,w⟩ := p.lifts _ (h.shifted t).ana (by rw [comp_apply,mobius_zero,e])
    (m.comp (mapsTo_mobius t))
  have r := w v d
  rw [comp_apply,mobius_self] at r
  obtain ⟨z,q⟩ := IsAlgClosed.exists_pow_nat_eq (H v) (by decide : 0 < (2:ℕ))
  have j : ‖z^2‖ < (1+‖v‖)/2 := by rw [q];linarith only [b.shrink d,t]
  obtain ⟨y,o⟩ := Punctured.progress (by positivity) (by linarith only [t]) j
  obtain ⟨u,a⟩ := (narrow p (show U \ {g 0} ⊆ U from sdiff_subset)).descend y (by
    rw [q,r];simp)
  refine ⟨_,u,?_⟩
  rw [a]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold Punctured.loss
  linarith only [o]

public lemma compare (p : Projection c U G) (h : AnalyticOnNhd ℂ F disk)
    (m : MapsTo F (ball 0 t) U) (e : F 0 = c) (d : 0 < t) (r : t < 1) :
    t*‖deriv F 0‖ ≤ ‖deriv G 0‖ := by
  let s := fun z : ℂ ↦ (t:ℂ)*z
  have a : MapsTo s disk (ball 0 t) := by
    intro z v
    unfold s
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg d.le]
    exact mul_lt_of_lt_one_right d (mem_ball_zero_iff.mp v)
  have b : MapsTo s disk disk := a.mono_right (ball_subset_ball r.le)
  have j : AnalyticOnNhd ℂ (F ∘ s) disk := fun _ v ↦
    (h _ (b v)).comp (analyticAt_const.mul analyticAt_id)
  obtain ⟨g,k,w⟩ := p.lifts _ j (by simp [s,e]) (m.comp a)
  have D := (p.ana _ (k.into origin)).differentiableAt.hasDerivAt.comp 0
    (k.ana 0 origin).differentiableAt.hasDerivAt
  have V := (h _ (b origin)).differentiableAt.hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ))
  have y := congrArg norm (D.unique (V.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z v using w z v)))
  rw [k.zero,mul_one,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg d.le,
    show s 0 = 0 by simp [s]] at y
  rw [mul_comm,← y]
  exact mul_le_of_le_one_right (norm_nonneg _) k.slope

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
