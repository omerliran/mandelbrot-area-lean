module

public import MandelbrotArea.RimReturnChartDisk
public import MandelbrotArea.RimReturnExteriorMass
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
# Transfer from a disk avoiding itself up to its first visit to a target
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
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
namespace Chart
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}

open Ramified.Landing.FullPull.Exterior

/-- The time may vary on the source. The orbit may overlap itself after
departure, provided it does not visit the source before the target. -/
public theorem dispatch (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet S) (q : MeasurableSet E)
    (d : S ⊆ ball (0:ℂ) 4) (f : E ⊆ ball (0:ℂ) 4)
    (g : ∀ z ∈ S, ∃ k : ℕ, 0 < k ∧ (quad c)^[k] z ∈ E ∧
      ∀ i, 0 < i → i ≤ k → (quad c)^[i] z ∉ S) :
    (∫ z in S, ‖F z‖) ≤ (∫ z in E, ‖F z‖) + X := by
  have j := Exterior.Sweep.sweep e b (m.union q) (union_subset d f) m subset_union_left
  have t : Exterior.Sweep.source c (S ∪ E) S ⊆ E := by
    intro z a
    rcases a.1 with u|u
    · obtain ⟨i,p,h,l⟩ := Exterior.Sweep.first a
      obtain ⟨k,r,v,w⟩ := g z u
      rcases le_or_gt i k with x|x
      · exact (w i p x h).elim
      exact (l k r x (Or.inr v)).elim
    exact u
  have u := Exterior.Sweep.mono b.integrable t
  rw [Exterior.Sweep.exact_mass (t.trans f),Exterior.Sweep.exact_mass f] at u
  exact j.trans (add_le_add_left u _)

/-- A fixed relative disk about zero avoids all its first k+1 images.
The terminal disk of a weak visit can be arbitrarily smaller. -/
public theorem dispatch_disk (Ω : FlightWindow.Source c k r R A B δ)
    (l : i ≤ k) (b : Budget c 0 F X)
    (j : ‖dyn c (i+1)‖ < ε) (e : ε ≤ 1/2) :
    (∫ z in ball (0:ℂ) (r/(256*A)), ‖F z‖) ≤
      (∫ z in ball (critical i c) (ε*r), ‖F z‖) + X := by
  have r₀ := Ω.pos
  have a := Ω.norm
  have a₀ := one_pos.trans_le a
  have s := Ω.returns.exceptional_mem.1
  have v : r ≤ 2 := Ω.final ▸ critical_bound s k
  have d : r/(256*A) ≤ r/256 :=
    div_le_div_of_nonneg_left r₀.le (by norm_num) (by linarith only [a])
  apply dispatch (c:=c) (critical_bound s 0) b measurableSet_ball measurableSet_ball
    (ball_subset_ball (by linarith only [v,d]))
    (ball_subset_ball' (by
      rw [dist_zero_right]
      linarith only [critical_bound s i,v,mul_le_mul_of_nonneg_right e r₀.le]))
  intro z t
  have u : quad c z ∈ ball c (R/128) := by
    rw [mem_ball,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    have f := (mem_ball_zero_iff.mp t).trans_le d
    have g : ‖z‖*(256*A) < r := (lt_div_iff₀ (by positivity)).mp (mem_ball_zero_iff.mp t)
    apply lt_of_mul_lt_mul_left _ a₀.le
    linarith only [Ω.scale,mul_lt_mul_of_pos_right g r₀,
      mul_le_mul_of_nonneg_left f.le (show 0 ≤ ‖z‖*(256*A) by positivity),
      mul_pos a₀ Ω.clear.pos]
  refine ⟨i+1,Nat.succ_pos _,?_,?_⟩
  · rw [mem_ball,iterate_succ_apply]
    exact (Ω.weak l le_rfl u).trans_lt (mul_lt_mul_of_pos_right j r₀)
  rintro (_|m) p w h
  · omega
  have h₀ := (lt_div_iff₀ (by positivity : 0 < 256*A)).mp (mem_ball_zero_iff.mp h)
  rw [iterate_succ_apply] at h₀
  have x := (Nat.le_of_succ_le_succ w).trans l
  linarith only [Ω.earlier m x,h₀,mul_le_mul_of_nonneg_left
    (Ω.comparable x u).1 a₀.le,r₀]

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
