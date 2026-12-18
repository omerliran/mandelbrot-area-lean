module

public import MandelbrotArea.ShapeQuadratic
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The quadratic approximation on any fixed pair of rescaled disks

The parameter coordinate uses the complex multiplier derivative at
the center. The dynamical coordinate uses the last derivative before
return at the current parameter.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def phase (H : ↑components) (x y : ℂ) :=
  dyn x (period H-1)*y

public structure Model (H : ↑components) (L ε : ℝ) : Prop where
  positive : 0 < ε
  derivative : ∀ x, ‖coord H x‖ ≤ L → ‖dyn x (period H)-coord H x‖ ≤ ε
  approx : ∀ x, ‖coord H x‖ ≤ L → ∀ y, ‖phase H x y‖ ≤ L →
    ‖phase H x ((quad x)^[period H] y) - phase H x y ^ 2 - coord H x / 2‖ ≤ ε ∧
    ‖mulAt x y (period H)-2*phase H x y‖ ≤ ε

public theorem model (o : 0 < ε) (l : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → Model H L ε := by
  let η := ε/(2*(1+L)^2)
  have y : 0 < η := by unfold η; positivity
  let T := 1+L^2+3*L^2/η+L+ε
  have p : 0 < T := by unfold T; positivity
  have v : L^2 < T := by
    unfold T; linarith only [l,o,show 0 < 3*L^2/η by positivity]
  have t : 3*L^2 ≤ η*T := by
    have b : 3*L^2/η ≤ T := by unfold T; linarith only [l,o,sq_nonneg L]
    linarith only [(div_le_iff₀ y).mp b]
  have i : L+ε ≤ 2*T := by
    unfold T; linarith only [l,o,sq_nonneg L,show 0 < 3*L^2/η by positivity]
  have b₀ : 2*η*L ≤ ε ∧ 2*η*L^2 ≤ ε := by
    have k : 2*η*(1+L)^2 = ε := by unfold η; field_simp
    constructor <;> nlinarith only [k,y,mul_pos y l,mul_nonneg y.le (sq_nonneg L)]
  obtain ⟨B,h,g,m⟩ := linear o l
  obtain ⟨C,c,j⟩ := clearance (show 0 < 1000*T by positivity)
  refine ⟨max B C,lt_of_lt_of_le c (le_max_right _ _),?_⟩
  intro H R w k
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp k
  have q := m w k₁
  refine ⟨o,q,?_⟩
  intro x hx z hz
  have r := small hx (g.trans k₁)
  have n : period H-1+1 = period H := Nat.sub_add_cancel (period_pos H)
  have x' : x ∈ ball (central H).val (8*R) :=
    mem_ball.mpr (by linarith only [r,positive w])
  have f : ‖dyn x (period H-1+1)‖ ≤ 2*T := by
    rw [n]
    exact (norm_le_norm_sub_add _ (coord H x)).trans (by linarith only [hx,i,q x hx])
  have z' := scaled (norm_pos_iff.mpr (dyn_before_return (w.free x x'))) p y f
    (fun a ha ↦ (j w k₂ x r a ha).le) hz v t
  rw [n] at z'
  refine ⟨?_,z'.2.trans b₀.1⟩
  have e : dyn x (period H-1)*critical (period H-1) x = dyn x (period H)/2 := by
    have b := dyn_succ x (period H-1)
    rw [n] at b
    linear_combination -b/2
  let U := phase H x ((quad x)^[period H] z) - phase H x z ^ 2
  have e' : ‖U - dyn x (period H)/2‖ ≤ η*L^2 := by rw [← e]; exact z'.1
  have d := norm_add_le (U-dyn x (period H)/2) ((dyn x (period H)-coord H x)/2)
  rw [show U-dyn x (period H)/2+(dyn x (period H)-coord H x)/2 = U-coord H x/2 by ring,
    norm_div,Complex.norm_two] at d
  exact d.trans (by linarith only [q x hx,b₀.2,e'])

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
