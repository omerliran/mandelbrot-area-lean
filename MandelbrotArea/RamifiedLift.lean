module

public import MandelbrotArea.RamifiedBand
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
# A marked landing over a parameter disk with one possible collision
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

@[expose] public def atStep (f g : ℂ → ℂ) (j : ℕ) (x : ℂ) :=
  (quad (f x))^[j] (g x)

@[expose] public def slope (f g : ℂ → ℂ) (j : ℕ) (x : ℂ) :=
  mulAt (f x) (g x) j

@[expose] public def comparable (c z : ℂ) (n : ℕ) (B : ℝ) :=
  ∀ j < n, ‖z‖ ≤ B * ‖(quad c)^[j] z‖

public structure Lift (f g : ℂ → ℂ) (n : ℕ) : Prop where
  param : AnalyticOnNhd ℂ f (ball 0 8)
  ana : AnalyticOnNhd ℂ g (ball 0 8)
  ends : ∀ u ∈ ball (0:ℂ) 8, (quad (f u))^[n] (g u) = 0
  reg : ∀ u ∈ zone, slope f g n u ≠ 0

public lemma zone_in (t : u ∈ zone) : u ∈ ball (0:ℂ) 8 := mem_ball_zero_iff.mpr t.2

namespace Lift
variable (h : Lift f g n)
include h

public lemma step_ana (j : ℕ) : AnalyticOnNhd ℂ (atStep f g j) (ball 0 8) := by
  induction j with
  | zero => exact h.ana
  | succ j ih =>
    intro u t
    rw [show atStep f g (j+1) = (fun x ↦ (atStep f g j x)^2 + f x) by
      funext x; rw [atStep,iterate_succ_apply',quad]; rfl]
    exact ((ih u t).pow 2).add (h.param u t)

public lemma slope_ana (j : ℕ) : AnalyticOnNhd ℂ (slope f g j) (ball 0 8) := by
  induction j with
  | zero => exact fun _ _ ↦ analyticAt_const
  | succ j ih =>
    intro u t
    rw [show slope f g (j+1) = (fun x ↦ 2 * atStep f g j x * slope f g j x) by
      funext x; rw [slope,mulAt_step]; rfl]
    exact (analyticAt_const.mul (h.step_ana _ _ t)).mul (ih _ t)

public lemma away (t : u ∈ zone) (l : j < n) : atStep f g j u ≠ 0 :=
  point_nonzero (h.reg _ t) j l

public lemma start (t : u ∈ zone) (l : 0 < n) : g u ≠ 0 := h.away t l

public lemma distinct (t : u ∈ zone) (l : 0 < j) (m : j < n) : atStep f g j u ≠ g u := by
  intro e
  apply h.away t (show n-j < n by omega)
  unfold atStep at e
  have b := h.ends _ (zone_in t)
  rw [← Nat.sub_add_cancel m.le,iterate_add_apply,e] at b
  exact b

public lemma ratio (v : 0 < j) (l : j < n) :
    AnalyticOnNhd ℂ (fun x ↦ atStep f g j x / g x) zone ∧
    (∀ x ∈ zone, atStep f g j x / g x ≠ 0) ∧ (∀ x ∈ zone, atStep f g j x / g x ≠ 1) :=
  ⟨fun _ t ↦ (h.step_ana _ _ (zone_in t)).div (h.ana _ (zone_in t))
      (h.start t (v.trans l)),
    fun _ t ↦ div_ne_zero (h.away t l) (h.start t (v.trans l)),
    fun _ t e ↦ h.distinct t v l ((div_eq_one_iff_eq (h.start t (v.trans l))).mp e)⟩

end Lift

end
end MandelbrotArea.Periods.Ramified
