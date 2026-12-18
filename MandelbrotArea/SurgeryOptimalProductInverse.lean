module

public import MandelbrotArea.SurgeryOptimalProductSelect
public import MandelbrotArea.RimReturnGapDepth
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
# An inverse with a radius proportional to the selected product
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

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
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath

public theorem Best.inverse (h : Best c n i j L) (s : c ∉ attracting) (v : 1 ≤ L) :
    Backward.Inverse c (critical i c) c i (amount c i j/40000) := by
  have p := positive s i j
  have u : Allowed c (critical i c) i (amount c i j/2) (amount c i j/2) := by
    intro a b w z
    have t := h a b (by omega)
    unfold score at t
    change amount c i j/2 ≤ amount c a b
    apply le_of_mul_le_mul_left _ (one_pos.trans_le v)
    linarith only [dist_triangle (critical a c) (critical i c) (critical n c),t,z,
      le_mul_of_one_le_left p.le v]
  exact LocalProduct.family u le_rfl (by positivity) (by linarith only [p])
    (by rw [dist_self];linarith only [p])

public theorem Best.disk (h : Best c n i j L) (s : c ∉ attracting) (v : 1 ≤ L) :
    ∃ f, Pullback c (critical i c) i (amount c i j/40000) f ∧ f 0 = c ∧
      40000*‖deriv f 0‖ = ‖critical j c‖^2 := by
  obtain ⟨f,F,t⟩ := h.inverse s v
  have z := F.slope Charts.center_mem
  rw [t] at z
  change ‖mulAt c c i‖ * ‖deriv f 0‖ = amount c i j/40000 at z
  have y : ‖mulAt c c i‖ = ‖dyn c i‖ := rfl
  rw [y,amount] at z
  refine ⟨f,F,t,?_⟩
  apply mul_right_cancel₀ (norm_pos_iff.mpr (no_short_of_out s i).nonzero).ne'
  linarith only [z]

public theorem Best.safe (h : Best c n i j L) (s : c ∉ attracting) (v : 1 ≤ L)
    (u : k < i) (e : (quad c)^[k] y = 0) :
    ‖critical j c‖^2 ≤ 160000*dist y c := by
  obtain ⟨f,F,t,l⟩ := h.disk s v
  linarith only [Gap.root_distance F t u e,l]

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
