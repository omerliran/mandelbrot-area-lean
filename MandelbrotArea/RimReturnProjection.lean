module

public import MandelbrotArea.FullPullCoverage
public import MandelbrotArea.FiniteAvoidance
public import MandelbrotArea.TargetChart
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
# A target disk retained after small losses of conformal radius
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

public lemma projection_upper (l : Projection c S G) (t : f 0 = c)
    (p : AnalyticOnNhd ℂ f Renorm.disk) (q : MapsTo f Renorm.disk S) :
    ‖deriv f 0‖ ≤ ‖deriv G 0‖ := by
  obtain ⟨g,a,e⟩ := l.lifts f p t q
  have b := (l.ana _ (a.into origin)).differentiableAt.hasDerivAt.comp 0
    (a.ana 0 origin).differentiableAt.hasDerivAt
  have y := b.unique ((p _ origin).differentiableAt.hasDerivAt.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z mz using e z mz))
  rw [a.zero] at y
  rw [← y,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) a.slope

public theorem covers_disk (p : 0 < R) (l : 0 < r) (u : r < 1)
    (a : AnalyticOnNhd ℂ f Renorm.disk) (z : f 0 = 0)
    (m : MapsTo f Renorm.disk (ball 0 R))
    (b : R*(1-(1-r)^2/8) < ‖deriv f 0‖) :
    ball 0 (r*R) ⊆ f '' Renorm.disk := by
  have y : f '' Renorm.disk ⊆ ball 0 R := m.image_subset
  have h := Punctured.initial p y
  intro x hx
  by_contra k
  obtain ⟨w,d⟩ := Ramified.root 0 (x/(R:ℂ))
  rw [quad,add_zero] at d
  have j : (0:ℂ)+(R:ℂ)*w^2 = x := by
    rw [d,zero_add,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  have t : ‖w^2‖ < r := by
    rw [d,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p]
    exact mem_ball_zero_iff.mp hx
  obtain ⟨e,g⟩ := Punctured.progress l u t
  obtain ⟨q,s⟩ := h.descend e (by rw [j];exact k)
  apply b.not_ge
  refine (projection_upper q z a (mapsTo_image _ _)).trans ?_
  rw [s,(((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add 0).deriv,
    mul_one,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact mul_le_mul_of_nonneg_left g p.le

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
