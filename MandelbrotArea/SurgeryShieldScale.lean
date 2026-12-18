module

public import MandelbrotArea.SurgeryDepthPeriod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Conformal scale at the attracting periodic point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

public theorem origin (d : Capture.Large c p n g U) (h : 1/32 ≤ ‖mulAt c p (n+1)‖) :
    (1-‖mulAt c p (n+1)‖)^2 * ‖p‖ ≤ 16 * ‖deriv g 0‖ := by
  have s := d.phase.multiplier_lt
  obtain ⟨a,u,_⟩ := Horizon.slight (sub_pos.mpr s) (sub_le_self 1 (norm_nonneg _))
  have y := mul_le_of_le_one_right a.le s.le
  obtain ⟨E,W,φ,ψ,w,b,t,l⟩ := d.phase.almost_in (lt_add_of_pos_right (1:ℝ) a)
    (by linarith only [s,u,y])
  obtain ⟨f,o,m,r,k⟩ := b.transition
  have v : Horizon.Model c p n E W φ ψ f w := ⟨b,o,m,r,k,l,s,h⟩
  obtain ⟨F,q,e,j⟩ := rebase b.source b.inside
  have z : MapsTo ((quad c)^[n+1]) E W := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := b.source.bij.surjOn hx
    rw [b.equation _ hz]
    exact b.target.bij.mapsTo (disk_square hz)
  have B := d.bound F E ⟨q,e.trans b.src,z.mono_right b.nested,
    fun _ h ↦ (Approaches.back 1).mp (t _ (z h))⟩
  rw [j] at B
  have i := mem_ball_zero_iff.mp b.inside
  have J := (Univalent.reverse_growth b.source.analytic b.source.bij.injOn i).1
  rw [b.center,b.src,zero_sub,norm_neg] at J
  have V := v.upper_w
  have Y := V.trans (Fringe.defect i).1
  have H := mul_le_mul_of_nonneg_right V (norm_nonneg p)
  have K := mul_le_mul_of_nonneg_right Y (norm_nonneg (deriv φ w))
  linarith only [B,K,mul_le_mul_of_nonneg_left (H.trans J) (sub_nonneg.mpr s.le)]

end Shield

end
end MandelbrotArea.Periods.Surgery
