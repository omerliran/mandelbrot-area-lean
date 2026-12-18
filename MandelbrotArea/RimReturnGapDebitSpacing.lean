module

public import MandelbrotArea.RimReturnGapDebitRatio
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The ratio of the projection radius to the earlier root clearance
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Spacing (c : ℂ) (n : ℕ) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  distance : ∀ j < n, ∀ y, (quad c)^[j] y = 0 → ρ ≤ dist y c

namespace Spacing
variable (sp : Spacing c n ρ)
include sp

public lemma safe (p : 0 < R) (m : i ≤ n) : ball c ρ ⊆ punctures c R ρ i := by
  intro z e
  refine ⟨by linarith only [mem_ball.mp e,p,norm_nonneg c],?_⟩
  intro j a x
  exact (mem_ball.mp e).not_ge (sp.distance _ (a.trans_le m) _ x)

public lemma projected (p : 0 < R) (m : i ≤ n)
    (P : Projection c (punctures c R ρ i) F) : 1 ≤ ‖deriv F 0‖/ρ :=
  (one_le_div sp.positive).mpr (P.lower sp.positive (sp.safe p m))

public lemma reaches (s : c ∉ attracting) (t : Strip c n (i+1) R g) (p : 0 < R)
    (P : Projection c (punctures c R ρ (n-(i+1))) F)
    (e : v ∈ Renorm.disk) (d : g v = c) :
    1 ≤ 4*scaleCost*(‖deriv F 0‖/ρ)*‖v‖ := by
  have a := sp.projected p (Nat.sub_le _ _) P
  have r := sp.positive
  have q := one_pos.trans_le scale_one
  rcases le_total (1/2:ℝ) ‖v‖ with V|V
  · linarith only [
      mul_le_mul_of_nonneg_left V (show 0 ≤ 4*scaleCost*(‖deriv F 0‖/ρ) by positivity),
      one_le_mul_of_one_le_of_one_le scale_one a]
  obtain ⟨w,⟨j,u,l⟩,E⟩ := first_root s i
  have Y := (sp.distance j (u.trans_lt t.before) _ l).trans E
  have Z := cut_size t p r P e d
  rw [← mul_div_assoc,div_mul_eq_mul_div,one_le_div r]
  linarith only [mul_le_mul_of_nonneg_right Y
      (show 0 ≤ (1-‖v‖)^2 by positivity),mul_le_mul_of_nonneg_left Z q.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ 4*(1-‖v‖)^2 by nlinarith only [V]) r.le]

end Spacing

public lemma slope_product (s : c ∉ attracting) (u : Strip c n i R g)
    (w : Strip c n j R f)
    (h : FoldScale.weight c j f * K = FoldScale.weight c i g) :
    ‖deriv (Chronology.terminal c n j f) 0‖ = ‖deriv (Chronology.terminal c n i g) 0‖ * K := by
  have E : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (no_short_of_out s j).nonzero
  have v : 0 < FoldScale.weight c j f := div_pos E w.positive
  apply mul_right_cancel₀ v.ne'
  rw [w.final_slope,mul_assoc,mul_comm K,h,u.final_slope]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
