module

public import MandelbrotArea.RimReturnExteriorHop
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Inverting around the full model annulus without moments
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

namespace Free
open Lift (Sheet Disk change state_ne stretch_ge scale)
open Lift.Window (available absolute from_sheet steps Tiny inside aperture inner_disk
  disk_same extend_center tiny radius same candidate window)

public theorem walk (p : 0 < d) (u : 1 ≤ A) (v : 1 ≤ A*d) (N : ℕ) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {b : ℕ → ℂ},
      0 < n → Disk (model n) c r g univ →
      (∀ i ≤ N, b i ∈ ball (0:ℂ) r ∧ d ≤ ‖b i‖ ∧ ‖b i‖ ≤ A) →
      (∀ i < N, dist (b (i+1)) (b i) < ‖b i‖/2) →
      Contacts.Deep (g (b 0)) n L →
      available n (g (b N)) d := by
  induction N with
  | zero =>
    obtain ⟨L,l,h⟩ := hop u (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) one_pos
    refine ⟨L,l,?_⟩
    intro c n r g b t k o _ a
    obtain ⟨z,h₀,h₁⟩ := o 0 le_rfl
    rw [← k.right _ z] at h₀ h₁
    obtain ⟨f,x⟩ := h t (absolute u v h₀ h₁) a
    have q := x.restrict (show d/2 ≤ 1/2*‖model n (g (b 0))‖ by linarith only [h₀])
    exact ⟨f,q.analytic,mapsTo_univ _ _,q.left,q.right⟩
  | succ N ih =>
    obtain ⟨T,a,k⟩ := ih
    obtain ⟨L,l,h⟩ := hop u (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (show 0 < T by linarith only [a])
    refine ⟨L,l,?_⟩
    intro c n r g b t f o q y
    obtain ⟨u₀,h₀,h₁⟩ := o 0 (Nat.zero_le _)
    have s := f.right _ u₀
    rw [← s] at h₀ h₁
    obtain ⟨g',x⟩ := h t (absolute u v h₀ h₁) y
    have k₀ := o 1 (by omega)
    have v₀ : dist (b 1) (b 0) < 1/2*‖model n (g (b 0))‖ := by
      rw [s,one_div,inv_mul_eq_div]
      exact q 0 (by omega)
    have e := from_sheet f u₀ (by have := p.trans_le h₀; positivity) x k₀.1 v₀
    have j₀ := x.range (show b 1 ∈ ball (model n (g (b 0))) (1/2*‖model n (g (b 0))‖)
      from mem_ball.mpr (by rw [s]; rw [s] at v₀; exact v₀))
    rw [← e] at j₀
    exact k (b:=fun i ↦ b (i+1)) t f (fun i l ↦ o (i+1) (by omega))
      (fun i l ↦ q (i+1) (by omega)) j₀

public theorem around (p : 0 < d) (u : 1 ≤ A) (v : 1 ≤ A*d) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {x z : ℂ},
      0 < n → Disk (model n) c r g univ → d ≤ ‖x‖ → ‖x‖ ≤ ‖z‖ → ‖z‖ < r → r ≤ A →
      Contacts.Deep (g x) n L → available n (g z) d := by
  obtain ⟨N,l⟩ := exists_nat_gt (8*(A/d+4))
  have t : 0 < N := by
    have := one_pos.trans_le u
    exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) l)
  obtain ⟨L,i,k⟩ := walk p u v N
  refine ⟨L,i,?_⟩
  intro c n r g x z y h b a e o q
  obtain ⟨f,l₀,l₁,l₂,l₃⟩ := steps p b a (e.le.trans o) t l.le
  have f₀ (i) (j : i ≤ N) : f i ∈ ball (0:ℂ) r ∧ d ≤ ‖f i‖ ∧ ‖f i‖ ≤ A := by
    obtain ⟨l,u⟩ := l₂ i j
    exact ⟨mem_ball_zero_iff.mpr (u.trans_lt e),b.trans l,u.trans (e.le.trans o)⟩
  rw [← l₀] at q
  rw [← l₁]
  exact k y h f₀ l₃ q

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
