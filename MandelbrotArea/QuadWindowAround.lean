module

public import MandelbrotArea.QuadWindowWalk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
# Uniform local branches on the annular part of a partially lifted disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
public theorem around (m : 0 < B) (p : 0 < d) (u : 1 ≤ A) (v : 1 ≤ A*d)
    (w : 0 < η) (j : η ≤ 1/2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {x z : ℂ},
      0 < n → Disk (model n) c r g univ → d ≤ ‖x‖ → ‖x‖ ≤ ‖z‖ → ‖z‖ < r → r ≤ A →
      Contacts.Deep (g x) n L → reserve (g x) n (4*η) ≤ B → available n (g z) d := by
  obtain ⟨N,l⟩ := exists_nat_gt (8*(A/d+4))
  have t : 0 < N := by
    have := one_pos.trans_le u
    exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) l)
  obtain ⟨L,i,k⟩ := walk m p u v N w j
  refine ⟨L,i,?_⟩
  intro c n r g x z y h b a e o q s
  obtain ⟨f,l₀,l₁,l₂,l₃⟩ := steps p b a (e.le.trans o) t l.le
  have f₀ (i) (j : i ≤ N) : f i ∈ ball (0:ℂ) r ∧ d ≤ ‖f i‖ ∧ ‖f i‖ ≤ A := by
    obtain ⟨l,u⟩ := l₂ i j
    exact ⟨mem_ball_zero_iff.mpr (u.trans_lt e),b.trans l,u.trans (e.le.trans o)⟩
  rw [← l₀] at q s
  rw [← l₁]
  exact k y h f₀ l₃ q s

public lemma inside (d₀ : 0 < d) (b : 2*d ≤ aperture) (e : period H = n+1)
    (h : Disk (model n) (central H).val r g univ) (m : ‖z‖ < r) (q : ‖z‖ ≤ d) :
    available n (g z) d := by
  have a := inner_disk e
  have o : ‖z‖ < aperture := by linarith
  rw [disk_same h a m o]
  have y := mem_ball_zero_iff.mpr o
  have v := a.right _ y
  have t : ball (model n (source H n z)) (d/2) ⊆ ball (0:ℂ) aperture := by
    rw [v]
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith only [q,b,d₀]
  exact ⟨source H n,a.analytic.mono t,mapsTo_univ _ _,local_left y isOpen_ball a.analytic a.right,
    fun _ l ↦ a.right _ (t l)⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
