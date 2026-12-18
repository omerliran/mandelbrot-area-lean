module

public import MandelbrotArea.QuadWindowHop
public import MandelbrotArea.QuadWindowLog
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
# Continuing through a bounded number of links in a disk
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
@[expose] public def available (n : ℕ) (x : ℂ) (d : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Sheet (model n) univ x (d/2) f

public lemma from_sheet (h : Disk (model n) c r g S)
    (m : z ∈ ball (0:ℂ) r) (p : 0 < t) (q : Sheet (model n) U (g z) t f)
    (y₀ : y ∈ ball (0:ℂ) r) (j : dist y z < t) : g y = f y := by
  have u := h.right z m
  have l : z ∈ ball (model n (g z)) t := by rw [u]; exact mem_ball_self p
  have e := q.left.self_of_nhds
  rw [u] at e
  exact same m l h.analytic q.analytic h.right q.right e.symm
    ⟨y₀,by rw [u]; exact j⟩

public theorem walk (m : 0 < B) (p : 0 < d) (u : 1 ≤ A) (v : 1 ≤ A*d) (N : ℕ)
    (w : 0 < η) (j : η ≤ 1/2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {b : ℕ → ℂ},
      0 < n → Disk (model n) c r g univ →
      (∀ i ≤ N, b i ∈ ball (0:ℂ) r ∧ d ≤ ‖b i‖ ∧ ‖b i‖ ≤ A) →
      (∀ i < N, dist (b (i+1)) (b i) < ‖b i‖/2) →
      Contacts.Deep (g (b 0)) n L → reserve (g (b 0)) n (4*η) ≤ B →
      available n (g (b N)) d := by
  induction N generalizing η with
  | zero =>
    obtain ⟨L,l,h⟩ := hop u m w j (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) one_pos
    refine ⟨L,l,?_⟩
    intro c n r g b t k o _ a y
    obtain ⟨z,h₀,h₁⟩ := o 0 le_rfl
    rw [← k.right _ z] at h₀ h₁
    obtain ⟨f,x⟩ := h t (absolute u v h₀ h₁) a y
    have q := x.restrict (show d/2 ≤ 1/2*‖model n (g (b 0))‖ by linarith only [h₀])
    exact ⟨f,q.analytic,mapsTo_univ _ _,q.left,q.right⟩
  | succ N ih =>
    obtain ⟨T,a,k⟩ := ih (by positivity : 0 < η/8) (by linarith only [j])
    obtain ⟨L,l,h⟩ := hop u m w j (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (show 0 < T by linarith only [a])
    refine ⟨L,l,?_⟩
    intro c n r g b t f o q y z
    obtain ⟨u₀,h₀,h₁⟩ := o 0 (Nat.zero_le _)
    have s := f.right _ u₀
    rw [← s] at h₀ h₁
    obtain ⟨g',x⟩ := h t (absolute u v h₀ h₁) y z
    have k₀ := o 1 (by omega)
    have v₀ : dist (b 1) (b 0) < 1/2*‖model n (g (b 0))‖ := by
      rw [s,one_div,inv_mul_eq_div]
      exact q 0 (by omega)
    have e := from_sheet f u₀ (by have := p.trans_le h₀; positivity) x k₀.1 v₀
    have j₀ := x.range (show b 1 ∈ ball (model n (g (b 0))) (1/2*‖model n (g (b 0))‖)
      from mem_ball.mpr (by rw [s]; rw [s] at v₀; exact v₀))
    rw [← e] at j₀
    exact k (b:=fun i ↦ b (i+1)) t f (fun i l ↦ o (i+1) (by omega))
      (fun i l ↦ q (i+1) (by omega)) j₀.1 j₀.2

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
