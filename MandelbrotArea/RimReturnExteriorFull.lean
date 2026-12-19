module

public import MandelbrotArea.RimReturnExteriorWalk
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
# A centered section through the original parameter on any fixed larger disk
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

public theorem expand (t : Tiny d) (u : 1 ≤ A) (v : 1 ≤ A*d) :
    ∃ T : ℝ, 6000 ≤ T ∧ ∀ {c x : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖model n x‖ = d → Contacts.Deep x n T →
      ∃ (H : ↑components) (g : ℂ → ℂ), period H = n+1 ∧
        Disk (model n) (central H).val A g univ ∧ g (model n x) = x := by
  obtain ⟨L,l,h⟩ := around t.pos u v
  refine ⟨L,l,?_⟩
  intro c x n s k o a
  obtain ⟨H,e,q⟩ := t.connect s o (weaker a (by linarith only [l]))
  have b : ‖model n x‖ < aperture := o.trans_lt t.inner_lt
  have agree {r : ℝ} {g : ℂ → ℂ} (z : Disk (model n) (central H).val r g univ)
      (p : d < r) : g (model n x) = x :=
    (disk_same z (inner_disk e) (o.trans_lt p) b).trans q
  have f (r : ℝ) (g : ℂ → ℂ) (_ : 0 < r) (i : r ≤ A)
      (z : Disk (model n) (central H).val r g univ) (w : ℂ) (m : ‖w‖ < r) :
      available n (g w) d := by
    rcases le_total ‖w‖ d with p|p
    · exact inside t.pos t.inner e z m p
    have y₁ := agree z (p.trans_lt m)
    exact h k z o.ge (o.trans_le p) m i (by rwa [y₁])
  obtain ⟨g,y⟩ := extend_center t.pos (one_pos.trans_le u) e (fun {r' g'} ↦ f r' g')
  have e₀ := t.inner_lt
  unfold aperture at e₀
  exact ⟨H,g,e,y,agree y (by linarith only [e₀,u])⟩

public theorem full (a : 1 ≤ A) (h : A < R) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L →
      ∃ (H : ↑components) (g : ℂ → ℂ), period H = n+1 ∧
        Disk (model n) (central H).val R g univ ∧ g (model n c) = c := by
  obtain ⟨d,t⟩ := Lift.Window.tiny
  have b := t.inner_lt
  unfold aperture at b
  obtain ⟨ρ,t₀,t₁,y⟩ := Lift.Window.radius t.pos (by linarith only [b,a] : d < A)
  let K := max R (1/d)
  have l : R ≤ K := le_max_left _ _
  have u : 1 ≤ K := a.trans (h.le.trans l)
  have v : 1 ≤ K*d := (div_le_iff₀ t.pos).mp (le_max_right _ _)
  obtain ⟨T,e,i⟩ := expand t u v
  obtain ⟨L,o,z⟩ := hop u t₀ t₁ (show 0 < T by linarith only [e])
  refine ⟨L,o,?_⟩
  intro c n s p f b₀
  have d₀ := Rescaling.Span.Motion.floor s (weaker b₀ (by linarith only [o]))
  have k : d ≤ ‖model n c‖ := by linarith only [d₀,b]
  have r := model_size f
  have r₀ := r.trans_lt h
  obtain ⟨x,x₀,x₁⟩ := y _ k r
  have a₀ := absolute u v k (r₀.le.trans l)
  obtain ⟨g,hg⟩ := z p a₀ b₀
  have b₁ := hg.right x x₁
  obtain ⟨H,G,d₁,d₂,d₃⟩ := i (x:=g x) s p (by rw [b₁]; exact x₀) (hg.range x₁)
  rw [b₁] at d₃
  have q₀ : ‖x‖ < K := by linarith only [x₀,k,r₀,l]
  have y₀ : 0 < ρ*‖model n c‖ := mul_pos t₀ (t.pos.trans_le k)
  have y₁ := Lift.Window.same (mem_ball_zero_iff.mpr q₀) x₁ d₂.analytic hg.analytic
    d₂.right hg.right d₃
  have y₂ := y₁ (show model n c ∈ _ from
    ⟨mem_ball_zero_iff.mpr (r₀.trans_le l),mem_ball_self y₀⟩)
  exact ⟨H,G,d₁,⟨d₂.origin,d₂.analytic.mono (ball_subset_ball l),
    fun _ m ↦ d₂.right _ (ball_subset_ball l m),mapsTo_univ _ _⟩,
    y₂.trans hg.left.self_of_nhds⟩

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
