module

public import MandelbrotArea.SurgeryFlightCutSource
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
# Geometric radii and integrable poles at an arbitrary prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b' : ℕ → ℂ} {d θ η ρ : ℝ}

namespace Window
variable (h : Window c q r)
include h

public lemma regular (l : i ≤ q) : dyn c i ≠ 0 := by
  have a := (h.clear.injective l).deriv_ne_zero isOpen_ball
    (mem_ball_self h.clear.pos) (iterate_entire c i c (mem_univ _))
  rw [(state _ _ _).2.deriv] at a
  exact a

/- As in QuadCutSize, Koebe's quarter theorem compares the patches to round disks. -/
public lemma inner (l : i ≤ q) :
    ball (critical i c) (r^2 * ‖dyn c i‖ / 4) ⊆ patch c i r := by
  have a := koebe_quarter' ((iterate_entire c i).mono (subset_univ (ball c (r^2))))
    ((h.inj l).mono ball_subset_closedBall)
  rw [(state _ _ _).2.deriv,← critical_eq] at a
  exact a.trans (image_mono ball_subset_closedBall)

public lemma mark (l : i ≤ q) : patch c i r ∈ 𝓝 (critical i c) :=
  mem_of_superset (ball_mem_nhds _ (by
    have a := norm_pos_iff.mpr (h.regular l)
    have p := h.pos
    positivity)) (h.inner l)

public lemma tail_regular_to (en : n ≤ q) (l : i ≤ n) : deriv ((quad c)^[n-i]) (critical i c) ≠ 0 := by
  have a := h.inner (l.trans en)
  exact ((h.suffix_to en l).mono a).deriv_ne_zero isOpen_ball
    (mem_ball_self (by
      have m := norm_pos_iff.mpr (h.regular (l.trans en))
      have p := h.pos
      positivity)) (iterate_entire _ _ _ (mem_univ _))

public lemma outer (l : i ≤ q) : patch c i r ⊆ closedBall (critical i c) (2*r^2*‖dyn c i‖) := by
  rintro _ ⟨y,k,rfl⟩
  have m := physical_growth (z:=y) ((iterate_entire c i).mono (subset_univ _))
    (h.clear.injective l) (by linarith only [mem_closedBall.mp k,h.clear.pos])
  rw [(state _ _ _).2.deriv,← critical_eq] at m
  apply mem_closedBall.mpr
  exact m.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mem_closedBall.mp k]) (norm_nonneg _))

public theorem pole_integrable_to (en : n ≤ q) (l : i ≤ n) (v : ℂ) (t : ℝ) :
    IntegrableOn (fun z ↦ pole (critical i c) v z - principal c n i r z) (ball 0 t) := by
  have u := remove (compact c i r) (h.mark (l.trans en)) (h.suffix_to en l)
    ((iterate_entire c _).mono (subset_univ _)) (h.tail_regular_to en l) v t
  rwa [forward l] at u

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
