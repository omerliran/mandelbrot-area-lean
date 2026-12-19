module

public import MandelbrotArea.SurgeryFlightWindowFrequent
public import MandelbrotArea.QuadPrefixAllowance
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
# Matched neighborhoods on a clear orbit without terminal separation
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

/-- A single univalent disk with no preimage of zero through depth `q`.
The same disk controls every prefix, including the full terminal iterate. -/
public structure Window (c : ℂ) (q : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  clear : ClearDisk c q (128*r^2)

namespace Window
variable (h : Window c q r)
include h

public lemma control (l : i ≤ q) : Control c i (6*r^2) := by
  have p := h.pos
  refine ⟨by positivity,?_⟩
  intro z m
  have a := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (h.clear.injective l) (z:=z) (by linarith only [mem_ball.mp m,h.clear.pos])).2
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at a
  exact a

public lemma inj (l : i ≤ q) : InjOn ((quad c)^[i]) (closedBall c (r^2)) :=
  (h.clear.injective l).mono (closedBall_subset_ball (by linarith only [h.clear.pos]))

public lemma avoids (l : i ≤ q) (m : z ∈ patch c i r) : z ≠ 0 := by
  obtain ⟨y,v,rfl⟩ := m
  exact h.clear.avoids i l y (closedBall_subset_ball (by linarith only [h.clear.pos]) v)

public lemma near (l : i ≤ q) (m : z ∈ patch c i r) : ‖critical i c‖ ≤ 2*‖z‖ := by
  obtain ⟨y,v,rfl⟩ := m
  have a := h.clear.orbit l (z:=y) (closedBall_subset_closedBall
    (by linarith only [h.clear.pos]) v)
  rw [dist_eq_norm] at a
  linarith only [a,norm_sub_norm_le (critical i c) ((quad c)^[i] y),
    norm_sub_rev (critical i c) ((quad c)^[i] y)]

/- The suffix argument of QuadCutPatches needs only injectivity and avoidance. -/
public lemma suffix_to (en : n ≤ q) (l : i ≤ n) : InjOn ((quad c)^[n-i]) (patch c i r) := by
  rintro _ ⟨x,v,rfl⟩ _ ⟨y,w,rfl⟩ e
  have m := congrArg ((quad c)^[i]) (h.inj en v w (by
    rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at e))
  exact m

public lemma disjoint (l : i < q) (m : z ∈ patch c i r) : -z ∉ patch c i r := by
  intro v
  have j : (quad c)^[q-i] z = (quad c)^[q-i] (-z) := by
    rw [show q-i = q-(i+1)+1 by omega,iterate_succ_apply,iterate_succ_apply,
      show quad c (-z) = quad c z by rw [quad,quad,neg_sq]]
  have e := h.suffix_to le_rfl l.le m v j
  have w : z = 0 := by linear_combination e/2
  exact h.avoids l.le m w

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
