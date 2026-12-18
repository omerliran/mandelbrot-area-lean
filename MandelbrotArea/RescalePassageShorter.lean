module

public import MandelbrotArea.RescalePassageEnlarge
public import MandelbrotArea.RescaleFactorExclude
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

/-!
# Earlier periods must obstruct every bounded loop enclosing a shielded center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public lemma narrow (v : c ∈ closure centers) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {D : ℝ}, clear c D n → D < ε := by
  obtain ⟨z,⟨j,t⟩,m⟩ := Metric.mem_closure_iff.mp v _ e
  filter_upwards [eventually_gt_atTop j] with n h
  intro D g
  by_contra! k
  exact g z (mem_ball.mpr (by rw [dist_comm];exact m.trans_le k)) j h t

public theorem shorter (s : c ∈ exceptional) (f : ¬Ample c) (v : c ∈ closure centers)
    (b : 1 ≤ B) (l : 1 ≤ L) :
    ∀ᶠ n in atTop, Shielded c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y D n) →
        ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0 := by
  let K := 16*Route.reach
  have k : 1 ≤ K := by unfold K; linarith only [Route.reach_large]
  have q := one_pos.trans_le k
  have t := one_le_mul_of_one_le_of_one_le l k
  obtain ⟨δ,d,F⟩ := Factor.excluded s.2 f (by linarith only [t] : 1 ≤ 2*(L*K)) b
  filter_upwards [enlarge s f b (L*K),narrow v d] with n g h
  intro H D S p i j o m r x a
  have u : 0 < D/K := by positivity
  have E : L*K*(D/K) = L*D := by rw [mul_assoc,mul_div_cancel₀ _ q.ne']
  have T := g H u j o (by rwa [E])
    (by rw [show Circuit.width (D/K) = D by
          unfold Circuit.width K; field_simp [Route.reach_pos.ne'];ring]
        exact r)
  have R : D/K/2 < δ := by linarith only [div_le_self p.le k,h (r _ o),u]
  refine F (by positivity : 0 < D/K/2) R ?_ j i o ?_ H x
    (Envelope.mono (fun _ y ↦ Factor.contains (by positivity) y) a)
  · rw [show 2*(L*K)*(D/K/2) = L*K*(D/K) by ring,E]
    exact m
  rw [show 4*(D/K/2) = 2*(D/K) by ring]
  exact T

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
