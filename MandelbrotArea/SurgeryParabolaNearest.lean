module

public import MandelbrotArea.SurgeryParabolaAlternative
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
# A disk of radius linear in the number of complete periods for every nearest center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


public lemma impossible (h : Cluster.Nearest c n H) (p : 0 < T)
    (w : 10^20*T*period H ≤ n*Edge.radius H) (u : Step c H G T) : False := by
  have q := Edge.pos H
  have l : (period G:ℝ) ≤ n := le_of_mul_le_mul_right (u.period_bound.trans w) q
  have d := h.2 G (by exact_mod_cast l)
  linarith only [u.gain,d,div_pos (sq_pos_of_pos q) (by positivity : (0:ℝ) < 1024*T)]

public theorem nearest (s : c ∉ attracting) (h : Cluster.Nearest c n H) (p : 0 < T)
    (w : 10^20*T*period H ≤ n*Edge.radius H) :
    ∃ x : ℂ, dist x (central H).val = T ∧ dist c x = dist c (central H).val-T ∧
      ball x (127*T/128) ⊆ H.val :=
  (alternative s H p).resolve_right fun ⟨_,u⟩ ↦ impossible h p w u

@[expose] public def reach (n : ℕ) (H : ↑components) :=
  Crowd.times n H * Edge.radius H / 10^20

public lemma chosen (h : period H ≤ n) :
    0 < reach n H ∧ 10^20 * reach n H * period H ≤ n*Edge.radius H := by
  have a := one_pos.trans_le (Crowd.times_one h)
  have r := Edge.pos H
  have w : Crowd.times n H * period H ≤ (n:ℝ) := by
    unfold Crowd.times
    exact_mod_cast Nat.div_mul_le_self n (period H)
  rw [reach]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right w r.le]⟩

public theorem disk (s : c ∉ attracting) (h : Cluster.Nearest c n H) :
    ∃ x : ℂ, dist x (central H).val = reach n H ∧
      dist c x = dist c (central H).val - reach n H ∧
      ball x (127*reach n H/128) ⊆ H.val :=
  nearest s h (chosen h.1).1 (chosen h.1).2

public theorem nearest_area (s : c ∉ attracting) (h : Cluster.Nearest c n H) :
    (Crowd.times n H * Edge.radius H)^2 * π ≤ 2*10^40 * volume.real H.val := by
  obtain ⟨p,w⟩ := chosen h.1
  have y := (area_or_step s H p).resolve_right fun ⟨_,u⟩ ↦ impossible h p w u
  unfold reach at y
  linarith only [y]

end Parabola

end
end MandelbrotArea.Periods.Surgery
