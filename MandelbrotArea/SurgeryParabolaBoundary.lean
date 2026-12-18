module

public import MandelbrotArea.SurgeryParabolaReach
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
# A tangent point and retained area at the intersection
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


public lemma area (p : 0 < t) (h : 127*t/128 ≤ insideRadius H z t) :
    t^2*π ≤ 2*volume.real H.val := by
  have v : ball (along H z t) (127*t/128) ⊆ H.val :=
    (ball_subset_ball h).trans ball_infDist_compl_subset
  linarith only [NeutralCycle.area_disk (by positivity) v,mul_nonneg (sq_nonneg t) Real.pi_pos.le]

namespace Reach

variable (v₀ : Reach H z t T)
include v₀

public lemma size : 127*t/128 ≤ insideRadius H z t := by
  have p := v₀.pos
  have q := p.trans_le v₀.small
  rw [v₀.contact,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right v₀.small p.le]

public lemma positive : 0 < insideRadius H z t :=
  lt_of_lt_of_le (by linarith only [v₀.pos]) v₀.size

public lemma boundary (s : c ∉ attracting) :
    ∃ b : ℂ, b ∉ attracting ∧ dist (along H z t) b = insideRadius H z t := by
  have q : (H.valᶜ : Set ℂ).Nonempty := ⟨c,outside_component s H⟩
  obtain ⟨b,p,e⟩ := (component_open H.property).isClosed_compl.exists_infDist_eq_dist q
    (along H z t)
  have y : dist (along H z t) b = insideRadius H z t := e.symm
  have h : b ∈ closure H.val :=
    closure_mono (show ball (along H z t) (insideRadius H z t) ⊆ H.val from
      ball_infDist_compl_subset) (by rw [closure_ball _ v₀.positive.ne',mem_closedBall,dist_comm,y])
  have a : b ∈ frontier H.val := by
    rw [frontier,(component_open H.property).interior_eq]
    exact ⟨h,p⟩
  have k := component_frontier (central H)
  rw [central_spec] at k
  exact ⟨b,Edge.outside (k a),y⟩

end Reach

end Parabola

end
end MandelbrotArea.Periods.Surgery
