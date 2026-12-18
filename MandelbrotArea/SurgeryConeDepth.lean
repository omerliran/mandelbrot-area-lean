module

public import MandelbrotArea.SurgeryConeMove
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
# Quadratic control of multiplier depth on the entire cone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cone

open Edge Tangent Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


namespace Stop

variable (u : Stop H z t)
include u

public lemma induct (p : 0 ≤ s) (q : s ≤ t) (v : 8*s ≤ (m:ℝ)*Edge.radius H) :
    (Edge.radius H)^2 ≤ reserve H z s := by
  have r := Edge.pos H
  induction m generalizing s with
  | zero =>
    rw [Nat.cast_zero] at v
    exact u.near p (by linarith only [v,r])
  | succ m ih =>
    rw [Nat.cast_succ] at v
    rcases le_or_gt s (Edge.radius H/2) with a|a
    · exact u.near p a
    exact (ih (by positivity : 0 ≤ 9*s/16) (by linarith only [q,p])
      (by linarith only [v,a,r])).trans (u.step a q)

public theorem bound : (Edge.radius H)^2 ≤ 48 * t^2 * Tangent.depth H (along H z t) := by
  have p := Edge.pos H
  obtain ⟨m,l⟩ := exists_nat_gt (8*t / Edge.radius H)
  have k := u.induct u.pos.le le_rfl ((div_lt_iff₀ p).mp l).le
  rwa [reserve,max_eq_right (by linarith only [u.size,p] : Edge.radius H/4 ≤ t)] at k

public lemma disk : ball (along H z t) (7*t/8) ⊆ H.val := by
  rw [← u.tangent]
  exact ball_infDist_compl_subset

public lemma boundary (s : c ∉ attracting) :
    ∃ b : ℂ, b ∉ attracting ∧ dist (along H z t) b = 7*t/8 := by
  have q : (H.valᶜ : Set ℂ).Nonempty := ⟨c,outside_component s H⟩
  obtain ⟨b,p,e⟩ := (component_open H.property).isClosed_compl.exists_infDist_eq_dist q
    (along H z t)
  have y : dist (along H z t) b = 7*t/8 := e.symm.trans u.tangent
  have h : b ∈ closure H.val := closure_mono u.disk (by
    rw [closure_ball _ (by linarith only [u.pos]),mem_closedBall,dist_comm,y])
  have a : b ∈ frontier H.val := by
    rw [frontier,(component_open H.property).interior_eq]
    exact ⟨h,p⟩
  have k := component_frontier (central H)
  rw [central_spec] at k
  exact ⟨b,Edge.outside (k a),y⟩

end Stop

end Cone

end
end MandelbrotArea.Periods.Surgery
