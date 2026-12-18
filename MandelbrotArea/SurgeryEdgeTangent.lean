module

public import MandelbrotArea.SurgeryAngularObstruction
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
# Multiplier access to a nearest boundary point with a linear depth estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Edge

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}

@[expose] public def radius (H : ↑components) := inradius (central H)

public lemma pos (H : ↑components) : 0 < radius H := inradius_pos (central H)

public lemma scales (H : ↑components) : 1/4 ≤ radius H * jac H ∧ radius H * jac H ≤ 1 := by
  have e : jac H = unitScale (central H) := by rw [unitScale,index,central_spec]; rfl
  rw [e]
  exact ⟨inradius_lower _,inradius_upper _⟩

public lemma off (s : c ∉ attracting) (H : ↑components) : radius H ≤ dist (central H).val c := by
  have q := disk_le (central H) (c:=c) (r:=radius H) ball_infDist_compl_subset
  rw [central_spec] at q
  exact q (outside_component s H)

public lemma outside (u : c ∈ frontier MandelbrotArea.M) : c ∉ attracting := by
  rw [← ReturnRatio.frontier_eq,frontier,attracting_open.interior_eq] at u
  exact u.2

public lemma segment (a c : ℂ) (p : 0 ≤ τ) (q : τ ≤ 1) :
    ∃ x : ℂ, dist x c = τ * dist a c ∧ dist x a = (1-τ)*dist a c := by
  refine ⟨c+(τ:ℂ)*(a-c),?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p,
      ← dist_eq_norm]
  rw [dist_eq_norm,show c+(τ:ℂ)*(a-c)-a = ((1-τ:ℝ):ℂ)*(c-a) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr q),← dist_eq_norm,dist_comm c a]

public lemma access (p : 0 < τ) (q : τ ≤ 1) (e : radius H = dist (central H).val c) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ τ ≤ 1-‖z‖ ∧ dist (Dirichlet.g H z) c = τ * radius H := by
  obtain ⟨x,w,t⟩ := segment (central H).val c p.le q
  rw [← e] at w t
  have r := pos H
  have v : x ∈ ball (central H).val (radius H) := mem_ball.mpr
    (by linarith only [t,mul_pos p r])
  have y : ball (central H).val (radius H) ⊆ MandelbrotArea.M := ball_infDist_compl_subset
  have b := center_disk (central H) y v
  rw [← branch_onto] at b
  obtain ⟨z,h,rfl⟩ := b
  have g := parameter_bound (central H) y h v
  rw [t,mul_div_cancel_right₀ _ r.ne'] at g
  exact ⟨z,mem_ball_zero_iff.mp h,by linarith only [g],w⟩

end Edge

end
end MandelbrotArea.Periods.Surgery
