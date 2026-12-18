module

public import MandelbrotArea.SurgeryHorizonRadius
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
# Polynomial control at a precritical reference point for all full returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


/-- A depth $n$ precritical point and a full return time $m$. -/
public structure Anchor (c y : ℂ) (n m : ℕ) (B : ℝ) : Prop where
  ends : (quad c)^[n] y = 0
  lower : ∀ j : ℕ, ∀ x : ℂ, (quad c)^[j] x = 0 → dist y c ≤ B*dist x c
  returns : dist (critical m c) c ≤ B*dist y c

public lemma Model.returns (d : Model c p n U W φ ψ f w) (k : ℕ) :
    ∃ z ∈ Renorm.disk, (1-‖mulAt c p (n+1)‖)^3/4096 ≤ 1-‖z‖ ∧
      critical (k*(n+1)) c = tailChart c n U ψ z := by
  obtain ⟨g,a,u,v,e⟩ := Circuit.lift d.toPull k
  have t := u Charts.center_mem
  refine ⟨g 0,t,?_,?_⟩
  · have h := Circuit.after a u d.inside v
      (d.upper_mul.trans_lt (by linarith only [d.unit])) d.upper
    have m := sub_pos.mpr d.unit
    have q := pow_le_of_le_one m.le (sub_le_self 1 (norm_nonneg _))
      (by decide : (3:ℕ) ≠ 0)
    linarith only [h,d.upper_mul,(Fringe.defect (mem_ball_zero_iff.mp t)).2,m,q]
  rw [critical_eq,← e _ Charts.center_mem,d.toCharts.tail_zero]

public lemma phase (a : ReturnJet.Phase c p n) (l : 1/32 ≤ ‖mulAt c p (n+1)‖) (k : ℕ) :
    ∃ y : ℂ, Anchor c y n (k*(n+1)) ((32/(1-‖mulAt c p (n+1)‖))^7) := by
  obtain ⟨U,W,φ,ψ,f,w,d⟩ := model a l
  obtain ⟨z,h,r,m⟩ := d.preimage
  obtain ⟨v,u,j,e⟩ := d.returns k
  exact ⟨_,m,fun _ _ b ↦ d.compare h r b,e.symm ▸ d.compare u j m⟩

public theorem anchor (G : ↑components) (b : ‖z‖ < 1) (l : 1/32 ≤ ‖z‖) (k : ℕ) :
    ∃ y : ℂ, Anchor (Dirichlet.g G z) y (period G - 1) (k*period G) ((32/(1-‖z‖))^7) := by
  have v := mem_ball_zero_iff.mpr b
  let a := central G
  obtain ⟨h,e⟩ := (inverseBranch a).multiplier v
  obtain ⟨p,r,d,t⟩ := ReturnJet.critical_phase h
  have j : ReturnJet.Phase ((inverseBranch a).g z) p (Periods.index a) :=
    ⟨NeutralCycle.layer_graph a v,r,d⟩
  have m : mulAt ((inverseBranch a).g z) p (Periods.index a+1) = z := by rw [t,mulAt,e]
  have u := phase j (by rwa [m]) k
  have j : Periods.index a = period G - 1 := by rw [Periods.index]; simp only [a,central_spec]
  rw [m] at u
  change ∃ y : ℂ, Anchor (Dirichlet.g G z) y (Periods.index a) (k*(Periods.index a+1))
    ((32/(1-‖z‖))^7) at u
  rw [j,Nat.sub_add_cancel (period_pos G)] at u
  exact u

end Horizon

end
end MandelbrotArea.Periods.Surgery
