module

public import MandelbrotArea.SurgeryYoungerCount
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
# A nearby precritical point supplies the bounded cluster needed for the parameter estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public theorem tight (p : 0 < δ) (a : 0 < K) :
    ∃ q : ℕ, ∀ {c H m z}, c ∉ attracting → Only c H δ m →
      Cluster.Nearest c (period H) H → m < period H → Earlier c m z →
      dist z c ≤ K*dist (critical (period H) c) c → Bunch c H (δ/4) q := by
  let η := (1+δ/4)/(1+δ/2)
  have o : 0 ≤ η := by unfold η; positivity
  have j : η < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  obtain ⟨q,h⟩ := count (4/δ+2) a o j
  refine ⟨q,?_⟩
  intro c H m z s l w b u f
  let d := dist c (central H).val
  let r := (1+δ/2)*d
  have y : 0 < d := center_dist_pos s _
  have k : Punctures.Core c ((1+δ)*d) r (δ*d/2) (4/δ+2) := by
    refine ⟨by positivity,?_,?_⟩
    · unfold r
      linarith only
    unfold r
    field_simp
    linarith only
  let I := Circuit.near c (period H) ((1+δ/4)*d)
  have e : period H-1+1 = period H := Nat.sub_add_cancel (period_pos H)
  have t (G) (v : G ∈ I) : period G = period H-1+1 := by
    obtain ⟨i,h⟩ := Circuit.mem_near.mp v
    rw [e]
    exact l G (i.trans (Nat.le_add_right _ _))
      (h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [p]) y))
  have n : H ∈ I := Circuit.mem_near.mpr
    ⟨le_rfl,le_mul_of_one_le_left y.le (by linarith only [p])⟩
  refine ⟨I,n,fun G v ↦ w.2 G (Circuit.mem_near.mp v).1,?_,t,?_⟩
  · have x : (central H).val ∈ closedBall c r := by
      rw [mem_closedBall,dist_comm]
      exact le_mul_of_one_le_left y.le (by linarith only [p])
    apply h (l.window s p b) k (by unfold r; positivity) u (by rwa [e])
      ⟨_,x,(central_hit H).hit⟩ t
    intro G v
    rw [show η*r = (1+δ/4)*d by unfold η r; field_simp]
    exact (Circuit.mem_near.mp v).2
  intro G v m
  rw [e] at v
  exact Circuit.mem_near.mpr ⟨v,m.le⟩

end Younger

end
end MandelbrotArea.Periods.Surgery
