module

public import MandelbrotArea.SurgeryCascadeFamily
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
# A lower bound for the derivative starting anywhere along a clear orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public theorem floor (p : 0 < R) (h : Wide c m R)
    (w : ∀ i ≤ m, 514*R < dist ((quad c)^[m-i] z) c * ‖dyn c i‖) :
    R ≤ 4 * dist z c * ‖deriv ((quad c)^[m]) z‖ := by
  by_contra! r
  have t : 4*dist ((quad c)^[m-m] z) c * ‖deriv ((quad c)^[m]) ((quad c)^[m-m] z)‖ < R := by
    rwa [Nat.sub_self,iterate_zero_apply]
  obtain ⟨i,l,g,G,b,v,j,u⟩ := Growth.moving_block p le_rfl t
  obtain ⟨f,F,a⟩ := family p h i l
  have q := midpoint G F j (u.trans a.symm)
  rw [a,b] at q
  exact (w i l).not_ge q

public lemma wide (p : 0 < R) (u : 0 < M) (v : 514*R < d*M)
    (w : ∀ i ≤ m, M ≤ ‖dyn c i‖) (t : ∀ i < m, d ≤ ‖critical i c‖^2) : Wide c m R := by
  have e : 0 < d := pos_of_mul_pos_left ((show 0 < 514*R by positivity).trans v) u.le
  intro i j k
  exact v.trans_le (mul_le_mul (t j (by omega)) (w i (by omega)) u.le (sq_nonneg _))

public theorem lower (p : 0 < d) (u : 0 < M) (w : ∀ i ≤ m, M ≤ ‖dyn c i‖)
    (t : ∀ i < m, d ≤ ‖critical i c‖^2)
    (e : ∀ i ≤ m, d ≤ dist ((quad c)^[i] z) c) :
    d*M ≤ 4096 * dist z c * ‖deriv ((quad c)^[m]) z‖ := by
  let R := d*M/1024
  have l : 0 < R := by unfold R; positivity
  have b : 514*R < d*M := by unfold R; linarith only [mul_pos p u]
  have h := floor (z:=z) l (wide l u b w t) (fun i j ↦ b.trans_le
    (mul_le_mul (e _ (Nat.sub_le _ _)) (w i j) u.le dist_nonneg))
  unfold R at h
  linarith only [h]

end Cascade

end
end MandelbrotArea.Periods.Surgery
