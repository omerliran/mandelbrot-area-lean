module

public import MandelbrotArea.SheetShape
public import MandelbrotArea.SheetWeak
public import MandelbrotArea.RimReturnGapNearLabels
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coverage from weak repellers or from attracting disks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle
variable {U : ↑components} {c a z t w v u : ℂ} {R S r d D ε δ : ℝ} {n p q m k j : ℕ}
  {V W : Set ℂ} {f g F G : ℂ → ℂ}

open MeasureTheory Renorm Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

/-- Every parameter with arbitrarily weak repelling returns has infinitely
many distinct witnesses with a uniform area bound. There is no linear
loss in the number of witnesses. -/
public theorem infinitely_many (h : Regular R) (one : 1 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℂ,
      (∀ η : ℝ, 0 < η → ∃ z q, NearlyNeutral.Cycle c z q η) →
      {U : ↑components | dist c (central U).val ^ 2 * π ≤ K * volume.real U.val}.Infinite := by
  obtain ⟨S,D,a,d,_,cover⟩ := control h one
  refine ⟨D^2,by positivity,?_⟩
  intro c cyc fin
  obtain ⟨N,b⟩ := (fin.image period).bddAbove
  obtain ⟨n,z,p,mark,lo,hi⟩ := weak_periods cyc S a N
  obtain ⟨U,per,r⟩ := cover mark lo hi
  have e : dist c (central U).val ≤ D * Coverage.areaRadius U :=
    r.trans (mul_le_mul_of_nonneg_left (Coverage.conformal U) d.le)
  have k : dist c (central U).val ^ 2 * π ≤ D^2 * volume.real U.val := by
    calc
      _ ≤ (D * Coverage.areaRadius U)^2 * π :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg e _) Real.pi_pos.le
      _ = _ := by rw [mul_pow,mul_assoc,Coverage.radius_sq]
  exact p.not_ge (b ⟨U,k,per⟩)

public theorem of_weak (h : Regular R) (one : 1 < R)
    (cyc : ∀ η : ℝ, 0 < η → ∃ z q, NearlyNeutral.Cycle c z q η) : Ample c := by
  obtain ⟨_,p,H⟩ := infinitely_many h one
  exact Coverage.of_infinite p (H c cyc)

/-- In the absence of weak cycles one can use attracting disks, without
tracking where the component center lies. -/
public theorem of_disks {k : ℝ} (h : Regular R) (one : 1 < R)
    (s : InfiniteReturns c) (a : 0 < k)
    (v : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ∃ (U : ↑components) (y : ℂ), ball y (k*r) ⊆ U.val ∩ ball c r) : Ample c := by
  obtain ⟨_,_,_,p,g,_⟩ := control h one
  exact Coverage.disks s a p.le g v

/-- A dynamical lower bound forced by failure of coverage. The comparison
with precritical roots is imposed only at the selected scale. -/
public theorem shielded_lower {B T : ℝ} (h : Regular R) (one : 1 < R)
    (s : InfiniteReturns c) (fail : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {k i : ℕ}, Shielded c k B → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → θ < ‖dyn c (i+1)‖ := by
  have bad := mt (of_weak (c := c) h one) fail
  push Not at bad
  obtain ⟨η,u,v⟩ := bad
  obtain ⟨_,_,_,_,_,_,_,_,visits⟩ := NearlyNeutral.shielded b t
  obtain ⟨θ,p,w⟩ := visits 1 η u
  refine ⟨θ,p,?_⟩
  intro k i x j l
  by_contra! y
  obtain ⟨q,_,_,_,z,e,_⟩ := w s x j l y
  exact v z q e

end
end MandelbrotArea.Periods.Sheets
