module

public import MandelbrotArea.SheetBasis
public import MandelbrotArea.SheetDomain
public import MandelbrotArea.SheetSectors
public import MandelbrotArea.RadialSumQuadraticIndex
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
# Analytic continuation of exact marked solutions over sectors
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle
variable {U : ↑components} {c a z t w v u : ℂ} {R S r d D ε δ : ℝ} {n p q m k j : ℕ}
  {V W : Set ℂ} {f g F G : ℂ → ℂ}

/-- At attracting and neutral exact markings the derivative is already
known to be invertible, without using any repelling estimate. -/
public theorem regular_at (h : Regular R) (ex : ExactMark c z (n+1))
    (b : ‖mulAt c z (n+1)‖ < R) :
    Bijective (fderiv ℂ (cycleSystem n) (c,z)) := by
  rcases lt_trichotomy ‖mulAt c z (n+1)‖ 1 with l|e|l
  · exact marked_regular ⟨Nat.succ_pos _,ex.1,_,(state _ _ _).2,l⟩ ex
  · have u := NeutralCycle.boundary (c := c)
      (mem_iUnion.mpr ⟨n,z,(state _ _ _).1.trans ex.1,e⟩)
    have closed : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
    have mem : c ∈ M := closed.closure_eq ▸ u.1
    exact NeutralCycle.Orbit.invertible ⟨mem,Nat.succ_pos _,ex.1,e⟩ ex
  · exact h ex l b

public lemma solves_iff :
    cycleSystem n (c,z) = (0,t) ↔ point c z (n+1) = z ∧ mulAt c z (n+1) = t := by
  change ((orbit c z (n+1)).1 - z,(orbit c z (n+1)).2) = _ ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,(state _ _ _).1]
  rfl

/-- Lift from any one exact marking in a sector. -/
public theorem sector_lift (h : Regular R) (two : R ≤ 2) (s : Patch R V)
    (xt : t ∈ V) (ex : ExactMark c z (n+1)) (val : mulAt c z (n+1) = t) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ F t = c ∧
      ∀ w ∈ V, ∃ a, ExactMark (F w) a (n+1) ∧ mulAt (F w) a (n+1) = w := by
  let P := fun w : ℂ ↦ ((0:ℂ),w)
  have an : AnalyticOnNhd ℂ P V := fun _ _ ↦ analyticAt_const.prod analyticAt_id
  have bd (w) (u : w ∈ V) : ‖w‖ < R := mem_ball_zero_iff.mp (s.sub u)
  have ne (w) (u : w ∈ V) : w ≠ 1 := fun e ↦ s.avoids (e ▸ u)
  have reg (y : ℂ × ℂ) (hy : y ∈ markDomain n) (w : ℂ) (hw : w ∈ V)
      (e : cycleSystem n y = P w) :
      y ∈ interior (markDomain n) ∧ Bijective (fderiv ℂ (cycleSystem n) y) := by
    obtain ⟨fix,mu⟩ := solves_iff.mp e
    have nw := mu.trans_ne (ne _ hw)
    have small : ‖mulAt y.1 y.2 (n+1)‖ < R := by rw [mu]; exact bd _ hw
    have mark := exact_of_mark fix nw hy
    exact ⟨interior_mark mark nw (Or.inr (small.trans_le two)),regular_at h mark small⟩
  have sm : ‖mulAt c z (n+1)‖ < 2 := by rw [val]; exact (bd _ xt).trans_le two
  have mem := interior_subset (interior_mark ex (val.trans_ne (ne _ xt)) (Or.inr sm))
  have start := solves_iff.mpr ⟨ex.1,val⟩
  obtain ⟨Z,az,base,sol⟩ := lift_compact (domain_compact n) (cycleSystem_analytic n)
    s.op s.cv an reg xt mem start
  refine ⟨fun w ↦ (Z w).1,fun w u ↦ analyticAt_fst.comp (az w u),congrArg Prod.fst base,?_⟩
  intro w u
  obtain ⟨m,e⟩ := sol w u
  obtain ⟨fix,mu⟩ := solves_iff.mp e
  exact ⟨_,exact_of_mark fix (mu.trans_ne (ne _ u)) m,mu⟩

end
end MandelbrotArea.Periods.Sheets
