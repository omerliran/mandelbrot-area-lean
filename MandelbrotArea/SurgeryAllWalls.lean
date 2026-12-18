module

public import MandelbrotArea.SurgeryWallRange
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
# Simultaneous derivative contacts on recurrent rows almost everywhere on the frontier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


@[expose] public def allWalls (c : ℂ) (A : ℝ) :=
  ∀ B : ℝ, A ≤ B → ∀ L : ℝ, 1 ≤ L →
    ∀ᶠ q : ℕ in atTop, ∀ {U W}, Level c q U W →
      ∃ S η, Perturb.Fixed c q U S η ∧ ∀ ε : ℝ, 0 < ε →
        ∃ᶠ m : ℕ in atTop, ‖point c 0 (m*q)‖ < ε ∧ ‖dyn c (m*q)‖ < A ∧
          ∀ B' ∈ Icc A B, ∀ L' ∈ Icc 1 L, wall c q S m ε B' L'

public theorem walls :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c}, InfiniteReturns c → ¬Ample c →
      ThickAt (interior exceptional)ᶜ c → allWalls c A := by
  obtain ⟨A,_,r⟩ := Tower.aligned
  refine ⟨max 1 A,le_max_left _ _,fun {c} u f t B p L l ↦ ?_⟩
  have b := (le_max_left 1 A).trans p
  filter_upwards [late f (show 0 < 2*B*L by positivity)] with q j U W h
  obtain ⟨S,η,a,k⟩ := wall_range h u.exceptional_mem.2 f t l b j
  refine ⟨S,η,a,fun ε e ↦ ?_⟩
  obtain ⟨σ,d,v⟩ := k ε e
  apply ((r u h _ (lt_min e d)).and_eventually v).mono
  rintro m ⟨⟨z,y⟩,g⟩
  have s := y.trans_le (le_max_right 1 A)
  exact ⟨(lt_min_iff.mp z).1,s,fun _ w ↦ g (lt_min_iff.mp z).2 _
    ⟨(le_max_left _ _).trans w.1,w.2⟩ (s.trans_le w.1)⟩

public theorem walls_ae :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᵐ c : ℂ ∂volume, c ∉ interior exceptional →
      InfiniteReturns c → ¬Ample c → allWalls c A := by
  obtain ⟨A,p,t⟩ := walls
  refine ⟨A,p,?_⟩
  filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet.compl).mp
    (thick_ae (interior exceptional)ᶜ)] with c v e u f
  exact t u f (v e)

public theorem walls_frontier :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᵐ c : ℂ ∂volume.restrict (frontier MandelbrotArea.M),
      InfiniteReturns c → ¬Ample c → allWalls c A := by
  obtain ⟨A,p,t⟩ := walls_ae
  refine ⟨A,p,(ae_restrict_iff' isClosed_frontier.measurableSet).mpr ?_⟩
  filter_upwards [t] with c v h
  exact v (fun e ↦ h.2 (interior_mono
    (show exceptional ⊆ MandelbrotArea.M from sdiff_subset) e))

end Terminal

end
end MandelbrotArea.Periods.Surgery
