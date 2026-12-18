module

public import MandelbrotArea.SurgeryFringeContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Coverage from nearest records with regular multiplier access
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

@[expose] public def Accessible (c : ℂ) (C A : ℝ) (n : ℕ) (H : ↑components) :=
  ∀ G : ↑components, period G ≤ n →
    331776 * Approach.radius c C n H < dist c (central G).val →
    ∀ z : ℂ, ‖z‖ < 1 → dist (Dirichlet.g G z) c ≤ Approach.radius c C n H →
      2*Crowd.width C n H * (10^7*(A*times n H)) < times n G*(1-‖z‖) →
      Attach.Regular G z ∨ ∃ r : ℝ, Collar G r ∧
        8*(1-‖z‖)*(1+|Real.log (Approach.radius c C n H)|) ≤ r

public theorem contact (s : c ∉ attracting) (b : ‖c‖ ≤ 2)
    (a : 1 ≤ C) (l : Low c C n) (h : Local c C A n H) (v : 1 ≤ A)
    (k : Accessible c C A n H) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(10^7*A)) := by
  apply (contact_or_mark s b a l h v).resolve_right
  rintro ⟨G,z,t⟩
  obtain ⟨r,u,p⟩ := (k G t.old t.outside z t.disk t.location t.depth).resolve_left t.irregular
  exact p.not_gt (t.collar r u)

public theorem coverage (u : InfiniteReturns c) (a : 1 ≤ C) (v : 1 ≤ A)
    (w : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
      Local c C A n H ∧ Accessible c C A n H) : Ample c := by
  have h := one_pos.trans_le a
  apply Cluster.nearest_coverage u.exceptional_mem.2
    (show 0 < C * Real.exp (529*(10^7*A)) by positivity)
  apply w.mono
  rintro n ⟨l,H,y,k⟩
  exact ⟨H,y.nearest,contact u.exceptional_mem.2 (critical_bound u.exceptional_mem.1 0)
    a l y v k⟩

public theorem obstruction (u : InfiniteReturns c) (a : 1 ≤ C) (v : 1 ≤ A)
    (f : ¬Ample c) (K : ℝ) (e : 0 < ε) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Local c C A n H →
      Approach.radius c C n H < ε ∧
      ∃ G : ↑components, ∃ z : ℂ, Mark c n (dist c (central H).val)
        (Crowd.width C n H) (A*times n H) G z ∧
        Real.exp K * (Crowd.width C n H*(10^7*A)*period G) < 2*(period H:ℝ) := by
  have b : (1:ℝ) ≤ 10^7*A := by linarith only [v]
  filter_upwards [Approach.dichotomy u a b f K,shrink u.exceptional_mem.2 a v e]
    with n d y l H h
  obtain ⟨G,p,t⟩ := d l H h.richer
  rw [mul_assoc (10^7:ℝ) A] at p
  obtain ⟨z,q⟩ := h.sparse.mark u.exceptional_mem.2 (critical_bound u.exceptional_mem.1 0) p
  exact ⟨y H h.profile,G,z,q,t⟩

end Fringe

end
end MandelbrotArea.Periods.Surgery
