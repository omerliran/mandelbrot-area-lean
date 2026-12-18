module

public import MandelbrotArea.SurgeryFringeSparse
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
# Every bad nearest-center estimate supplies an irregular off-center mark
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

public structure Local (c : ℂ) (C A : ℝ) (n : ℕ) (H : ↑components) : Prop where
  nearest : Cluster.Nearest c n H
  sparse : Sparse c n (dist c (central H).val) (Crowd.width C n H) (A*times n H)

public lemma Local.profile (u : Local c C A n H) : Profile c C A n H :=
  ⟨u.nearest,u.sparse.restrict (by norm_num)⟩

public lemma Local.richer (u : Local c C A n H) : Profile c C (10^7*A) n H := by
  refine ⟨u.nearest,u.profile.cost.trans ?_⟩
  linarith only [u.sparse.base]

public structure Mark (c : ℂ) (n : ℕ) (D L B : ℝ) (G : ↑components) (z : ℂ) : Prop where
  old : period G ≤ n
  outside : 331776*(L*D) < dist c (central G).val
  disk : ‖z‖ < 1
  location : dist (Dirichlet.g G z) c ≤ L*D
  depth : 2*L*(10^7*B) < times n G*(1-‖z‖)
  irregular : ¬Attach.Regular G z
  collar : ∀ r : ℝ, Collar G r → r < 8*(1-‖z‖)*(1+|Real.log (L*D)|)

public lemma Sparse.mark (u : Sparse c n D L B) (s : c ∉ attracting) (b : ‖c‖ ≤ 2)
    (v : Passage c n D L (10^7*B) G) :
    ∃ z : ℂ, Mark c n D L B G z := by
  obtain ⟨z,h,p,t⟩ := v.hit
  obtain ⟨r,l⟩ := u.narrow s b h p t
  refine ⟨z,v.period_le,?_,h,p,t,r,l⟩
  by_contra! x
  linarith only [v.large,u.small s v.period_le x,u.thin.large]

public theorem contact_or_mark (s : c ∉ attracting) (b : ‖c‖ ≤ 2)
    (a : 1 ≤ C) (l : Low c C n) (h : Local c C A n H) (v : 1 ≤ A) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(10^7*A)) ∨
      ∃ G : ↑components, ∃ z : ℂ, Mark c n (dist c (central H).val)
        (Crowd.width C n H) (A*times n H) G z := by
  rcases Approach.alternative s a l h.nearest.1
    (by linarith only [v] : (1:ℝ) ≤ 10^7*A) h.richer.cost with y|⟨G,k⟩
  · exact Or.inl y
  rw [mul_assoc (10^7:ℝ) A] at k
  exact Or.inr ⟨G,h.sparse.mark s b k⟩

end Fringe

end
end MandelbrotArea.Periods.Surgery
