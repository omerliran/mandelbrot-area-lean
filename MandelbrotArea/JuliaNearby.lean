module

public import MandelbrotArea.JuliaInjectivity
public import MandelbrotArea.ChebyshevStrip
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transfer over the bounded dynamical planes

Compactness turns a local property of parameter and point into a
uniform neighborhood statement over the whole filled set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

public theorem transfer {P : ℂ → ℂ → Prop}
    (k : ∀ x ∈ body c, ∀ᶠ w : ℂ × ℂ in 𝓝 (c,x), P w.1 w.2) :
    ∀ᶠ a in 𝓝 c, ∀ x ∈ body a, P a x := by
  let D := ((closedBall c 1 ×ˢ closedBall (0:ℂ) 2) ∩
    {w : ℂ × ℂ | bounded w.1 w.2}) ∩ (interior {w : ℂ × ℂ | P w.1 w.2})ᶜ
  have u : IsCompact D := (((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).inter_right Tip.closed).inter_right isOpen_interior.isClosed_compl
  have d : c ∉ Prod.fst '' D := by
    rintro ⟨⟨a,x⟩,⟨⟨_,b⟩,t⟩,r⟩
    change a = c at r
    subst a
    exact t (mem_interior_iff_mem_nhds.mpr (k x b))
  filter_upwards [closedBall_mem_nhds c one_pos,
    (u.image continuous_fst).isClosed.isOpen_compl.eventually_mem d] with a i l z m
  by_contra v
  exact l ⟨(a,z),⟨⟨⟨i,mem_closedBall_zero_iff.mpr (m 0)⟩,m⟩,
    fun t ↦ v (show (a,z) ∈ {w : ℂ × ℂ | P w.1 w.2} from interior_subset t)⟩,rfl⟩

public theorem transfer_on {P : ℂ → ℂ → Prop} (l : IsClosed K)
    (k : ∀ x ∈ body c, x ∈ K → ∀ᶠ w : ℂ × ℂ in 𝓝 (c,x), P w.1 w.2) :
    ∀ᶠ a in 𝓝 c, ∀ x ∈ body a, x ∈ K → P a x := by
  apply transfer
  intro x m
  by_cases r : x ∈ K
  · exact (k _ m r).mono fun _ h _ ↦ h
  filter_upwards [(continuous_snd.tendsto (c,x)) (l.isOpen_compl.mem_nhds r)]
    with w hw t using (hw t).elim

end
end MandelbrotArea.Periods.Renorm.Julia
