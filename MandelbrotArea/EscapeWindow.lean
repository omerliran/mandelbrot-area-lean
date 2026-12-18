module

public import MandelbrotArea.FiniteEscape
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite derivative test for a covered level

The cutoff depends only on the earlier distance bound and the amount of
orbit data. The proof uses compactness, so this gives no algorithm for
computing that cutoff.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

open scoped Classical

public lemma derivative_witness (a : 0 < R) (b : 3 < ‖dyn c m‖*R) : witness c m R := by
  by_contra k
  have d : Differentiable ℂ ((quad c)^[m]) :=
    (show Differentiable ℂ (quad c) from fun z ↦ (quad_deriv _ z).differentiableAt).iterate m
  have u (x : ℂ) (v : x ∈ sphere c R) : ‖(quad c)^[m] x‖ ≤ 3 :=
    le_of_not_ge fun q ↦ k ⟨x,(mem_sphere.mp v).le,q⟩
  have w := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le a d.diffContOnCl u
  rw [(state c c m).2.deriv,le_div_iff₀ a] at w
  exact b.not_ge w

@[expose] public def cutoff (m : ℕ) (a : 0 < δ) : ℕ := Nat.find (finite_escape m a)

public theorem cover_witness (e : c ∈ exceptional) (a : 0 < δ)
    (v : witness c m (factor*δ^2)) (d : cutoff m a ≤ n)
    (h : HasLevel c (n+1)) (b : clearance c n δ) : Close c n :=
  Nat.find_spec (finite_escape m a) _ e v _ d h b

public theorem cover_derivative (e : c ∈ exceptional) (a : 0 < δ)
    (v : 3 < ‖dyn c m‖*(factor*δ^2)) (d : cutoff m a ≤ n)
    (h : HasLevel c (n+1)) (b : clearance c n δ) : Close c n :=
  cover_witness e a (derivative_witness (mul_pos factor_pos (by positivity)) v) d h b

@[expose] public def fits (c : ℂ) (n : ℕ) :=
  HasLevel c (n+1) ∧ ∃ m δ, ∃ a : 0 < δ, cutoff m a ≤ n ∧
    clearance c n δ ∧ witness c m (factor*δ^2)

public theorem coverage (h : ∃ᶠ n in atTop, fits c n) : c ∈ exceptional ∧ Ample c := by
  have l : UnboundedLevels c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,v,d⟩ := frequently_atTop.mp h N
    exact ⟨n+1,by omega,d.1⟩
  have e := l.infinite.exceptional_mem
  refine ⟨e,frequent (h.mono ?_)⟩
  rintro n ⟨u,m,δ,a,d,r,v⟩
  exact cover_witness e a v d u r

public theorem window_obstruction (f : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, HasLevel c (n+1) → ∀ m δ, ∀ a : 0 < δ,
      cutoff m a ≤ n → clearance c n δ →
        ‖dyn c m‖*(factor*δ^2) ≤ 3 ∧
          ∀ z, dist z c ≤ factor*δ^2 → ‖point c z m‖ < 3 := by
  have y : ¬∃ᶠ n in atTop, fits c n := fun h ↦ f (coverage h).2
  filter_upwards [not_frequently.mp y] with n t h m r a v b
  have d : ¬witness c m (factor*r^2) := fun w ↦ t ⟨h,m,r,a,v,b,w⟩
  exact ⟨le_of_not_gt (fun w ↦ d (derivative_witness (mul_pos factor_pos (by positivity)) w)),
    fun z p ↦ lt_of_not_ge fun l ↦ d ⟨z,p,l⟩⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence
