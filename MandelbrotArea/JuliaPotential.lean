module

public import MandelbrotArea.UniformShrinking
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
public import Ray.Multibrot.Basic
public import Ray.Dynamics.Potential
import Ray.Misc.Cobounded
import Ray.Dynamics.BottcherNearM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The potential on the dynamical plane

We normalize the potential to be one on the filled set. Its
positive superlevel sets are compact.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere

@[expose] public def value (c z : ℂ) : ℝ := (superF 2).potential c z
@[expose] public def body (c : ℂ) : Set ℂ := {z | bounded c z}

public lemma value_pos (c z) : 0 < value c z := potential_pos

public lemma value_le (c z) : value c z ≤ 1 := (superF 2).potential_le_one

public lemma value_cont (c : ℂ) : Continuous (value c) :=
  (Continuous.potential (superF 2)).comp (continuous_const.prodMk continuous_coe)

public lemma value_far (c : ℂ) : Tendsto (value c) (Bornology.cobounded ℂ) (𝓝 0) := by
  have u : Tendsto (fun z : ℂ ↦ (z:𝕊)) (Bornology.cobounded ℂ) (𝓝 ∞) :=
    tendsto_inf_iff_tendsto_cobounded.mpr tendsto_id
  have t : Tendsto (fun z : ℂ ↦ (c,(z:𝕊))) (Bornology.cobounded ℂ) (𝓝 (c,∞)) :=
    tendsto_const_nhds.prodMk_nhds u
  have d := ((Continuous.potential (superF 2)).tendsto (c,∞)).comp t
  simp only [uncurry,comp_def,Super.potential_a] at d
  exact d

public lemma value_compact (c : ℂ) (p : 0 < a) : IsCompact {z | a ≤ value c z} := by
  refine (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const (value_cont c),?_⟩)
  rw [Bornology.isBounded_def]
  exact ((value_far c).eventually_lt_const p).mono (fun _ h ↦ h.not_ge)

public lemma value_iter (c z : ℂ) (n : ℕ) : value c (point c z n) = value c z ^ 2^n := by
  have t := (superF 2).potential_eqn_iter (c:=c) (z:=(z:𝕊)) n
  rw [f_f'_iter] at t
  exact t

public lemma body_iff (h : c ∈ M) : x ∈ body c ↔ value c x = 1 := by
  constructor
  · intro b
    apply (superF 2).potential_eq_one
    simp only [Super.basin_iff_attracts,_root_.Attracts,f_f'_iter,
      tendsto_inf_iff_tendsto_cobounded,tendsto_cobounded_iff_norm_tendsto_atTop]
    intro t
    obtain ⟨n,m⟩ := (t.eventually (eventually_gt_atTop 2)).exists
    exact m.not_ge (b n)
  · intro t
    obtain ⟨B,b⟩ := isBounded_iff_forall_norm_le.mp
      (value_compact c (one_pos : (0:ℝ) < 1)).isBounded
    exact bounded_of h fun n ↦ b _ (show 1 ≤ value c (point c x n) by
      rw [value_iter,t,one_pow])

public lemma body_compact (h : c ∈ M) : IsCompact (body c) := by
  have t : body c = {z | 1 ≤ value c z} := Set.ext fun _ ↦
    (body_iff h).trans ⟨fun e ↦ e.ge,fun p ↦ le_antisymm (value_le _ _) p⟩
  rw [t]
  exact value_compact c one_pos

public lemma origin (h : c ∈ M) : (0:ℂ) ∈ body c := by
  intro n
  cases n with
  | zero => simp [point]
  | succ n => rw [point,zero_start]; exact critical_bound h n

public lemma critical_height (h : c ∈ M) : (superF 2).p c = 1 := by
  rw [multibrot_p,← coe_zero]
  exact (body_iff h).mp (origin h)

end
end MandelbrotArea.Periods.Renorm.Julia
