module

public import MandelbrotArea.ShieldCriterion
public import MandelbrotArea.JuliaCoverage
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform coverage from a finite escape witness and earlier clearance

The cutoff depends on a radius and an escape time only. It is uniform
over all parameters, return periods and choices of the restriction.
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

@[expose] public def clearance (c : ℂ) (n : ℕ) (δ : ℝ) :=
  ∀ i < n, δ ≤ ‖critical i c‖

@[expose] public def witness (c : ℂ) (m : ℕ) (R : ℝ) :=
  ∃ z, dist z c ≤ R ∧ 3 ≤ ‖point c z m‖

public theorem compact_uniform (h : IsCompact K)
    (a : 0 < δ) (v : ∀ c ∈ K, (∀ i, δ ≤ ‖critical i c‖) → Nonrecurrent c) :
    ∃ N, ∀ c ∈ K, c ∈ exceptional →
      ∀ n ≥ N, HasLevel c (n+1) → clearance c n δ → Close c n := by
  by_contra! f
  choose z t e n l u p d using f
  obtain ⟨c,w,φ,k,b⟩ := h.tendsto_subseq t
  have r : Nonrecurrent c := by
    apply v c w
    intro i
    rw [critical_eq]
    have q := (((point_continuous i).tendsto (c,c)).comp (b.prodMk_nhds b)).norm
    apply ge_of_tendsto q
    filter_upwards [k.tendsto_atTop.eventually (eventually_gt_atTop i)] with j g
    change δ ≤ ‖point (z (φ j)) (z (φ j)) i‖
    simpa only [critical_eq,point] using p _ i (g.trans_le (l _))
  obtain ⟨N,g⟩ := uniform_near r a
  obtain ⟨i,y,o⟩ := ((k.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (b.eventually g)).exists
  exact d (φ i) (o (e _) _ (y.trans (l _)) (u _) (p _))

public lemma compact_witness (m : ℕ) (R : ℝ) :
    IsCompact {c ∈ exceptional | witness c m R} := by
  let K := (exceptional ×ˢ closedBall (0:ℂ) (R+2)) ∩
    {w : ℂ × ℂ | dist w.2 w.1 ≤ R ∧ 3 ≤ ‖point w.1 w.2 m‖}
  have k : IsCompact K := (SummableOrbit.compact_exceptional.prod
    (isCompact_closedBall _ _)).inter_right ((isClosed_le (continuous_snd.dist continuous_fst)
      continuous_const).inter (isClosed_le continuous_const (point_continuous m).norm))
  suffices {c ∈ exceptional | witness c m R} = Prod.fst '' K by
    rw [this]
    exact k.image continuous_fst
  ext c
  constructor
  · rintro ⟨a,z,b,d⟩
    refine ⟨(c,z),⟨⟨a,mem_closedBall_zero_iff.mpr ?_⟩,b,d⟩,rfl⟩
    rw [← dist_zero_right]
    exact (dist_triangle z c 0).trans
      (add_le_add b (by rw [dist_zero_right]; exact critical_bound a.1 0))
  rintro ⟨⟨x,z⟩,⟨⟨a,_⟩,b,d⟩,rfl⟩
  exact ⟨a,z,b,d⟩

@[expose] public def factor : ℝ := criterion.choose

public theorem factor_pos : 0 < factor := criterion.choose_spec.1

public theorem finite_escape (m : ℕ) (a : 0 < δ) :
    ∃ N, ∀ c ∈ exceptional, witness c m (factor*δ^2) →
      ∀ n ≥ N, HasLevel c (n+1) → clearance c n δ → Close c n := by
  obtain ⟨N,f⟩ := compact_uniform (compact_witness m (factor*δ^2)) a (by
    rintro c ⟨e,z,p,b⟩ v
    refine (criterion.choose_spec.2 c e.1 δ a v).mpr ⟨z,p,fun l ↦ ?_⟩
    exact (by norm_num : ¬(3:ℝ) ≤ 2) (b.trans (l m)))
  exact ⟨N,fun c v t ↦ f c ⟨v,t⟩ v⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence
