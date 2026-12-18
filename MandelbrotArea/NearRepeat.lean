module

public import MandelbrotArea.NearbyCoverage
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
# A finite near-repetition criterion in the complex plane

Fix two times and a radius. There is a tolerance for the discrepancy
between the two critical visits, and a minimum length, so that all
such separated returns have a nearby component. The times and radius
can vary freely between applications.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

@[expose] public def defect (i j : ℕ) (c : ℂ) := ‖point c 0 (j+i)-point c 0 i‖

public lemma continuous_defect (i j : ℕ) : Continuous (defect i j) :=
  (((point_continuous (j+i)).sub (point_continuous i)).norm).comp
    (continuous_id.prodMk continuous_const)

public theorem repeated (i : ℕ) (p : 0 < j) (a : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∃ N, ∀ c ∈ exceptional, defect i j c ≤ d →
      ∀ n ≥ N, ∀ K, Clear.Core c n R K → Close c n := by
  by_contra! h
  choose z e y n l K b o using fun k : ℕ ↦ h (1/((k:ℝ)+1)) (by positivity) k
  obtain ⟨c,v,φ,m,u⟩ := SummableOrbit.compact_exceptional.tendsto_subseq e
  have q : defect i j c ≤ 0 :=
    le_of_tendsto_of_tendsto' (((continuous_defect i j).tendsto _).comp u)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop) (fun k ↦ y (φ k))
  have f : IsPeriodicPt (quad c) j (point c 0 i) := by
    have t : point c 0 (j+i) = point c 0 i :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm q (norm_nonneg _)))
    exact (iterate_add_apply _ _ _ _).symm.trans t
  obtain ⟨N,w⟩ := near (ReturnJet.finite_of_repeat f p) (fun t ↦ v.2 (centers_subset t)) a
  obtain ⟨k,r,d⟩ := ((m.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (u.eventually w)).exists
  exact o (φ k) (d (e _) _ (r.trans (l _)) _ (b _))

@[expose] public def qualifies (c : ℂ) (n : ℕ) :=
  ∃ i j R, ∃ p : 0 < j, ∃ a : 0 < R,
    defect i j c ≤ (repeated i p a).choose ∧
    (repeated i p a).choose_spec.2.choose ≤ n ∧
    ∃ U V, Level c (n+1) U V ∧
      (∀ z ∈ filled ((quad c)^[n+1]) U, ‖z‖ ≤ R) ∧
      (∀ k < n, 5*R ≤ ‖critical k c‖)

public lemma qualifies.close (h : qualifies c n) (e : c ∈ exceptional) : Close c n := by
  obtain ⟨i,j,R,p,a,t,u,U,V,s,b,w⟩ := h
  exact (repeated i p a).choose_spec.2.choose_spec _ e t _ u _ (Clear.of_level s a b w)

public theorem coverage (h : ∃ᶠ n in atTop, qualifies c n) :
    c ∈ exceptional ∧ Ample c := by
  have l : UnboundedLevels c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,v,_,_,_,_,_,_,_,U,V,s,_⟩ := frequently_atTop.mp h N
    exact ⟨n+1,by omega,U,V,s⟩
  have e := l.infinite.exceptional_mem
  exact ⟨e,frequent (h.mono fun _ t ↦ t.close e)⟩

end
end MandelbrotArea.Periods.Renorm.Expansion
