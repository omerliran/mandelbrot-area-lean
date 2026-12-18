module

public import MandelbrotArea.NeutralBoundary
public import MandelbrotArea.Transfer
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A compact tangency test for a real neutral cycle
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public theorem tangency {F : ℝ → ℝ → ℝ}
    (g : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (p : a ≤ b) (initial : ∃ x ∈ Icc l h, 0 ≤ F a x)
    (right : ∀ x ∈ Icc l h, F b x < 0)
    (sides : ∀ t ∈ Icc a b, F t l < 0 ∧ F t h < 0) :
    ∃ t ∈ Icc a b, ∃ x ∈ Ioo l h, F t x = 0 ∧ IsLocalMax (F t) x := by
  let S := (Icc a b ×ˢ Icc l h) ∩ {w : ℝ × ℝ | 0 ≤ F w.1 w.2}
  have k : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const g)
  obtain ⟨y,m,n⟩ := initial
  obtain ⟨⟨t,x⟩,⟨⟨u,d⟩,e⟩,v⟩ := k.exists_isMaxOn
    ⟨(a,y),⟨left_mem_Icc.mpr p,m⟩,n⟩ continuous_fst.continuousOn
  change t ∈ Icc a b at u
  change x ∈ Icc l h at d
  change 0 ≤ F t x at e
  have j : t < b := lt_of_le_of_ne u.2 (by intro z; rw [z] at e; exact (right x d).not_ge e)
  have r : x ∈ Ioo l h := by
    obtain ⟨m,n⟩ := sides t u
    exact ⟨lt_of_le_of_ne d.1 (by rintro rfl; exact m.not_ge e),
      lt_of_le_of_ne d.2 (by rintro rfl; exact n.not_ge e)⟩
  have f (y : ℝ) (w : y ∈ Icc l h) : F t y ≤ 0 := by
    by_contra! ht
    have g' : Continuous (fun s ↦ F s y) := g.comp (continuous_id.prodMk continuous_const)
    obtain ⟨s,a1,a2⟩ := ((show ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b from Ioc_mem_nhdsGT j).and
      (g'.continuousWithinAt.eventually (lt_mem_nhds ht))).exists
    exact a1.1.not_ge (v (a:=(s,y)) ⟨⟨⟨u.1.trans a1.1.le,a1.2⟩,w⟩,a2.le⟩)
  refine ⟨t,u,x,r,le_antisymm (f _ d) e,?_⟩
  filter_upwards [Ioo_mem_nhds r.1 r.2] with y hy
  exact (f _ (Ioo_subset_Icc_self hy)).trans e

@[expose] public def run (t x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => run t x n^2+t

@[expose] public def slope (t x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 2 * run t x n * slope t x n

public lemma run_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ run p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih => exact (ih.pow 2).add continuous_fst

public lemma run_deriv (t x : ℝ) (n : ℕ) :
    HasDerivAt (fun y ↦ run t y n) (slope t x n) x := by
  induction n with
  | zero => exact hasDerivAt_id' _
  | succ n ih =>
    simpa [run,slope] using (ih.pow 2).add_const t

public lemma orbit_run (t x : ℝ) (n : ℕ) :
    orbit (t:ℂ) (x:ℂ) n = ((run t x n:ℂ),(slope t x n:ℂ)) := by
  induction n with
  | zero => simp [orbit,run,slope]
  | succ n ih => simp [orbit,ih,quad,run,slope]

public theorem neutral_of (p : 0 < n) (e : run t x n-x = 0)
    (m : IsLocalMax (fun y ↦ run t y n-y) x) : (t:ℂ) ∈ neutral := by
  have w := m.hasDerivAt_eq_zero ((run_deriv t x n).sub (hasDerivAt_id' x))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact mem_iUnion.mpr ⟨j,(x:ℂ),by simp [orbit_run,sub_eq_zero.mp e],
    by simp [orbit_run,sub_eq_zero.mp w]⟩

end
end MandelbrotArea.Periods.Backward
