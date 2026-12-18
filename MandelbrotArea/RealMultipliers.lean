module

public import MandelbrotArea.KneadingCoverage
public import MandelbrotArea.MultiplierAccess
public import MandelbrotArea.Neutral
public import MandelbrotArea.Divisors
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
# Real slices of attracting components

A real point of an attracting component has real multiplier. The
radius from that multiplier to zero lifts to a real path, so the
whole interval from the point to its component center is attracting
for the same iterate.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

open scoped ComplexConjugate

public lemma conjugate_attracts {w p : ℂ} (h : Attracts w p q) :
    Attracts (conj w) (conj p) q := by
  obtain ⟨u,a,t⟩ := h.derivative
  refine ⟨h.pos,?_,_,(state _ _ _).2,?_⟩
  · rw [← (state _ _ _).1,(orbit_conj _ _ _).1,(state _ _ _).1,h.fix]
  · rwa [(orbit_conj _ _ _).2,Complex.norm_conj,(state _ _ _).2.unique a]

public lemma reflected {U : ↑components} (h : (x:ℂ) ∈ U.val) : MapsTo conj U.val U.val := by
  have e : U.val = connectedComponentIn attracting (x:ℂ) := by
    obtain ⟨w,_,hw⟩ := U.property
    rw [← hw] at h ⊢
    exact connectedComponentIn_eq h
  rw [e] at h ⊢
  apply mapsTo_iff_image_subset.mpr
  apply (isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn).subset_connectedComponentIn
    ⟨_,h,Complex.conj_ofReal _⟩
  rintro _ ⟨z,v,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show z ∈ attracting from connectedComponentIn_subset _ _ v)
  obtain ⟨p,hp⟩ := mem_test.mp hj
  exact mem_iUnion.mpr ⟨j,mem_test.mpr ⟨_,conjugate_attracts hp⟩⟩

public lemma lift_reflect {U : ↑components} (h : (x:ℂ) ∈ U.val)
    {b : ℂ} (hb : b ∈ ball (0:ℂ) 1) :
    Dirichlet.g U (conj b) = conj (Dirichlet.g U b) := by
  let B := inverseBranch (central U)
  have t : (B.g b) ∈ U.val := (Dirichlet.image U) ▸
    (show B.g b ∈ Dirichlet.g U '' ball 0 1 from ⟨_,hb,rfl⟩)
  have v := reflected h t
  rw [← Dirichlet.image] at v
  obtain ⟨z,hz,e⟩ := v
  change B.g z = conj (B.g b) at e
  obtain ⟨a,m⟩ := B.multiplier hb
  obtain ⟨a',m'⟩ := B.multiplier hz
  rw [e] at a' m'
  have l := same_multiplier a' (conjugate_attracts a)
  rw [m',(orbit_conj _ _ _).2,m] at l
  exact l ▸ e

public theorem real_path (h : (x:ℂ) ∈ test q) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 1 = x ∧ Q (f 0) q = 0 ∧
      ∀ s ∈ Icc (0:ℝ) 1, (f s:ℂ) ∈ test q := by
  have v : (x:ℂ) ∈ attracting := mem_iUnion.mpr ⟨_,h⟩
  rw [← components_cover] at v
  obtain ⟨U,hu⟩ := mem_iUnion.mp v
  have sub : U.val ⊆ test q := fun _ hw ↦ (test_of_layer (period_spec U hw) q).mpr
    ((test_of_layer (period_spec U hu) q).mp h)
  obtain ⟨b,hb,e⟩ := (Dirichlet.image U ▸ hu : (x:ℂ) ∈ Dirichlet.g U '' ball 0 1)
  let B := inverseBranch (central U)
  have real_b : conj b = b := by
    apply B.injective _ hb
    · change Dirichlet.g U (conj b) = Dirichlet.g U b
      rw [lift_reflect hu hb,e,Complex.conj_ofReal]
    · rwa [mem_ball_zero_iff,Complex.norm_conj,← mem_ball_zero_iff]
  let u : ℝ → ℂ := fun s ↦ s*b
  have m : MapsTo u (Icc 0 1) (ball 0 1) := by
    intro s hs
    unfold u
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg b) hs.2).trans_lt (mem_ball_zero_iff.mp hb)
  have real_s (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ((Dirichlet.g U (u s)).re:ℂ) = Dirichlet.g U (u s) := by
    apply Complex.conj_eq_iff_re.mp
    rw [← lift_reflect hu (m hs)]
    simp only [u,map_mul,Complex.conj_ofReal,real_b]
  have all (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ((Dirichlet.g U (u s)).re:ℂ) ∈ test q := by
    rw [real_s s hs]
    apply sub
    rw [← Dirichlet.image]
    exact ⟨_,m hs,rfl⟩
  refine ⟨fun s ↦ (Dirichlet.g U (u s)).re,
    Complex.continuous_re.comp_continuousOn
      (B.analytic.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn m),
    by simp [u,e],?_,all⟩
  have z : ((Dirichlet.g U (u 0)).re:ℂ) = (central U).val := by
    rw [real_s 0 (left_mem_Icc.mpr zero_le_one)]
    simpa [u, Dirichlet.g] using B.center
  obtain ⟨y,hy⟩ := mem_test.mp (sub (Dirichlet.center_in U))
  apply Complex.ofReal_injective
  rw [coe_Q,z,Complex.ofReal_zero]
  apply hy.fixes (m := index (central U)+1)
  refine ⟨Nat.succ_pos _,(zero_start _ _).trans (index_spec _).1,_,(state _ _ _).2,?_⟩
  simp [(orbit_from_zero _ _).2]

end
end MandelbrotArea.Periods.Renorm.Kneading
