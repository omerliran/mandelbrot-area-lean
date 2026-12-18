module

public import MandelbrotArea.RealSignTest
public import MandelbrotArea.ParabolicRegular
public import MandelbrotArea.QuotientCycle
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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Real neutral parameters are limits of real attracting parameters

At exact period the two marked equations have a nonsingular joint
derivative, also for multiplier one. Uniqueness of the local inverse
gives conjugation symmetry on the real multiplier radius.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

open scoped ComplexConjugate
open NeutralCycle

public lemma real_closure {b : ℂ} (e : cycleSystem n ((x:ℂ),(y:ℂ)) = (0,b)) (h : ‖b‖ = 1)
    (d : Bijective (fderiv ℂ (cycleSystem n) ((x:ℂ),(y:ℂ)))) :
    x ∈ closure {w : ℝ | (w:ℂ) ∈ test (n+1)} := by
  let a := ((x:ℂ),(y:ℂ))
  let L := fderiv ℂ (cycleSystem n) a
  let i := (LinearEquiv.ofBijective L.toLinearMap d).toContinuousLinearEquiv
  have g : HasStrictFDerivAt (cycleSystem n) i.toContinuousLinearMap a :=
    (cycleSystem_analytic n a).hasStrictFDerivAt
  let P : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := g.toOpenPartialHomeomorph _
  have v : a ∈ P.source := g.mem_toOpenPartialHomeomorph_source
  let R : ℂ × ℂ → ℂ × ℂ := fun z ↦ (conj z.1,conj z.2)
  have c : Continuous R := (Complex.continuous_conj.comp continuous_fst).prodMk
    (Complex.continuous_conj.comp continuous_snd)
  have ra : R a = a := by simp [R,a]
  have eq (z) : P (R z) = R (P z) := by
    change cycleSystem n (R z) = R (cycleSystem n z)
    simp only [R,cycleSystem,(orbit_conj _ _ _).1,(orbit_conj _ _ _).2,map_sub]
  have real_b : conj b = b := by
    have t := eq a
    rw [ra,show P a = (0,b) from e] at t
    exact congrArg Prod.snd t.symm
  let u : ℝ → ℂ × ℂ := fun s ↦ (0,s*b)
  have w : u 1 = P a := by rw [show P a = (0,b) from e]; simp [u]
  have lim : Tendsto u (𝓝[<] 1) (𝓝 (P a)) := by
    rw [← w]
    exact (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)).continuousAt.continuousWithinAt
  let f := P.symm ∘ u
  have k : Tendsto f (𝓝[<] 1) (𝓝 a) := by
    have t := (P.continuousAt_symm (P.map_source v)).tendsto.comp lim
    rwa [P.left_inv v] at t
  have t : Tendsto (fun s ↦ (f s).1.re) (𝓝[<] 1) (𝓝 x) :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.tendsto.comp k
  apply mem_closure_of_tendsto t
  have r : Tendsto (R ∘ f) (𝓝[<] 1) (𝓝 a) := by
    simpa only [ra] using (c.tendsto a).comp k
  filter_upwards [lim.eventually (P.open_target.eventually_mem (P.map_source v)),
    k.eventually (P.open_source.eventually_mem v),r.eventually (P.open_source.eventually_mem v),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hs v₁ v₂ l p
  have j : P (f s) = u s := P.right_inv hs
  have m : R (f s) = f s := P.injOn v₂ v₁ (by
    change P (R (f s)) = P (f s)
    rw [eq,j]
    simp [R,u,real_b])
  change ((f s).1.re:ℂ) ∈ test (n+1)
  rw [Complex.conj_eq_iff_re.mp (show conj (f s).1 = (f s).1 from congrArg Prod.fst m)]
  change cycleSystem n (f s) = ((0:ℂ),s*b) at j
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at j
  refine ⟨(f s).2,j.1,?_⟩
  rw [j.2,norm_mul,h,mul_one,Complex.norm_real,Real.norm_of_nonneg (le_of_lt p)]
  exact l

public theorem neutral_closure (hc : (x:ℂ) ∈ M) (p : 0 < q)
    (fix : (quad (x:ℂ))^[q] (y:ℂ) = y) (v : ‖mulAt x y q‖ = 1) :
    x ∈ closure {w : ℝ | (w:ℂ) ∈ test q} := by
  have h : IsPeriodicPt (quad (x:ℂ)) q (y:ℂ) := fix
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (h.minimalPeriod_pos p).ne'
  rw [Nat.succ_eq_add_one] at e
  have d : n+1 ∣ q := e ▸ h.minimalPeriod_dvd
  have a : point x y (n+1) = y := by
    rw [← e]
    exact (isPeriodicPt_minimalPeriod _ _).eq
  have u : ‖mulAt x y (n+1)‖ = 1 := by
    obtain ⟨k,rfl⟩ := d
    rw [weight_pow a,norm_pow] at v
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.pos_of_mul_pos_left p).ne').mp
      (by rwa [one_pow])
  have r : Orbit x y (n+1) := ⟨hc,Nat.succ_pos _,a,u⟩
  have b : Bijective (fderiv ℂ (cycleSystem n) ((x:ℂ),(y:ℂ))) := by
    by_cases m : mulAt x y (n+1) = 1
    · apply r.parabolic_regular m
      intro i pos lt t
      have j : IsPeriodicPt (quad (x:ℂ)) i (y:ℂ) := t
      exact lt.not_ge (e ▸ j.minimalPeriod_le pos)
    · exact r.regular m
  have eq : cycleSystem n ((x:ℂ),(y:ℂ)) = (0,mulAt x y (n+1)) := by
    rw [cycleSystem,Prod.mk.injEq,sub_eq_zero]
    exact ⟨(state _ _ _).1.trans a,rfl⟩
  refine closure_mono ?_ (real_closure eq u b)
  intro w hw
  have s : (w:ℂ) ∈ attracting := mem_iUnion.mpr ⟨n+1,hw⟩
  rw [attracting,← union_layer] at s
  obtain ⟨j,hj⟩ := mem_iUnion.mp s
  exact (test_of_layer hj q).mpr ⟨p,((test_of_layer hj (n+1)).mp hw).2.trans d⟩

public theorem repelling (hc : (x:ℂ) ∈ M) (p : 0 < q)
    (cross : Q x (q*2) * Q x q < 0) (fix : (quad (x:ℂ))^[q] (y:ℂ) = y) :
    1 < ‖mulAt x y q‖ := by
  by_contra! le
  apply cross.not_ge
  rcases le.lt_or_eq with t|t
  · exact same_side ⟨(y:ℂ),(state _ _ _).1.trans fix,t⟩
  have c : IsClosed {w : ℝ | 0 ≤ Q w (q*2) * Q w q} :=
    isClosed_le continuous_const ((continuous_Q _).mul (continuous_Q _))
  exact (c.closure_subset_iff (s := {w : ℝ | (w:ℂ) ∈ test q})).mpr
    (fun _ hw ↦ same_side hw) (neutral_closure hc p fix t)

end
end MandelbrotArea.Periods.Renorm.Kneading
