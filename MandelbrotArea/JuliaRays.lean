module

public import MandelbrotArea.JuliaPotential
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
import Ray.Misc.Cobounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# External coordinates of the dynamical plane

Time is positive on the escaping set and doubles under iteration.
The angular variable has norm one.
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

@[expose] public def external (c w : ℂ) : ℂ := ((superF 2).ray c w).toComplex
@[expose] public def coord (c z : ℂ) : ℂ := (superF 2).bottcher c z
@[expose] public def path (c w : ℂ) (t : ℝ) : ℂ := external c (Real.exp (-t) * w)

public lemma ext (h : c ∈ M) (p : ‖w‖ < 1) : (c,w) ∈ (superF 2).ext :=
  show ‖w‖ < (superF 2).p c from (critical_height h).symm ▸ p

public lemma coord_norm (c z) : ‖coord c z‖ = value c z := (superF 2).norm_bottcher

public lemma coord_mem (h : c ∈ M) (m : z ∉ body c) :
    (c,(z:𝕊)) ∈ (superF 2).post := by
  change value c z < (superF 2).p c
  rw [critical_height h]
  exact lt_of_le_of_ne (value_le _ _) (mt (body_iff h).mpr m)

public lemma coord_cont (h : c ∈ M) (m : z ∉ body c) : ContinuousAt (coord c) z :=
  by
    have t : ContinuousAt ((superF 2).bottcher c) (z:𝕊) := by
      rw [← Super.invFun_homeomorphSlice]
      apply OpenPartialHomeomorph.continuousAt
      rw [OpenPartialHomeomorph.symm_source,Super.target_homeomorphSlice]
      exact coord_mem h m
    exact t.comp (f:=fun x : ℂ ↦ (x:𝕊)) continuous_coe.continuousAt

public lemma invert (h : c ∈ M) (m : z ∉ body c) : external c (coord c z) = z := by
  rw [external,coord,Super.ray_bottcher _ (coord_mem h m),toComplex_coe]

public lemma ext_coe (h : c ∈ M) (p : 0 < ‖w‖) (a : ‖w‖ < 1) :
    (external c w : 𝕊) = (superF 2).ray c w := by
  apply coe_toComplex
  intro d
  have u := (superF 2).ray_potential (ext h a)
  rw [d,Super.potential_a] at u
  exact p.ne u

public lemma external_cont (h : c ∈ M) (p : 0 < ‖w‖) (a : ‖w‖ < 1) :
    ContinuousAt (external c) w := by
  have d : ContinuousAt OnePoint.toComplex ((superF 2).ray c w) := by
    rw [← ext_coe h p a]
    exact continuousAt_toComplex
  have e : ContinuousAt ((superF 2).ray c) w := by
    rw [← Super.toFun_homeomorphSlice]
    apply OpenPartialHomeomorph.continuousAt
    rw [Super.source_homeomorphSlice]
    exact ext h a
  exact d.comp e

public lemma radial_norm (k : ‖w‖ = 1) (t : ℝ) :
    ‖(Real.exp (-t):ℂ)*w‖ = Real.exp (-t) := by
  rw [norm_mul,k,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

public lemma radial_bounds (k : ‖w‖ = 1) (p : 0 < t) :
    0 < ‖(Real.exp (-t):ℂ)*w‖ ∧ ‖(Real.exp (-t):ℂ)*w‖ < 1 := by
  rw [radial_norm k]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos p)⟩

public lemma path_value (h : c ∈ M) (k : ‖w‖ = 1) (p : 0 < t) :
    value c (path c w t) = Real.exp (-t) := by
  obtain ⟨v,b⟩ := radial_bounds k p
  rw [value,path,ext_coe h v b,Super.ray_potential _ (ext h b),radial_norm k]

public lemma path_cont (h : c ∈ M) (k : ‖w‖ = 1) (p : 0 < t) :
    ContinuousAt (fun y : ℂ × ℝ ↦ path c y.1 y.2) (w,t) := by
  obtain ⟨v,b⟩ := radial_bounds k p
  exact (external_cont h v b).comp
    (f:=fun y : ℂ × ℝ ↦ (Real.exp (-y.2):ℂ)*y.1) (x:=(w,t))
    (((Complex.continuous_ofReal.comp continuous_snd.neg.rexp).mul continuous_fst).continuousAt)

public lemma path_on (h : c ∈ M) (k : ‖w‖ = 1) (p : 0 < t) :
    ContinuousOn (path c w) (Icc t s) := by
  intro r hr
  exact ((path_cont h k (p.trans_le hr.1)).comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

public lemma elevated (k : ‖w‖ = 1) (n : ℕ) : ‖w^(2^n:ℕ)‖ = 1 := by rw [norm_pow,k,one_pow]

public lemma path_iter (h : c ∈ M) (k : ‖w‖ = 1) (p : 0 < t) (n : ℕ) :
    point c (path c w t) n = path c (w^(2^n:ℕ)) (2^n*t) := by
  obtain ⟨v,b⟩ := radial_bounds k p
  obtain ⟨u,l⟩ := radial_bounds (elevated k n) (by positivity : 0 < (2:ℝ)^n*t)
  apply OnePoint.coe_injective (X:=ℂ)
  change ((f' 2 c)^[n] _ : ℂ) = (_:𝕊)
  rw [← f_f'_iter,path,ext_coe h v b,Super.ray_eqn_iter _ (ext h b),path,ext_coe h u l,
    mul_pow,← Complex.ofReal_pow,← Real.exp_nat_mul]
  push_cast
  rw [mul_neg]

end
end MandelbrotArea.Periods.Renorm.Julia
