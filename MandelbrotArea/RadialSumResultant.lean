module

public import MandelbrotArea.RadialSumFibers
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reducing each sampling mesh to one integer polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

open Polynomial

/-- An integral polynomial with the dynamical variable eliminated. -/
@[expose] public def mill (m d : ℕ) : ℤ[X] :=
  resultant (periodPoly X m) (((d:ℤ[X][X]) * multiplierPoly X m)^m - 1)

@[expose] public def places (m d : ℕ) := ((mill m d).aroots ℂ).toFinset

public lemma eval_cycle {R : Type*} [CommRing R] (φ : R →+* ℂ) (v : R) (z : ℂ) (m : ℕ) :
    eval₂RingHom φ z (iteratePoly v m) = (orbit (φ v) z m).1 ∧
    eval₂RingHom φ z (multiplierPoly v m) = (orbit (φ v) z m).2 := by
  induction m with
  | zero => simp [iteratePoly,multiplierPoly,orbit]
  | succ n u =>
    rw [iteratePoly,multiplierPoly,map_add,map_pow,map_mul,map_mul,map_ofNat,
      u.1,u.2,orbit]
    simp [quad]

public lemma resultant_zero {R : Type*} [CommRing R] (φ : R →+* ℂ) (f g : R[X]) (u : f.Monic) :
    φ (resultant f g) = 0 ↔ ∃ z : ℂ, eval₂RingHom φ z f = 0 ∧ eval₂RingHom φ z g = 0 := by
  have h := resultant_eq_prod_eval (f.map φ) (g.map φ) g.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [u.natDegree_map,resultant_map_map,(u.map φ).leadingCoeff,one_pow,one_mul] at h
  rw [h,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [mem_roots (u.map φ).ne_zero,Polynomial.IsRoot.def,eval_map,coe_eval₂RingHom]

public theorem mill_zero (h : 0 < m) (d : ℕ) (c : ℂ) :
    aeval c (mill m d) = 0 ↔
    ∃ z, (orbit c z m).1 = z ∧ ((d:ℂ) * mulAt c z m)^m = 1 := by
  change (aeval c).toRingHom (mill m d) = 0 ↔ _
  rw [mill,resultant_zero _ _ _ (monic_period X h)]
  have e (z) := eval_cycle (aeval c).toRingHom (X:ℤ[X]) z m
  simp only [periodPoly,map_sub,map_pow,map_mul,map_natCast,map_one,sub_eq_zero,
    (e _).1,(e _).2]
  simp [mulAt]

public lemma root_norm (h : 0 < m) (w : ℂ) (v : w^m = 1) : ‖w‖ = 1 :=
  (IsPrimitiveRoot.orderOf w).norm'_eq_one
    (Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one v) h).ne'

public lemma scaled_norm (h : 0 < m) (e : ((d:ℂ)*w)^m = 1) :
    ‖w‖ = (d:ℝ)⁻¹ := by
  have t := root_norm h _ e
  rw [norm_mul,Complex.norm_natCast] at t
  exact eq_inv_of_mul_eq_one_right t

public lemma mill_ne (h : 0 < m) (v : 1 < d) : mill m d ≠ 0 := by
  intro e
  obtain ⟨z,u,r⟩ := (mill_zero h d 0).mp (by rw [e,map_zero])
  have t : 1 < (d:ℝ) := by exact_mod_cast v
  have l := inv_pos.mpr (zero_lt_one.trans t)
  have g := inv_lt_one_of_one_lt₀ t
  exact origin_excluded h l g.le (pair_of_level ⟨z,u,scaled_norm h r⟩)

public theorem places_iff (h : 0 < m) (v : 1 < d) :
    c ∈ places m d ↔ ∃ z, (orbit c z m).1 = z ∧ ((d:ℂ) * mulAt c z m)^m = 1 := by
  rw [places,Multiset.mem_toFinset,mem_aroots,← mill_zero h d c]
  refine ⟨fun e ↦ e.2,fun e ↦ ⟨?_,e⟩⟩
  exact mill_ne h v

public theorem algebraic (y : c ∈ places m d) : IsAlgebraic ℤ c :=
  ⟨mill m d,mem_aroots.mp (Multiset.mem_toFinset.mp y)⟩

public lemma placed (h : 0 < m) (v : 1 < d) (e : c ∈ places m d) :
    ∃ U ∈ families m, ∃ w, ‖w‖ < 1 ∧ extended U w = c ∧
      ((d:ℂ) * w ^ (m / period U))^m = 1 := by
  obtain ⟨z,b,t⟩ := (places_iff h v).mp e
  have l : ‖mulAt c z m‖ < 1 := by
    rw [scaled_norm h t]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v)
  have r : Attracts c z m := ⟨h,(state c z m).1.symm.trans b,_,(state c z m).2,l⟩
  obtain ⟨U,u,w,a,g,i⟩ := label h r
  exact ⟨U,u,w,a,g,by rw [i,t]⟩

public lemma place (h : 0 < m) (v : 1 < d) (e : U ∈ families m)
    (l : ‖w‖ < 1) (y : ((d:ℂ) * w ^ (m / period U))^m = 1) :
    extended U w ∈ places m d := by
  obtain ⟨z,a,t⟩ := on_disk U l
  obtain ⟨r,i⟩ := lift a h ((families_iff h).mp e)
  exact (places_iff h v).mpr ⟨z,(state _ _ _).1.trans r.fix,by rw [i,t,y]⟩

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
