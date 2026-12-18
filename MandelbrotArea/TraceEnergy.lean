module

public import MandelbrotArea.TraceResidue
public import MandelbrotArea.ExactTypes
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Squared parameter residues and attracting area

The period in the denominator corrects for the pole order. Outside the
finite set of critical roots the n-th summand vanishes.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open MeasureTheory CenterCount

@[expose] public def duration (a : ℂ) := minimalPeriod (quad a) 0

@[expose] public def mass (n : ℕ) (a : ℂ) :=
  ‖residue n a‖^2 / ((n:ℝ) * duration a)

@[expose] public def row (n : ℕ) := ∑ a ∈ params (n-1) 0, mass n a

public lemma cycle (a : ↑centers) : duration a = index a+1 := center_period a

public lemma has_center (l : duration a ≠ 0) : a ∈ centers := by
  refine ⟨duration a - 1,?_⟩
  rw [← zero_start,Nat.sub_add_cancel (Nat.pos_of_ne_zero l)]
  exact (isPeriodicPt_minimalPeriod _ _).eq

public lemma supported (u : ¬duration a ∣ n) : mass n a = 0 := by
  by_cases j : duration a = 0
  · simp [mass,j]
  let b : ↑centers := ⟨a,has_center j⟩
  have x : ¬index b+1 ∣ n := by rw [← cycle]; exact u
  have m : residue n a = 0 := support b x
  simp [mass,m]

public lemma row_sum (n : ℕ) : HasSum (mass n) (row n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro z h
  rcases n.eq_zero_or_pos with rfl|p
  · simp [mass]
  apply supported
  intro t
  have v := isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (show minimalPeriod (quad z) 0 ∣ n from t)
  apply h
  rw [mem (Nat.zero_le _),at_zero,← zero_start,Nat.sub_add_cancel p]
  exact v.eq

public lemma multiple_mass (a : ↑centers) (k : ℕ) :
    mass ((index a+1)*k) a = k * ‖coefficient a k‖^2 := by
  rcases k.eq_zero_or_pos with rfl|p
  · simp [mass]
  rw [mass,cycle,center_residue,norm_mul,Complex.norm_natCast]
  push_cast
  have : 0 < (index a:ℝ)+1 := by positivity
  field_simp

@[expose] public def address (x : ↑centers × ℕ) : ℕ × ℂ :=
  ((index x.1+1)*x.2,x.1.val)

public lemma address_injective : Injective address := by
  rintro ⟨a,k⟩ ⟨b,l⟩ e
  have t : a = b := Subtype.ext (congrArg Prod.snd e)
  subst b
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (index a)) (congrArg Prod.fst e))

public lemma outside (x : ℕ × ℂ) (d : x ∉ range address) : uncurry mass x = 0 := by
  rcases x with ⟨n,a⟩
  change mass n a = 0
  by_cases e : duration a = 0
  · simp [mass,e]
  apply supported
  rintro ⟨k,t⟩
  let b : ↑centers := ⟨a,has_center e⟩
  exact d ⟨(b,k),Prod.ext (by change (index b+1)*k=n; rw [← cycle]; exact t.symm) rfl⟩

public theorem total_mass : HasSum (uncurry mass) (volume.real attracting / π) := by
  rw [← address_injective.hasSum_iff outside]
  refine (center_series.div_const π).congr_fun ?_
  rintro ⟨a,k⟩
  simp only [comp_apply,address,uncurry,multiple_mass,centerTerm]
  field_simp

end
end MandelbrotArea.Periods.Susceptibility
