module

public import MandelbrotArea.ThirdSlots
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An integral polynomial with two residue classes

Its values are positive at all nonnegative lattice points. The
residue detects exactly when the extra odd coordinate is a multiple
of three.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel

open PolynomialGrid
open MvPolynomial

variable {ι : Type} [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def dilatePoly (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial ι ℤ :=
  bind₁ (fun j ↦ if j=i then 3*X j else X j) p

public theorem at_stretch (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    evalZ (dilatePoly p i) x = evalZ p (stretch i x) := by
  rw [evalZ,evalZ,dilatePoly,← aeval_eq_eval,aeval_bind₁,← aeval_eq_eval]
  suffices e : (fun j ↦ aeval (fun k ↦ (x k:ℤ))
      (if j=i then 3*X j else X j : MvPolynomial ι ℤ)) =
      fun j ↦ (stretch i x j:ℤ) by rw [e]
  funext j
  by_cases h : j=i <;> simp [h,stretch]

variable [Fintype ι]

@[expose] public def form (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial (Option ι) ℤ :=
  let r := rename some (code p)
  dilatePoly ((X (some i) + 1) * (1 + r^2 * ∏ j : ι, (X (some j)+1)^2) *
    ((2*X none + 1)^2 - 4*r^2)^2) (some i)

variable (p i)

public lemma read (x : ι → ℕ) (k : ℕ) :
    evalZ (form p i) (sections.symm (x,k)) =
      ((3*(x i:ℤ)+1) *
        (1 + (3 * evalZ p (stretch i x))^2 * ∏ j : ι, ((stretch i x j:ℤ)+1)^2)) *
        ((2*(k:ℤ)+1)^2 - 4*(3*evalZ p (stretch i x))^2)^2 := by
  have a (j : ι) : stretch (some i) (sections.symm (x,k)) (some j) = stretch i x j := by
    simp only [stretch,Option.some.injEq]
    rfl
  have b : stretch (some i) (sections.symm (x,k)) none = k := rfl
  rw [form,at_stretch]
  simp only [evalZ,map_mul,map_ofNat,map_add,map_one,map_pow,eval_X,map_sub,
    eval_rename,eval_prod,a,b,comp_def,code]
  simp only [stretch,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]

public lemma read_real (x : ι → ℕ) (k : ℕ) :
    (evalZ (form p i) (sections.symm (x,k)):ℝ) =
      damping (code p) i (stretch i x) *
      ((2*(k:ℝ)+1)^2 - 4*((3*evalZ p (stretch i x):ℤ):ℝ)^2)^2 := by
  rw [read,damping,scale,volumeFactor]
  push_cast
  simp only [stretch,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]

public theorem positive (u : Option ι → ℕ) : 1 ≤ evalZ (form p i) u := by
  obtain ⟨⟨x,k⟩,rfl⟩ := sections.symm.surjective u
  have e : (0:ℝ) < evalZ (form p i) (sections.symm (x,k)) := by
    rw [read_real]
    exact mul_pos (damping_pos _ _ _) (sq_pos_of_ne_zero (denominator _ _))
  have h : (0:ℤ) < evalZ (form p i) (sections.symm (x,k)) := by exact_mod_cast e
  omega

public lemma reciprocal (x : ι → ℕ) (k : ℕ) :
    (coefficient (form p i) ∘ sections.symm) (x,k) =
      (kernel (3*evalZ p (stretch i x)) k)^2 / damping (code p) i (stretch i x) := by
  rw [comp_apply,coefficient,read_real,kernel,div_pow,one_pow,div_div,mul_comm]

end
end MandelbrotArea.CubicTwist
