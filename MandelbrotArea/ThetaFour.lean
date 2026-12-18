module

public import MandelbrotArea.ThetaDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Fourier inversion at four points of the convergence circle

The sum over each residue class converges absolutely. The same
positive integer polynomial works at all four fourth roots.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PureZeta

variable {F : Fin 4 → ℕ → ℕ} {S : Fin 4 → ℝ} {w : ℂ}

public theorem quarters {g : ℕ → ℂ} {t : Fin 4 → ℂ}
    (h : ∀ j : Fin 4, HasSum (fun k : ℕ ↦ g (k*4+j.val)) (t j)) :
    HasSum g (∑ j, t j) := by
  let e := (Equiv.prodComm (Fin 4) ℕ).trans (Nat.divModEquiv 4).symm
  rw [← e.hasSum_iff]
  have s : Summable (g ∘ e) := by
    rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun j ↦ (h j).summable.norm,(hasSum_fintype _).summable⟩
  rw [← (s.hasSum.prod_fiberwise h).unique (hasSum_fintype t)]
  exact s.hasSum

public lemma rotation (u : w^4 = 1) (F : Fin 4 → ℕ → ℕ) (k : ℕ) (j : Fin 4) :
    (multiplex F (k*4+j.val+3):ℂ) * (w/4)^(k*4+j.val+3+1) =
      (jump (digits (F j)) k:ℂ) * (w^j.val/4) := by
  have p : w^(k*4+j.val+3+1) = w^j.val := by
    rw [show k*4+j.val+3+1 = 4*(k+1)+j.val by omega,pow_add,pow_mul,u,one_pow,one_mul]
  rw [multiplex_eq,div_pow,p,jump]
  push_cast
  have a : (4:ℂ)^(k*4+j.val+3+1) = 4^(3*k+j.val+2)*4^(k+1)*4 := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [a]
  field_simp

public theorem roots (h : ∀ j, Below (F j) (S j)) (v : ∀ j, 1 < S j)
    (u : w^4 = 1) :
    HasSum (fun n ↦ (multiplex F n:ℂ)*(w/4)^(n+1))
      (∑ j : Fin 4, (S j:ℂ)*(w^j.val/4)) := by
  rw [← hasSum_nat_add_iff' 3]
  have e : (∑ n ∈ Finset.range 3, (multiplex F n:ℂ)*(w/4)^(n+1)) = 0 :=
    Finset.sum_eq_zero fun i k ↦ by
      simp only [multiplex,ite_eq_left (Finset.mem_range.mp k),Nat.cast_zero,zero_mul]
  rw [e,sub_zero]
  refine quarters (t:=fun j ↦ (S j:ℂ)*(w^j.val/4)) ?_
  intro j
  refine ((Complex.hasSum_ofReal.mpr (digits_sum (h j) (v j))).mul_right _).congr_fun ?_
  exact fun k ↦ rotation u F k j

@[expose] public def assemble (a : ∀ j, MapsRows (F j)) := polynomial (multiplex_term a)

public theorem assembled (h : ∀ j, Below (F j) (S j)) (v : ∀ j, 1 < S j)
    (a : ∀ j, MapsRows (F j)) (u : w^4 = 1) :
    HasSum (term (assemble a) (w/4))
      (∑ j : Fin 4, (S j:ℂ)*(w^j.val/4)) :=
  (series (multiplex_term a) (room _) _).mpr (roots h v u)

end
end MandelbrotArea.LatticeTheta
