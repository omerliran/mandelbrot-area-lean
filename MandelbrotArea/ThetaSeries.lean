module

public import MandelbrotArea.ThetaMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Regrouping the exponential lattice sum

For any function of the level, the unordered sum over the lattice
has exactly the same convergence condition and value as the sum
weighted by the prescribed representation numbers.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm (Term)
open PolynomialGrid (evalZ)
open MvPolynomial

variable {α : Type} {n : ℕ} {f : ℕ → ℕ} {z : ℂ}

public lemma Counts.coeff {p : α → Prop} [DecidablePred p] (a : Counts p n) (u : ℂ) :
    HasSum (fun x ↦ if p x then u else 0) ((n:ℂ) * u) := by
  obtain ⟨l,k,rfl⟩ := a
  have e : (∑ x ∈ l, if p x then u else 0) = (l.card:ℂ) * u := by
    rw [Finset.sum_congr rfl (g:=fun _ ↦ u) (fun x h ↦ ite_eq_left ((k x).mp h))]
    simp
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero fun x h ↦ ite_eq_right (mt (k x).mpr h)

public theorem group (m : α → ℕ) (a : ∀ n, Counts (fun x ↦ m x = n) (f n)) (g : ℕ → ℂ) :
    HasSum (fun x ↦ g (m x)) z ↔ HasSum (fun n ↦ (f n:ℂ) * g n) z := by
  let F (v : ℕ × α) := if m v.2 = v.1 then g v.1 else 0
  let i (x : α) := (m x,x)
  have k : Injective i := fun x y h ↦ congrArg Prod.snd h
  have e : F ∘ i = fun x ↦ g (m x) := by funext x; simp [i,F]
  have r : ∀ v ∉ Set.range i, F v = 0 := by
    rintro ⟨n,x⟩ h
    exact ite_eq_right fun u ↦ h ⟨x,Prod.ext u rfl⟩
  have c (n) : HasSum (fun x ↦ F (n,x)) ((f n:ℂ) * g n) := (a n).coeff (g n)
  rw [← e,k.hasSum_iff r]
  refine ⟨fun h ↦ h.prod_fiberwise c,fun h ↦ ?_⟩
  have s : Summable F := by
    rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (c n).summable.norm,h.summable.norm.congr (fun n ↦ ?_)⟩
    have u := ((a n).coeff (‖g n‖:ℂ)).tsum_eq
    have v := congrArg Complex.re u
    rw [Complex.re_tsum ((a n).coeff _).summable] at v
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,
      zero_mul,sub_zero] at v
    rw [norm_mul,Complex.norm_natCast,← v]
    apply tsum_congr
    intro x
    by_cases w : m x = n <;> simp [F,w]
  rw [← (s.hasSum.prod_fiberwise c).unique h]
  exact s.hasSum

/-- The positive integer polynomial. The free parameter is now fixed. -/
@[expose] public def polynomial (p : Term f) := (diagonal p).poly (diagonal p).seed

public theorem degree (p : Term f) : (polynomial p).totalDegree ≤ 5 := Template.degree _ _

public theorem positive (p : Term f) (x) : 0 < evalZ (polynomial p) x := by
  rw [polynomial,Template.eval]
  positivity

@[expose] public def term (P : MvPolynomial α ℤ) (q : ℂ) (x : α → ℕ) :=
  q ^ (evalZ P x).toNat

@[expose] public def theta (P : MvPolynomial α ℤ) (q : ℂ) := ∑' x, term P q x

public theorem series (p : Term f) (h : Room f) (q : ℂ) :
    HasSum (term (polynomial p) q) z ↔
      HasSum (fun n ↦ (f n:ℂ) * q^(n+1)) z := by
  have e : term (polynomial p) q =
      fun x ↦ q ^ ((diagonal p).level (diagonal p).seed x + 1) := by
    funext x
    rw [term,polynomial,Template.eval,Int.toNat_natCast]
  rw [e]
  exact group _ (exact_levels p h) (fun n ↦ q^(n+1))

end
end MandelbrotArea.LatticeTheta
