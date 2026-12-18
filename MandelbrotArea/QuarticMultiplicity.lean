module

public import MandelbrotArea.QuarticPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact multiplicities for the quartic denominator
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

@[expose] public def multiplicity (d : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  (n+1)^(4*d) + (n+1)^(4*d+1) * spike f n

@[expose] public def demand (f : ℕ → ℕ) (s n : ℕ) :=
  multiplicity (size (dim s)) f n - missed s n

@[expose] public def demand_term (p : Term f) : Term (request (demand f)) :=
  let a := fst Term.input
  let h := ((snd Term.input).sub a).sub (.const 1)
  let b := h.add (.const 1)
  let d := (Term.const 4).mul (size_term (fst (fst a)))
  ((b.pow d).add ((b.pow (d.add (.const 1))).mul ((spike_term p).comp h))).sub (missed_term a h)

@[expose] public def circuit (p : Term f) := template (demand_term p)

public theorem counts (p : Term f) (n : ℕ) :
    Counts (fun z ↦ level (circuit p) z = n) (multiplicity (size (2+(circuit p).m)) f n) := by
  have o : (circuit p).Spec (demand f) := template_spec (demand_term p)
  have k := count_level o n
  have u : missed (circuit p).seed n ≤ multiplicity (size (2+(circuit p).m)) f n :=
    (polynomial_bound _ _).trans (Nat.le_add_right _ _)
  rwa [demand,Template.dim_seed,Nat.sub_add_cancel u] at k

@[expose] public def poly (p : Term f) := (exponent (circuit p)).p
@[expose] public def arity (p : Term f) := size (2+(circuit p).m)
@[expose] public def power (d : ℕ) := 4*d+2

public lemma small (p : Term f) : (poly p).totalDegree ≤ 4 := (exponent _).degree

public lemma positive (p : Term f) (x) : 0 < evalZ (poly p) x := by
  rw [poly,Form.value]
  positivity

public lemma levels (p : Term f) (g : ℕ → ℂ) {z : ℂ} :
    HasSum (fun x ↦ g (evalZ (poly p) x).toNat) z ↔
      HasSum (fun n ↦ (multiplicity (arity p) f n : ℂ) * g (n+1)) z := by
  simp only [poly,Form.value,Int.toNat_natCast]
  exact group _ (counts p) (fun n ↦ g (n+1))

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
