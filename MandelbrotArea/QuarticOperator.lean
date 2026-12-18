module

public import MandelbrotArea.QuarticDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials in the commuting Euler derivative operators on convergent series
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

namespace Euler
variable {z : Point D} {i : Fin D} {b c : Indices D → ℂ}

open MvPolynomial

public inductive Op (d : ℕ)
  | scalar (r : ℤ)
  | plus (p q : Op d)
  | next (p : Op d) (i : Fin d)

@[expose] public def Op.symbol : Op D → MvPolynomial (Fin D) ℤ
  | .scalar r => C r
  | .plus p q => p.symbol + q.symbol
  | .next p i => p.symbol * X i

@[expose] public def Op.act : Op D → (Point D → ℂ) → Point D → ℂ
  | .scalar r, F => fun z ↦ r * F z
  | .plus p q, F => fun z ↦ p.act F z + q.act F z
  | .next p i, F => theta i (p.act F)

public theorem realize (P : MvPolynomial (Fin D) ℤ) : ∃ p : Op D, p.symbol = P := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨.scalar r,rfl⟩
  | add _ _ h g =>
    obtain ⟨p,rfl⟩ := h
    obtain ⟨q,rfl⟩ := g
    exact ⟨.plus p q,rfl⟩
  | mul_X _ i h =>
    obtain ⟨p,rfl⟩ := h
    exact ⟨.next p i,rfl⟩

@[expose] public def weighted (P : MvPolynomial (Fin D) ℤ) (b : Indices D → ℂ) (x : Indices D) :=
  (evalZ P x:ℂ) * b x

public lemma Op.congr (p : Op D) {F G : Point D → ℂ} (e : ∀ z, openDisk z → F z = G z) :
    ∀ z, openDisk z → p.act F z = p.act G z := by
  induction p with
  | scalar r => intro z h; simp only [act,e _ h]
  | plus p q a b => intro z h; simp only [act,a _ h,b _ h]
  | next p i a => intro z h; exact theta_congr a h i

public theorem Op.apply (p : Op D) (h : Good b) :
    Good (weighted p.symbol b) ∧
      ∀ z, openDisk z → p.act (series b) z = series (weighted p.symbol b) z := by
  induction p with
  | scalar r =>
    have m (z : Point D) (x : Indices D) :
        mon (weighted (C r) b) z x = (r:ℂ)*mon b z x := by
      simp [mon,weighted,evalZ,mul_assoc]
    constructor
    · intro z g
      simpa only [symbol,funext (m z)] using (h _ g).mul_left (r:ℂ)
    · intro z _
      simp only [act,series,symbol,funext (m z),tsum_mul_left]
  | plus p q a d =>
    have m (z : Point D) (x : Indices D) :
        mon (weighted (p.symbol + q.symbol) b) z x =
          mon (weighted p.symbol b) z x + mon (weighted q.symbol b) z x := by
      simp [mon,weighted,evalZ,add_mul]
    constructor
    · intro z g
      simpa only [symbol,funext (m z)] using (a.1 _ g).add (d.1 _ g)
    · intro z g
      simp only [act,a.2 _ g,d.2 _ g,symbol]
      simp only [series,funext (m z),(a.1 _ g).tsum_add (d.1 _ g)]
  | next p i a =>
    have e : weighted (p.symbol * X i) b = weight i (weighted p.symbol b) := by
      ext x
      simp [weighted,weight,evalZ]
      ring
    rw [symbol,e]
    exact ⟨a.1.weighted i,fun z g ↦ (theta_congr a.2 g i).trans (a.1.theta_eq g i)⟩

end Euler

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
