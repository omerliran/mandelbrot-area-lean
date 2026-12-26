module

public import MandelbrotArea.FiniteExteriorBasic
import MandelbrotArea.PrimaryLiftSame

/-!
# Finite lifetime excludes primary cycles with distinct endpoints

A return to the same marked class lets us close the last step at the
original representative. Repetition reaches the lifetime threshold.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {M : Set ℂ} {γ η ξ : C(I,ℂ)}

public theorem Pulls.add (u : Pulls m x P γ n η) (v : Pulls m x P η j ξ) :
    Pulls m x P γ (n+j) ξ := by
  induction v with
  | zero => exact u
  | step _ a ih => exact ih.step a

/-- In a positive chain, the last primary step allows a change of its
final representative within the marked class. -/
public theorem Pulls.replace (u : Pulls m x P γ n η) (p : 0 < n)
    (v : Same (labels m x) η ξ) : Pulls m x P γ n ξ := by
  cases u with
  | zero => exact (Nat.lt_irrefl _ p).elim
  | step w a =>
    obtain ⟨ρ,e,d⟩ := a.lift
    exact w.step ⟨a.start,v.horizontal a.finish,ρ,e.trans v,d⟩

public theorem Expires.cycle (h : Expires m x P) (w : Pulls m x P γ n η)
    (p : 0 < n) (q : Same (labels m x) η γ) : Peripheral (labels m x) γ := by
  have cycle := w.replace p q
  have start : Horizontal (labels m x) γ := by
    cases cycle with
    | zero => exact (Nat.lt_irrefl _ p).elim
    | step _ a => exact a.finish
  have powers (k : ℕ) : Pulls m x P γ (k*n) γ := by
    induction k with
    | zero => rw [Nat.zero_mul]; exact .zero
    | succ k ih => rw [Nat.succ_mul]; exact ih.add cycle
  obtain ⟨k,limit⟩ := eventually_atTop.mp (h start)
  exact limit _ (Nat.le_mul_of_pos_right k p) (powers k)

public theorem Peripheral.equal (h : Peripheral M γ) : γ 0 = γ 1 := by
  by_contra ne
  obtain ⟨η,e,v⟩ := h {γ 1}ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds (show γ 0 ∉ {γ 1} from ne))
  exact v 1 e.one

public theorem Expires.no_cycle (h : Expires m x P) (w : Pulls m x P γ n η)
    (p : 0 < n) (q : Same (labels m x) η γ) (d : γ 0 ≠ γ 1) : False :=
  d (h.cycle w p q).equal

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
