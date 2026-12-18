module

public import MandelbrotArea.RescaleLocalBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Conservation on a square with two pairs of opposite colors
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

namespace Grid

public inductive Paint where
  | west | east | floor | roof
  deriving DecidableEq

open Paint

@[expose] public def Compatible (a b : Paint) : Prop :=
  (a = west → b ≠ east) ∧ (a = east → b ≠ west) ∧
  (a = roof → b ≠ floor) ∧ (a = floor → b ≠ roof)

variable {a b d e : Paint}

public lemma Compatible.rev (s : Compatible a b) : Compatible b a :=
  ⟨fun h y ↦ s.2.1 y h,fun h y ↦ s.1 y h,fun h y ↦ s.2.2.2 y h,fun h y ↦ s.2.2.1 y h⟩

@[expose] public def left (a : Paint) : ℤ := if a = west then 1 else 0

@[expose] public def flow (a b : Paint) : ℤ :=
  if a = floor ∨ b = floor then left a - left b else 0

public lemma flat (h : a ≠ floor) (k : b ≠ floor) : flow a b = 0 := by
  simp [flow,h,k]

public lemma basic (h : a ≠ roof) (k : b ≠ roof) (u : Compatible a b) :
    flow a b = left a - left b := by
  unfold flow
  split
  · rfl
  next t =>
    simp only [not_or] at t
    cases a <;> cases b <;> simp_all [Compatible,left]

public lemma triple (u : Compatible a b) (v : Compatible a d) (w : Compatible b d) :
    flow a b + flow b d = flow a d := by
  by_cases t : a = floor ∨ b = floor ∨ d = floor
  · have l : a ≠ roof ∧ b ≠ roof ∧ d ≠ roof := by
      rcases t with rfl | rfl | rfl
      · exact ⟨by decide,u.2.2.2 rfl,v.2.2.2 rfl⟩
      · exact ⟨u.rev.2.2.2 rfl,by decide,w.2.2.2 rfl⟩
      exact ⟨v.rev.2.2.2 rfl,w.rev.2.2.2 rfl,by decide⟩
    obtain ⟨i,j,k⟩ := l
    rw [basic i j u,basic j k w,basic i k v]
    omega
  simp only [not_or] at t
  rw [flat t.1 t.2.1,flat t.2.1 t.2.2,flat t.1 t.2.2,add_zero]

public theorem square (u : Compatible a b) (v : Compatible a d)
    (w : Compatible a e) (y : Compatible b e) (z : Compatible d e) :
    flow a b + flow b e = flow a d + flow d e :=
  (triple u w y).trans (triple v w z).symm

end Grid

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
