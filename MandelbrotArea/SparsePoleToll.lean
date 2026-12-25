module

public import MandelbrotArea.SparsePoleSpacing
import Mathlib.Tactic.TFAE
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite period alternative for transversality or bounded center score
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

open Surgery.RootFloor Rescaling.Span
variable {D W : ℝ} {h N : ℕ}

/-- The cost of selecting a ring and estimating the transform on it. -/
@[expose] public def toll (b n : ℕ) : ℝ :=
  let k := (Rings.depth (n+1):ℝ) + 1
  (12*k^4)^(b+1) * (2^27*k*(n:ℝ)^2)

public lemma toll_nonneg (b n : ℕ) : 0 ≤ toll b n := by
  simp only [toll]
  positivity

public theorem window (p : 0 < b) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n h : ℕ} {R : ℝ},
      InfiniteReturns c → 0 < n → 0 < h → n ≤ b*h → 0 < R → R ≤ 1 →
      (∀ j < h, ∀ z, (quad c)^[j] z = 0 → C*R < dist z c) →
      R * ‖dyn c n‖ ≤ toll b n * (‖deriv (critical n) c‖+1) ∨
      (∃ H : ↑components, h < period H ∧ period H ≤ n ∧ score c H ≤ D) := by
  have y : 1 ≤ 8*(b:ℝ) := by
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast p)
  obtain ⟨C,D,t,d,G⟩ := fraction b y
  refine ⟨max C (9*scaleCost),D,t.trans (le_max_left ..),d,?_⟩
  intro c n h R s a₀ v l z e u
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a₀.ne'
  have ac := s.exceptional_mem.2
  have H := count ac v (show n ≤ b*h by omega) (R:=R) fun j g x w ↦
    (mul_le_mul_of_nonneg_right (le_max_right ..) z.le).trans_lt (u j g x w)
  by_cases a : ∀ j ∈ close c n R, 8*(b:ℝ) ≤ ‖dyn c (j+1)‖
  · left
    simpa only [toll,Nat.cast_succ,mul_assoc] using sparse s z e H p a
  push Not at a
  obtain ⟨i,q,g⟩ := a
  obtain ⟨o,r⟩ := mem_close.mp q
  obtain ⟨V,a₁,a₂,a₃⟩ := G ac (show i+1 ≤ b*h by omega) g.le (fun j J x w ↦
    (mul_le_mul (le_max_left ..) r (sq_nonneg _)
      (zero_le_one.trans (t.trans (le_max_left ..)))).trans_lt (u j J x w))
  exact Or.inr ⟨V,a₁,by omega,a₃⟩
end SparsePole
end
end MandelbrotArea.Periods
