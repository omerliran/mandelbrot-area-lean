module

public import MandelbrotArea.RimReturnPlaneDuoShadow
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

/-!
# Relative displacement through repeated time shifts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

/-- A quantitative propagation statement for arbitrarily many periods.
No derivative or size is prescribed after the first return. -/
public structure Revisit (c : ℂ) (k i j : ℕ) (T η ε : ℝ) : Prop where
  first : i < j
  last : j ≤ k
  strong : η ≤ ‖dyn c (i+1)‖
  bounded : ‖Moment.point c k i‖ ≤ T
  next : ‖Moment.point c k j‖ ≤ T
  gap : dist (Moment.point c k j) (Moment.point c k i) ≤ ε

namespace Revisit

variable {p₀ : ℝ}

public theorem repeat_gap (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (q : 0 < p₀) (u : p₀ ≤ η/(16*T*A))
    (s : Revisit c k i j T η ε) (f : 0 < ε)
    (b : 16*((1+8*T/p₀)^m*ε) ≤ p₀) :
    dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ≤ (1+8*T/p₀)^m*ε := by
  have a := Ω.norm
  have o := one_pos.trans_le a
  have y := one_pos.trans_le t
  let L := 1+8*T/p₀
  have v : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have P := one_pos.trans_le v
  induction m with
  | zero => simpa using f.le
  | succ m ih =>
    have b' : 16*(L^m*ε) ≤ p₀ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v m.le_succ) f.le)
      (by norm_num : (0:ℝ) ≤ 16)).trans b
    let d := L^m*ε/p₀
    have U : 0 < d := by unfold d; positivity
    have V : 16*d ≤ 1 := by
      unfold d
      rw [← mul_div_assoc,div_le_iff₀ q,one_mul]
      exact b'
    have W : dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ≤ d*η/(16*T*A) := by
      rw [mul_div_assoc]
      exact (ih b').trans ((div_mul_cancel₀ _ q.ne' : d*p₀ = L^m*ε).symm.le.trans
        (mul_le_mul_of_nonneg_left u U.le))
    have Z := relative_shift t a U V Ω s.first.le s.last s.strong s.bounded W
    rw [show j-i+(i+m*(j-i)) = i+(m+1)*(j-i) by rw [Nat.succ_mul]; omega] at Z
    refine (dist_triangle _ (Moment.point c k j) _).trans
      ((add_le_add (Z.trans (mul_le_mul_of_nonneg_left s.next (by positivity))) s.gap).trans ?_)
    have g : ε ≤ L^m*ε := le_mul_of_one_le_left f.le (one_le_pow₀ v)
    exact (add_le_add le_rfl g).trans_eq (by unfold d L; rw [pow_succ];ring)

public theorem shifted (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (q : 0 < p₀) (u : p₀ ≤ η/(16*T*A)) (s : Revisit c k i j T η ε)
    (f : 0 < ε) (b : 16*((1+8*T/p₀)^m*ε) ≤ p₀)
    (l : i ≤ n) (h : n ≤ k) :
    dist (Moment.point c k (n+m*(j-i))) (Moment.point c k n) ≤
      8*((1+8*T/p₀)^m*ε/p₀)*‖Moment.point c k n‖ := by
  let d := (1+8*T/p₀)^m*ε/p₀
  have y := one_pos.trans_le t
  have v : 0 < d := by unfold d; positivity
  have w : 16*d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ q,one_mul]
    exact b
  have z : dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ≤ d*η/(16*T*A) := by
    rw [mul_div_assoc]
    apply (repeat_gap Ω t q u s f b).trans
    exact (div_mul_cancel₀ _ q.ne' : d*p₀ = (1+8*T/p₀)^m*ε).symm.le.trans
      (mul_le_mul_of_nonneg_left u v.le)
  simpa only [show n-i+(i+m*(j-i)) = n+m*(j-i) by omega] using
    relative_shift t Ω.norm v w Ω l h s.strong s.bounded z

public lemma indices (l : i ≤ j) (h : j ≤ k) (a : k < n) (u : n ≤ k+m*(j-i)) :
    ∃ w b : ℕ, i ≤ w ∧ w ≤ k ∧ b ≤ m ∧ n = w+b*(j-i) := by
  induction m generalizing n with
  | zero => simp at u;omega
  | succ m ih =>
    rw [Nat.succ_mul] at u
    by_cases z : n-(j-i) ≤ k
    · exact ⟨n-(j-i),1,by omega,z,by omega,by rw [one_mul];omega⟩
    obtain ⟨w,b,r,s,e,p⟩ := ih (lt_of_not_ge z) (by omega)
    exact ⟨w,b+1,r,s,by omega,by rw [Nat.succ_mul]; omega⟩

public theorem reduction (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (q : 0 < p₀) (u : p₀ ≤ η/(16*T*A)) (s : Revisit c k i j T η ε)
    (f : 0 < ε) (b : 16*((1+8*T/p₀)^m*ε) ≤ p₀)
    (h : n ≤ k+m*(j-i)) :
    ∃ w ≤ k, dist (Moment.point c k n) (Moment.point c k w) ≤
      16*((1+8*T/p₀)^m*ε/p₀)*‖Moment.point c k n‖ := by
  have y := one_pos.trans_le t
  rcases le_or_gt n k with z|z
  · exact ⟨n,z,by rw [dist_self];positivity⟩
  obtain ⟨w,d,L,H,V,J⟩ := indices s.first.le s.last z h
  let W := fun a : ℕ ↦ (1+8*T/p₀)^a*ε
  have r₀ : 1 ≤ 1+8*T/p₀ := le_add_of_nonneg_right (by positivity)
  have M : W d ≤ W m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r₀ V) f.le
  have a := shifted Ω t q u s f ((mul_le_mul_of_nonneg_left M (by norm_num : (0:ℝ) ≤ 16)).trans b) L H
  rw [← J] at a
  have Q : 8*(W m/p₀) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ q]
    change 16*W m ≤ p₀ at b
    linarith only [b]
  have g := a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right M q.le) (by norm_num : (0:ℝ) ≤ 8))
    (norm_nonneg _))
  have R₀ : ‖Moment.point c k w‖ ≤ 2*‖Moment.point c k n‖ := by
    have D := dist_triangle (Moment.point c k w) (Moment.point c k n) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (Moment.point c k w)] at D
    linarith only [g.trans (mul_le_mul_of_nonneg_right Q (norm_nonneg _)),D]
  refine ⟨w,H,g.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left R₀ (by unfold W;positivity : 0 ≤ 8*(W m/p₀))).trans_eq
    (by unfold W;ring)

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
