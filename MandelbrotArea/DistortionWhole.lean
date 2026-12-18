module

public import MandelbrotArea.DistortionMeanCoverage
public import MandelbrotArea.ClusterCoverage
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

/-!
# Factor the entire dynamical derivative by exact component periods
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility

open MeasureTheory MeromorphicOn Real

variable {N k : ℕ}

open Cluster
open scoped Classical

variable {C : ℝ} {I : Finset (↑components)}


public lemma center_row (H : ↑components) :
    critical n (central H).val = 0 ↔ period H ∣ n+1 := by
  constructor
  · intro v
    obtain ⟨G,b,l⟩ := LocalSize.hit v
    rwa [show H = G from by_contra (fun t ↦ central_separate t b.symm)]
  intro v
  have d : IsPeriodicPt (quad (central H).val) (period H) 0 := by
    have h := (central_hit H).hit
    have y := (zero_start _ _).trans h
    rw [Nat.sub_add_cancel (period_pos H)] at y
    exact y
  rw [← zero_start]
  exact (d.trans_dvd v).eq

/-- All factors of an orbit polynomial, with each center appearing
exactly once on the rows where its period divides the return time. -/
public theorem row_factorization (v : n < N) (x : ℂ) :
    critical n x = ∏ H ∈ (cutoff N).filter (fun H ↦ period H ∣ n+1),
      (x-(central H).val) := by
  have w : CenterCount.params n 0 =
      ((cutoff N).filter fun H ↦ period H ∣ n+1).image (fun H ↦ (central H).val) := by
    ext z
    rw [param_iff,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨H,rfl,g⟩ := LocalSize.hit h
      exact ⟨H,Finset.mem_filter.mpr
        ⟨mem_cutoff.mpr ((Nat.le_of_dvd (Nat.succ_pos _) g).trans v),g⟩,rfl⟩
    rintro ⟨H,b,rfl⟩
    exact (center_row H).mpr (Finset.mem_filter.mp b).2
  have f : critical n x = ∏ z ∈ CenterCount.params n 0, (x-z) := by
    simpa only [CenterCount.at_zero,CenterCount.factors] using
      CenterCount.product (Nat.zero_le n) x
  rw [f,w,Finset.prod_image]
  intro G _ H _ b
  exact by_contra fun t ↦ central_separate t b

public lemma whole_step (v : n < N) (x : ℂ) :
    Cluster.block c (n+1) (cutoff N) x =
      Cluster.block c n (cutoff N) x * (critical n x / critical n c) := by
  rw [row_factorization v x,row_factorization v c,← Finset.prod_div_distrib,
    Finset.prod_filter,Cluster.block,Cluster.block,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro G _
  rw [Cluster.piece,Cluster.piece,Nat.succ_div,pow_add]
  split <;> simp

public lemma noncentral (s : c ∉ attracting) (n : ℕ) : critical n c ≠ 0 := by
  intro e
  obtain ⟨G,rfl,_⟩ := LocalSize.hit e
  exact sub_center s G (sub_self _)

public theorem whole (s : c ∉ attracting) (v : n ≤ N) (x : ℂ) :
    dyn x n = Cluster.block c n (cutoff N) x * dyn c n := by
  induction n with
  | zero =>
    have b (x : ℂ) : dyn x 0 = 1 := rfl
    simp [b,Cluster.block,Cluster.piece]
  | succ n ih =>
    rw [whole_step v,dyn_succ,dyn_succ,ih (by omega)]
    have u := noncentral s n
    field_simp

/-- The complete weighted product of all competing centers. At a
record time this has no loss from restricting to a parameter disk. -/
@[expose] public def allInfluence (c : ℂ) (n : ℕ) (H : ↑components) :=
  influence c n H ((cutoff n).erase H)

public theorem whole_identity (s : c ∉ attracting) (h : period H ≤ n) :
    (dist c (central H).val * Periods.jac H)^(n/period H) * ‖dyn c (n%period H)‖ =
      allInfluence c n H * ‖dyn c n‖ := by
  let I := (cutoff n).erase H
  have t : H ∉ I := Finset.notMem_erase _ _
  have o : insert H I = cutoff n :=
    Finset.insert_erase (mem_cutoff.mpr h)
  have e : ∀ x, dyn x n = Cluster.block c n (insert H I) x * dyn c n := by
    rw [o]
    exact whole s le_rfl
  have z := Cluster.remainder (H:=H) (g:=fun _ ↦ dyn c n) s t
    (fun _ ↦ analyticAt_const) e
  have b : 0 < ‖Cluster.block c (n%period H) I (central H)‖ :=
    norm_pos_iff.mpr (block_off s t _)
  have u := whole s (Nat.mod_le n (period H)) (central H).val
  rw [← o,Cluster.block,Finset.prod_insert t,Cluster.piece,Nat.div_eq_of_lt
    (Nat.mod_lt n (period_pos H)),pow_zero,one_mul] at u
  rw [Cluster.cancel] at z
  change dyn (central H) (n%period H) = Cluster.block c (n%period H) I (central H) *
    dyn c (n%period H) at u
  rw [u,norm_mul] at z
  apply mul_left_cancel₀ b.ne'
  change _ = _ * (influence c n H I * _)
  exact (by ring : _ = (dist c (central H).val * Periods.jac H)^(n/period H) *
    (‖Cluster.block c (n%period H) I (central H)‖ * ‖dyn c (n%period H)‖)).trans
    (z.symm.trans (by ring))

public theorem whole_record (s : c ∉ attracting) (v : Low c C n) (h : period H ≤ n) :
    (dist c (central H).val * Periods.jac H)^(n/period H) ≤ allInfluence c n H * C := by
  have e : 0 ≤ allInfluence c n H := Finset.prod_nonneg (fun _ _ ↦ by positivity)
  have d : 0 < ‖dyn c (n%period H)‖ :=
    norm_pos_iff.mpr (dyn_before_return (fun i _ ↦ noncentral s i))
  apply le_of_mul_le_mul_right _ d
  rw [whole_identity s h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v _ (Nat.mod_le _ _)) e

end
end MandelbrotArea.Periods.Distortion
