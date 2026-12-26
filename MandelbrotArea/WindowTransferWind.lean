module

public import MandelbrotArea.WindowTransferBasic
import MandelbrotArea.WindowTransferFactor
import MandelbrotArea.DiskIndexRemove
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Equality of root counts from a continuous boundary logarithm
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

open Parapuzzle.DiskIndex

private def linearProduct (s : Multiset ℂ) (z : ℂ) : ℂ :=
  (s.map (fun w ↦ z - w)).prod

private lemma continuous_linearProduct (s : Multiset ℂ) :
    Continuous (linearProduct s) := by
  unfold linearProduct
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact continuous_const
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (continuous_id'.sub (continuous_const (y := w))).mul ih

private lemma linearProduct_ne {D : Set ℂ} (P : ℂ[X]) (z : ℂ) (m : z ∈ Dᶜ) :
    linearProduct (inside D P) z ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨w,hw,e⟩ := Multiset.mem_map.mp h
  exact m ((sub_eq_zero.mp e).symm ▸ (Multiset.mem_filter.mp hw).2)

private lemma power_linearProduct {R : ℝ} (s : Multiset ℂ)
    (h : ∀ z ∈ s, z ∈ ball (0:ℂ) R) :
    Power (linearProduct s) 0 s.card (sphere 0 R) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero, power_zero]
    exact ⟨fun _ ↦ 0, continuousOn_const, by simp [linearProduct]⟩
  | cons w s ih =>
    have hw := power_shift (h w (Multiset.mem_cons_self _ _))
    have hs := ih (fun z m ↦ h z (Multiset.mem_cons_of_mem m))
    rw [Multiset.card_cons, Nat.add_comm]
    exact (hw.mul hs).congr (fun z _ ↦ by simp [linearProduct])

private lemma regular_factor {D : Set ℂ} {P : ℂ[X]} (o : IsOpen D)
    (p : P ≠ 0) (h : ∀ z ∈ frontier D, P.eval z ≠ 0) :
    ∃ A : ℂ[X], (∀ z ∈ closure D, A.eval z ≠ 0) ∧
      ∀ z, P.eval z = A.eval z * linearProduct (inside D P) z := by
  obtain ⟨A,a,e⟩ := inside_factor (D := D) p
  refine ⟨A,?_,e⟩
  intro z hz
  by_cases x : z ∈ D
  · exact a z x
  intro y
  apply h z (o.frontier_eq.symm ▸ show z ∈ closure D \ D from ⟨hz,x⟩)
  rw [e z,y,zero_mul]

/-- A continuous boundary logarithm identifies the two interior root
counts, even when the bounded open window has several components. -/
public theorem count_eq {D : Set ℂ} {P Q : ℂ[X]} {g : ℂ → ℂ}
    (o : IsOpen D) (b : Bornology.IsBounded D)
    (p : P ≠ 0) (q : Q ≠ 0)
    (hp : ∀ z ∈ frontier D, P.eval z ≠ 0) (hq : ∀ z ∈ frontier D, Q.eval z ≠ 0)
    (k : ContinuousOn g (frontier D))
    (e : ∀ z ∈ frontier D, Complex.exp (g z) = P.eval z / Q.eval z) :
    (inside D P).card = (inside D Q).card := by
  obtain ⟨A,a,i⟩ := regular_factor o p hp
  obtain ⟨B,d,j⟩ := regular_factor o q hq
  have logged : Logged (fun z ↦ P.eval z / Q.eval z) (frontier D) := ⟨g,k,e⟩
  obtain ⟨L,l,n,t⟩ := logged.fill isClosed_frontier
  -- Cancel the interior roots in the polynomial ratio, then divide it by
  -- the extended boundary ratio to match the two products outside.
  let U := linearProduct (inside D P)
  let V := linearProduct (inside D Q)
  let F := fun z ↦ A.eval z / B.eval z / L z
  let G := fun z ↦ V z / U z
  have cf : ContinuousOn F (closure D) :=
    (A.continuous.continuousOn.div B.continuous.continuousOn d).div l.continuousOn
      (fun z _ ↦ n z)
  have cg : ContinuousOn G (closure Dᶜ) := by
    rw [o.isClosed_compl.closure_eq]
    exact (continuous_linearProduct _).continuousOn.div
      (continuous_linearProduct _).continuousOn (linearProduct_ne P)
  have agree (z : ℂ) (hz : z ∈ frontier D) : F z = G z := by
    obtain ⟨x,y⟩ := show z ∈ closure D \ D from o.frontier_eq ▸ hz
    have da := a z x
    have db := d z x
    have du := linearProduct_ne P z y
    have dv := linearProduct_ne Q z y
    dsimp only [F,G,U,V]
    simp only [t hz, i z, j z]
    field_simp
  have cont := continuous_piecewise agree cf cg
  have nz (z : ℂ) (_ : z ∈ univ) : D.piecewise F G z ≠ 0 := by
    by_cases x : z ∈ D
    · rw [piecewise_eq_of_mem _ _ _ x]
      exact div_ne_zero (div_ne_zero (a z (subset_closure x)) (d z (subset_closure x))) (n z)
    rw [piecewise_eq_of_notMem _ _ _ x]
    exact div_ne_zero (linearProduct_ne Q z x) (linearProduct_ne P z x)
  -- On a large circle, multiplying the first product by this function
  -- gives the second product without changing the winding index.
  have zero := convex_log convex_univ (mem_univ (0:ℂ)) cont.continuousOn nz
  obtain ⟨R,r,s⟩ := b.subset_ball_lt 0 (0:ℂ)
  have power (T : ℂ[X]) := power_linearProduct (R := R) (inside D T)
    (fun _ m ↦ s (Multiset.mem_filter.mp m).2)
  apply Power.unique _ (power Q) r
  apply ((power P).mul_logged (zero.mono (subset_univ (sphere (0:ℂ) R)))).congr
  intro z hz
  have x : z ∉ D := fun i ↦ (mem_ball.mp (s i)).ne (mem_sphere.mp hz)
  change U z * D.piecewise F G z = V z
  rw [piecewise_eq_of_notMem _ _ _ x]
  exact mul_div_cancel₀ _ (linearProduct_ne P z x)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
