module

public import MandelbrotArea.StationaryTest
public import MandelbrotArea.StationaryZoom
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-!
# The primitive test in nearest-neighbor coordinates

The change in the normalized prefix over one return is a divided
difference times the displacement in the source chart. The same
scaling cancels from the test product pulled back along that prefix.
-/

open Function Metric

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

variable (S : Focus)

/-- Displacement of the return measured in the source chart. -/
@[expose] public def v (x : ℂ) := S.V (S.Ψ x) / S.ℓ

/-- Displacement at a transported point measured in the target scale. -/
@[expose] public def U (k : ℕ) (x : ℂ) := S.V (S.Y k x) / S.D k

public lemma v_entire : Differentiable ℂ S.v := by
  have d : Differentiable ℂ S.Ψ :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  exact (S.V_entire.comp d).div_const _

public lemma U_entire (k : ℕ) : Differentiable ℂ (S.U k) :=
  (S.V_entire.comp (S.Y_entire k)).div_const _

public lemma W_entire (k : ℕ) : Differentiable ℂ (S.W k) :=
  ((S.G_entire k).sub (differentiable_const _)).div_const _

public lemma D_ne {k : ℕ} (hk : k ≤ S.p) : S.D k ≠ 0 := mul_ne_zero S.scale_ne (S.d_ne hk)

public lemma v_eq (x : ℂ) : S.v x = (S.Hret x - x) / (S.μ - 1) := by
  have ret : S.F (S.Ψ x) = S.Ψ (S.Hret x) := (S.psi_back _).symm
  rw [v,Sample.V,ret,Ψ,Ψ,add_sub_add_left_eq_sub,← mul_sub,div_right_comm,
    mul_div_cancel_left₀ _ S.scale_ne]

/-- Commutation with the return gives the exact divided difference,
including at fixed points of the return. -/
public lemma U_eq {k : ℕ} (hk : k ≤ S.p) (x : ℂ) :
    S.U k x = dslope (S.W k) x (S.Hret x) * S.v x := by
  have comm : S.F (S.Y k x) = S.Y k (S.Hret x) := by
    simp only [Sample.F,Hret,G,Y,comp_apply,S.psi_back]
    rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm]
  have nz : S.μ - 1 ≠ 0 := sub_ne_zero.mpr fun e ↦ S.lo.ne' (by rw [← Sample.μ,e,norm_one])
  have diff := sub_smul_dslope (S.W k) x (S.Hret x)
  rw [smul_eq_mul,mul_comm] at diff
  apply mul_right_cancel₀ nz
  rw [mul_assoc,S.v_eq,div_mul_cancel₀ _ nz,diff,U,Sample.V,comm,div_right_comm,
    div_mul_cancel₀ _ nz,div_eq_iff (S.D_ne hk),mul_comm _ (S.D k)]
  rw [W,W,← sub_div,sub_sub_sub_cancel_right,D,mul_assoc,mul_div_cancel₀ _ (S.d_ne hk),
    G,comp_apply,comp_apply,back,back,← sub_div,sub_sub_sub_cancel_right,
    mul_div_cancel₀ _ S.scale_ne]

public lemma W_deriv {k : ℕ} (hk : k ≤ S.p) (x : ℂ) :
    deriv (S.W k) x = deriv (S.G k) x / S.d k := by
  have d := (((S.G_entire k x).hasDerivAt.sub_const (S.G k 0)).div
    (hasDerivAt_const x (S.d k)) (S.d_ne hk))
  rw [mul_zero,sub_zero,sq,mul_div_mul_right _ _ (S.d_ne hk)] at d
  exact d.deriv

/-- Test product in the transported chart, expressed through the
pullback of the differential and the two normalized functions. -/
public lemma test_identity {k : ℕ} {x : ℂ} (hk : k ≤ S.p)
    (off : ∀ i < S.p, S.Y k x ≠ S.X i) (nz : 0 ≠ deriv (S.W k) x) :
    deriv (S.Y k) x * S.J (S.Y k x) =
      pull S.Q (S.Y k) x * S.U k x * (deriv (S.U k) x - deriv (S.W k) x) /
        (deriv (S.W k) x)^2 := by
  have dy : deriv (S.Y k) x = S.D k * deriv (S.W k) x := by
    rw [S.W_deriv hk,(S.G_hasDerivAt k x).deriv,(S.Y_hasDerivAt k x).deriv,D,
      mul_assoc,mul_div_cancel₀ _ (S.d_ne hk),mul_comm]
  have du : deriv (S.U k) x = deriv S.V (S.Y k x) * deriv (S.Y k) x / S.D k :=
    (((S.V_entire _).hasDerivAt.comp x (S.Y_entire k x).hasDerivAt).div_const _).deriv
  rw [dy,mul_left_comm,mul_div_cancel_left₀ _ (S.D_ne hk)] at du
  have val : S.V (S.Y k x) = S.D k * S.U k x := (mul_div_cancel₀ _ (S.D_ne hk)).symm
  rw [S.J_eq off,pull,du,dy,val,eq_div_iff (pow_ne_zero _ nz.symm)]
  ring

/-- The prefixes start at all marks, in cyclic order starting at h.
Their endpoints are the corresponding translates of the nearest mark. -/
public theorem test_chart {C : ℂ} (ne : C ≠ 0)
    (b : ∀ k < S.p, ∀ x ∈ sphere (0:ℂ) (3/2),
      ‖deriv (S.Y k) x * S.J (S.Y k x) / C - 1‖ ≤ 1/2) : False := by
  let a := fun i ↦ (i + S.p - S.h) % S.p
  have lt (i) : a i < S.p := Nat.mod_lt _ S.pos
  refine S.test ne (Y := fun i ↦ S.Y (a i)) (fun i _ ↦ S.Y_entire _) ?_ ?_
    (fun i _ ↦ b _ (lt i))
  · intro i hi
    have hit : (S.h + a i) % S.p = i := by
      unfold a
      rw [Nat.add_mod_mod,Nat.add_sub_of_le (S.hh.le.trans (Nat.le_add_left _ _)),
        Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    rw [Y,comp_apply,S.psi_zero,S.rotate S.hh,hit]
  · intro i _
    exact ⟨(S.j+a i)%S.p,Nat.mod_lt _ S.pos,by rw [Y,comp_apply,S.psi_one,S.rotate S.hj]⟩

end
end MandelbrotArea.Periods.Stationary.Focus
