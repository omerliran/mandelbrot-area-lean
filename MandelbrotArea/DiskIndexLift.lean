module

public import MandelbrotArea.GraphThrough
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Logarithm lifting on punctured disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

open Complex

/-- A continuous choice of a logarithm on an arbitrary subset. -/
@[expose] public def Logged (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g S ∧ ∀ z ∈ S, exp (g z) = f z

public lemma Logged.mono (l : Logged f S) (v : T ⊆ S) : Logged f T := by
  obtain ⟨g,d,e⟩ := l
  exact ⟨g,d.mono v,fun z h ↦ e z (v h)⟩

public lemma Logged.nonzero (l : Logged f S) (m : z ∈ S) : f z ≠ 0 := by
  obtain ⟨g,_,e⟩ := l
  rw [← e z m]
  exact exp_ne_zero _

public lemma Logged.congr (l : Logged f S) (e : EqOn f g S) : Logged g S := by
  obtain ⟨h,d,v⟩ := l
  exact ⟨h,d,fun z m ↦ (v z m).trans (e m)⟩

public lemma Logged.mul (l : Logged f S) (m : Logged g S) :
    Logged (fun z ↦ f z * g z) S := by
  obtain ⟨F,d,b⟩ := l
  obtain ⟨G,e,c⟩ := m
  exact ⟨fun z ↦ F z + G z,d.add e,fun z t ↦ by rw [exp_add,b z t,c z t]⟩

public lemma Logged.pow (l : Logged f S) (i : ℕ) : Logged (fun z ↦ f z^i) S := by
  obtain ⟨g,d,e⟩ := l
  exact ⟨fun z ↦ i*g z,continuousOn_const.mul d,
    fun z m ↦ by rw [exp_nat_mul,e z m]⟩

public lemma Logged.inv (l : Logged f S) : Logged (fun z ↦ (f z)⁻¹) S := by
  obtain ⟨g,d,e⟩ := l
  exact ⟨fun z ↦ -g z,d.neg,fun z h ↦ by rw [exp_neg,e z h]⟩

private lemma from_subtype (G : C(S,ℂ)) (e : ∀ z : S, exp (G z) = f z) : Logged f S := by
  let g := fun z ↦ if h : z ∈ S then G ⟨z,h⟩ else 0
  have k : S.domRestrict g = G := by ext z; simp [g]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr (k.symm ▸ G.continuous),?_⟩
  intro z h
  simpa only [g,dite_eq_left h] using e ⟨z,h⟩

/-- Lift a homotopy from a set with a chosen logarithm to all of S.
The intermediate maps need only land in the region of nonvanishing. -/
private lemma pull_log {H : I × S → ℂ} (u : Continuous H)
    (m : ∀ z, H z ∈ T) (d : ContinuousOn f T) (n : ∀ z ∈ T, f z ≠ 0)
    (q : ∀ z : S, H (0,z) ∈ V) (a : ∀ z : S, H (1,z) = z) (l : Logged f V) :
    Logged f S := by
  obtain ⟨g,b,e⟩ := l
  let F : C(I × S,{z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨f (H z),n _ (m z)⟩,(d.comp_continuous u m).subtype_mk _⟩
  let G : C(S,ℂ) := ⟨fun z ↦ g (H (0,z)),
    b.comp_continuous (u.comp (continuous_const.prodMk continuous_id')) q⟩
  have r (z : S) : F (0,z) = (⟨exp (G z),exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (e _ (q z)).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy F G r
  let R : C(S,ℂ) := ⟨fun z ↦ L (1,z),L.continuous.comp (continuous_const.prodMk continuous_id')⟩
  apply from_subtype R
  intro z
  have j : exp (R z) = f (H (1,z)) := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F G r) (1,z))
  rwa [a] at j

/-- Every nonvanishing function on a convex set admits a logarithm. -/
public lemma convex_log (k : Convex ℝ S) (b : x ∈ S) (d : ContinuousOn f S)
    (n : ∀ z ∈ S, f z ≠ 0) : Logged f S := by
  let H := fun p : I × S ↦ (1-(p.1:ℝ)) • x + (p.1:ℝ) • (p.2:ℂ)
  have m (p) : H p ∈ S := k b p.2.property (sub_nonneg.mpr p.1.property.2) p.1.property.1
    (sub_add_cancel _ _)
  refine pull_log (S:=S) (H:=H) (V:={x}) (by unfold H; fun_prop) m d n
    (fun z ↦ by simp [H]) (fun z ↦ by simp [H]) ?_
  refine ⟨fun _ ↦ log (f x),continuousOn_const,?_⟩
  rintro z (rfl : z = x)
  exact exp_log (n _ b)

/-- Radial deformation from the punctured closed disk to its boundary
propagates a boundary logarithm inwards. -/
public theorem radial_log (p : 0 < r) (d : ContinuousOn f (closedBall x r \ {x}))
    (n : ∀ z ∈ closedBall x r \ {x}, f z ≠ 0) (l : Logged f (sphere x r)) :
    Logged f (closedBall x r \ {x}) := by
  let S := closedBall x r \ {x}
  have b (z : S) : 0 < ‖(z:ℂ)-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr z.property.2)
  let u := fun p : I × S ↦ (1-(p.1:ℝ))*(r/‖(p.2:ℂ)-x‖) + (p.1:ℝ)
  let H := fun p : I × S ↦ x + u p • ((p.2:ℂ)-x)
  have g : Continuous u := ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.div ((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).norm (fun p ↦ (b p.2).ne'))).add
          (continuous_subtype_val.comp continuous_fst)
  have j (z : I × S) : dist (H z) x = (1-(z.1:ℝ))*r + (z.1:ℝ)*‖(z.2:ℂ)-x‖ := by
    have a : 0 ≤ u z := add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2)
      (div_nonneg p.le (b z.2).le)) z.1.property.1
    unfold H
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg a]
    unfold u
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ (b z.2).ne']
  refine pull_log (S:=S) (H:=H) (by unfold H; fun_prop) ?_ d n ?_
    (fun z ↦ by simp [H,u]) l
  · intro z
    have u₀ : ‖(z.2:ℂ)-x‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp z.2.property.1
    have l₀ := z.1.property.1
    have l₁ := z.1.property.2
    exact ⟨mem_closedBall.mpr (by rw [j]; nlinarith),show H z ≠ x from dist_pos.mp
      (by rw [j]; nlinarith [b z.2])⟩
  intro z
  rw [mem_sphere,j]
  simp

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
