module

public import MandelbrotArea.WindowTransferBasic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithm of the ratio along a window boundary

Lift the normalized path in the punctured plane starting at one. Its
lifted endpoint is a continuous function of the path and the avoided
point, constant under admissible endpoint-preserving homotopy.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

/-- Paths from zero to `a` in the complement of `b`. -/
@[expose] public def ratioPaths (a b : ℂ) : Set C(I,ℂ) :=
  {γ | γ 0 = 0 ∧ γ 1 = a ∧ ∀ t, γ t ≠ b}

/-- A pointwise choice of path classes with continuous local representatives.
The reference paths `γ` have no continuity requirement. -/
@[expose] public def RatioCarry (S : Set ℂ) (u w : ℂ → ℂ) : Prop :=
  ContinuousOn u S ∧ ContinuousOn w S ∧
    ∃ γ : ℂ → C(I,ℂ), (∀ x ∈ S, γ x ∈ ratioPaths (u x) (w x)) ∧
      ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, U ⊆ S ∧ ∃ θ : ℂ → C(I,ℂ), ContinuousOn θ U ∧
        ∀ y ∈ U, JoinedIn (ratioPaths (u y) (w y)) (γ y) (θ y)

/-- A relative neighborhood cover can be used directly. The overlap condition
includes `i = j`, which gives admissibility of each local path. -/
public theorem RatioCarry.of_cover {S : Set ℂ} {u w : ℂ → ℂ}
    (cu : ContinuousOn u S) (cw : ContinuousOn w S)
    {ι : Type*} (U : ι → Set ℂ) (θ : ι → ℂ → C(I,ℂ))
    (cover : ∀ x ∈ S, ∃ i, U i ∈ 𝓝[S] x)
    (cont : ∀ i, ContinuousOn (θ i) (S ∩ U i))
    (overlap : ∀ i j, ∀ y ∈ S, y ∈ U i → y ∈ U j →
      JoinedIn (ratioPaths (u y) (w y)) (θ i y) (θ j y)) :
    RatioCarry S u w := by
  let k := fun x (hx : x ∈ S) ↦ (cover x hx).choose
  have n (x) (hx : x ∈ S) : U (k x hx) ∈ 𝓝[S] x := (cover x hx).choose_spec
  have m (x) (hx : x ∈ S) : x ∈ U (k x hx) := mem_of_mem_nhdsWithin hx (n x hx)
  let γ := fun x ↦ if hx : x ∈ S then θ (k x hx) x else 0
  have j (i) (x) (hx : x ∈ S) (hi : x ∈ U i) :
      JoinedIn (ratioPaths (u x) (w x)) (γ x) (θ i x) := by
    simpa only [γ,dite_eq_left hx] using overlap _ i x hx (m x hx) hi
  refine ⟨cu,cw,γ,fun x hx ↦ (j _ x hx (m x hx)).source_mem,fun x hx ↦ ?_⟩
  exact ⟨S ∩ U (k x hx),inter_mem self_mem_nhdsWithin (n x hx),inter_subset_left,
    θ (k x hx),cont _,fun y hy ↦ j _ y hy.1 hy.2⟩

/-- The two endpoint differences are nonzero by avoidance. -/
public theorem RatioCarry.nonzero {S : Set ℂ} {u w : ℂ → ℂ}
    (h : RatioCarry S u w) {z : ℂ} (hz : z ∈ S) : w z ≠ 0 ∧ w z - u z ≠ 0 := by
  obtain ⟨γ,m,_⟩ := h.2.2
  obtain ⟨start,finish,avoid⟩ := m z hz
  exact ⟨fun e ↦ avoid 0 (start.trans e.symm),
    sub_ne_zero.mpr (fun e ↦ avoid 1 (finish.trans e.symm))⟩

private def admissible : Set (ℂ × C(I,ℂ)) :=
  {p | p.2 0 = 0 ∧ ∀ t, p.2 t ≠ p.1}

/-- Lift once on the whole space of pairs, allowing both entries to vary. -/
private lemma path_log :
    ∃ L : ℂ × C(I,ℂ) → ℂ, ContinuousOn L admissible ∧
      ∀ p ∈ admissible, Complex.exp (L p) = (p.1 - p.2 1) / p.1 := by
  have nz (p : ↥admissible) : p.val.1 ≠ 0 :=
    fun e ↦ p.property.2 0 (p.property.1.trans e.symm)
  have c : Continuous (fun p : I × ↥admissible ↦ p.2.val.1) :=
    (continuous_subtype_val.comp continuous_snd).fst
  have d : Continuous (fun p : I × ↥admissible ↦ p.2.val.2 p.1) :=
    (continuous_subtype_val.comp continuous_snd).snd.eval continuous_fst
  let F : C(I × ↥admissible,{z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨(p.2.val.1 - p.2.val.2 p.1) / p.2.val.1,
      div_ne_zero (sub_ne_zero.mpr (p.2.property.2 p.1).symm) (nz p.2)⟩,
      ((c.sub d).div c (fun p ↦ nz p.2)).subtype_mk _⟩
  let G : C(↥admissible,ℂ) := ⟨fun _ ↦ 0,continuous_const⟩
  have r (p : ↥admissible) :
      F (0,p) = (⟨Complex.exp (G p),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change (p.val.1 - p.val.2 0) / p.val.1 = Complex.exp 0
    rw [p.property.1,sub_zero,div_self (nz p),Complex.exp_zero]
  let H := Complex.isCoveringMap_exp.liftHomotopy F G r
  let R : C(↥admissible,ℂ) :=
    ⟨fun p ↦ H (1,p),H.continuous.comp (continuous_const.prodMk continuous_id')⟩
  have e (p : ↥admissible) : Complex.exp (R p) = (p.val.1 - p.val.2 1) / p.val.1 :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F G r) (1,p))
  let L := fun p ↦ if hp : p ∈ admissible then R ⟨p,hp⟩ else 0
  have eq : admissible.domRestrict L = R := by ext p; simp [L]
  refine ⟨L,continuousOn_iff_continuous_domRestrict.mpr (eq.symm ▸ R.continuous),?_⟩
  intro p hp
  simpa only [L,dite_eq_left hp] using e ⟨p,hp⟩

private lemma path_log_eq {L : ℂ × C(I,ℂ) → ℂ} (co : ContinuousOn L admissible)
    (eq : ∀ p ∈ admissible, Complex.exp (L p) = (p.1 - p.2 1) / p.1)
    {a b : ℂ} {γ θ : C(I,ℂ)} (j : JoinedIn (ratioPaths a b) γ θ) :
    L (b,γ) = L (b,θ) := by
  obtain ⟨p,hp⟩ := j
  have mem (t : I) : (b,p t) ∈ admissible := ⟨(hp t).1,(hp t).2.2⟩
  let f := fun t : I ↦ L (b,p t)
  have c : Continuous f := co.comp_continuous (continuous_const.prodMk p.continuous) mem
  have e (t : I) : Complex.exp (f t) = (b-a)/b := by
    rw [show f t = L (b,p t) from rfl,eq _ (mem t)]
    simp only [(hp t).2.1]
  have u : f 0 = f 1 := Complex.isCoveringMap_exp.const_of_comp c
    (fun t s ↦ Subtype.ext ((e t).trans (e s).symm)) 0 1
  simpa [f] using u

/-- Compatible local representatives give one continuous logarithm on `S`. -/
public theorem log_ratio {S : Set ℂ} {u w : ℂ → ℂ} (h : RatioCarry S u w) :
    ∃ g : ℂ → ℂ, ContinuousOn g S ∧ ∀ z ∈ S, Complex.exp (g z) = (w z-u z)/w z := by
  obtain ⟨_,cw,γ,mem,localc⟩ := h
  obtain ⟨L,co,eq⟩ := path_log
  refine ⟨fun x ↦ L (w x,γ x),?_,?_⟩
  · intro x hx
    obtain ⟨U,hu,s,θ,t,j⟩ := localc x hx
    have maps : MapsTo (fun y ↦ (w y,θ y)) U admissible := by
      intro y hy
      exact ⟨(j y hy).target_mem.1,(j y hy).target_mem.2.2⟩
    have c : ContinuousOn (fun y ↦ L (w y,γ y)) U :=
      (co.comp ((cw.mono s).prodMk t) maps).congr (fun y hy ↦ path_log_eq co eq (j y hy))
    exact (c x (mem_of_mem_nhdsWithin hx hu)).mono_of_mem_nhdsWithin hu
  · intro z hz
    have m : (w z,γ z) ∈ admissible := ⟨(mem z hz).1,(mem z hz).2.2⟩
    simpa only [(mem z hz).2.1] using eq _ m

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
