module

public import MandelbrotArea.LowCollarBasic

/-!
# Holomorphic lifts in the height-one strip

The disk covering supplies the prescribed lift. The channel and its
inverse transport existence and uniqueness into the coordinates of
any chosen end.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {U : Set ℂ} {x y : ℂ} {f g : ℂ → ℂ}

public theorem Layout.lift_strip (S : Layout Idx) (i : Idx)
    (o : IsOpen U) (a : IsSimplyConnected U)
    (c : AnalyticOnNhd ℂ f U) (m : MapsTo f U S.region)
    (b : x ∈ U) (d : y ∈ band 1) (e : S.strip i y = f x) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ MapsTo g U (band 1) ∧
      (∀ z ∈ U, S.strip i (g z) = f z) ∧ g x = y := by
  have k := (S.turn i).ordered.toEnds
  obtain ⟨h,l,v⟩ := S.cover.lift S.domain o a c m b (k.to_disk d)
    ((k.project S.cover d).symm.trans e)
  refine ⟨channel (S.left i) (S.right i) ∘ h,k.channel_reg.comp l.analytic l.into,
    k.to_band.comp l.into,?_,?_⟩
  · intro z hz
    exact (k.project S.cover (k.to_band (l.into hz))).trans
      ((congrArg S.proj (k.inverse.1 (l.into hz))).trans (l.over z hz))
  rw [comp_apply,v,k.inverse.2 d]

public theorem Layout.strip_unique (S : Layout Idx) (i : Idx)
    (o : IsOpen U) (a : IsPreconnected U)
    (c : AnalyticOnNhd ℂ f U) (m : MapsTo f U (band 1))
    (d : AnalyticOnNhd ℂ g U) (n : MapsTo g U (band 1))
    (q : ∀ z ∈ U, S.strip i (f z) = S.strip i (g z))
    (b : x ∈ U) (e : f x = g x) : EqOn f g U := by
  have k := (S.turn i).ordered.toEnds
  let h := unchannel (S.left i) (S.right i)
  have l : Raises S.proj (S.strip i ∘ f) U (h ∘ f) :=
    ⟨k.unchannel_reg.comp c m,k.to_disk.comp m,fun _ u => (k.project S.cover (m u)).symm⟩
  have r : Raises S.proj (S.strip i ∘ f) U (h ∘ g) :=
    ⟨k.unchannel_reg.comp d n,k.to_disk.comp n,
      fun z u => (k.project S.cover (n u)).symm.trans (q z u).symm⟩
  have t := l.unique r S.cover S.domain o a b (congrArg h e)
  exact fun _ u => k.reverse_chart.injOn (m u) (n u) (t u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
