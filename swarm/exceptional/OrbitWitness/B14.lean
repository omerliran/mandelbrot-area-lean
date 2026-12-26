import OrbitWitness.B13
namespace OrbitWitness

theorem accepted : MeasureTheory.volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧
  MandelbrotArea.Periods.NoRenormalization c ∧ MandelbrotArea.Periods.CriticalRecurrent c ∧
  ¬ MandelbrotArea.Periods.Indifferent c} = 0 := MandelbrotArea.Periods.Parapuzzle.boundary_nr_null
#print axioms accepted

end OrbitWitness
