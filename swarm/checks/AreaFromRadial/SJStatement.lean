import SJParent
import SJPremise1
import SJPremise2
import SJPremise3

def SJGoal.stmt : Prop :=
  SJGoal.premise1 → SJGoal.premise2 → SJGoal.premise3 → SJGoal.parent
