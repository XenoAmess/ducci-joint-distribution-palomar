module
public import ObservationC

@[expose] public section
open Ducci.ObservedC

namespace DucciClaims

theorem observed_coordinates0 : count coordinates0 = 51712 ∧ coordinates0.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates0

theorem observed_coordinates1 : count coordinates1 = 32768 ∧ coordinates1.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates1

theorem observed_coordinates2 : count coordinates2 = 56704 ∧ coordinates2.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates2

theorem observed_coordinates3 : count coordinates3 = 72192 ∧ coordinates3.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates3

theorem observed_coordinates4 : count coordinates4 = 234208 ∧ coordinates4.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates4

theorem observed_coordinates5 : count coordinates5 = 50144 ∧ coordinates5.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates5

theorem observed_coordinates6 : count coordinates6 = 23144 ∧ coordinates6.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates6

theorem observed_coordinates7 : count coordinates7 = 10569 ∧ coordinates7.all (coordinates 4194304) = true :=
  Ducci.ObservedC.certified_coordinates7

end DucciClaims
