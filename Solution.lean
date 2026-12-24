module
public import ObservationA

@[expose] public section
open Ducci.ObservedA

namespace DucciClaims

theorem observed_grid0 : result grid0 16 1072 18399 :=
  Ducci.ObservedA.certified_grid0

theorem observed_grid1 : result grid1 16 300 8050 :=
  Ducci.ObservedA.certified_grid1

theorem observed_grid2 : result grid2 16 476 13470 :=
  Ducci.ObservedA.certified_grid2

theorem observed_grid3 : result grid3 16 161 6105 :=
  Ducci.ObservedA.certified_grid3

theorem observed_grid4 : result grid4 16 127 4114 :=
  Ducci.ObservedA.certified_grid4

theorem observed_grid5 : result grid5 16 311 11920 :=
  Ducci.ObservedA.certified_grid5

theorem observed_grid6 : result grid6 16 47 998 :=
  Ducci.ObservedA.certified_grid6

theorem observed_grid_matrix0 : result grid_matrix0 16 74 4254 :=
  Ducci.ObservedA.certified_grid_matrix0

theorem observed_contact0 : count contact0 = 264 ∧ distribution contact0 256 0 = 0 ∧ distribution contact0 256 1 = 68 ∧ distribution contact0 256 2 = 137 ∧ distribution contact0 256 3 = 59 :=
  Ducci.ObservedA.certified_contact0

theorem observed_rank0 : result rank0 128 2832 2832 :=
  Ducci.ObservedA.certified_rank0

end DucciClaims
