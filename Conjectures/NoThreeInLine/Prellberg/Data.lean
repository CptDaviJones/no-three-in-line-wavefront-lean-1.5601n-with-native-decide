import Conjectures.NoThreeInLine.Prellberg.Tables
import Mathlib

namespace Wavefront.Prellberg

open Finset
theorem total : ∑ i ∈ range 40, ∑ j ∈ range 40, H i j = 24961591174 := by decide +kernel
theorem bound : ∀ i j : Fin 40, H i j ≤ 55661110 := by decide +kernel
theorem symm : ∀ i j : Fin 40, H i j = H j i := by decide +kernel
theorem symmPhi : ∀ i j : Fin 41, Phi i j = Phi j i := by decide +kernel

end Wavefront.Prellberg
