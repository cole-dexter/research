import TriangleCluster
import SpectrumClassData

/-! Spacing of local triangle counts for symmetric uniform neighborhood systems.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset TriangleSpectrum
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

theorem uniform_row_bands (rows : V → Finset V) (r δ : ℕ) (hr : 0<r)
    (size : ∀ v, (rows v).card=r+1) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (defect : ∀ v, rowLoss rows v=2*δ) :
    ∃ x : ℕ, |((2*δ : ℕ):ℤ) - ((r*x : ℕ):ℤ)| ≤ (128*(1+δ/r)^2 : ℕ) := by
  apply bands_of_local r δ hr
  intro T ht small narrow
  subst T
  rw [pow_two] at small
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  let H := cluster rows (r+1) u
  have loss (v : V) := (defect v).le
  have eq := close_equivalence (Nat.succ_pos r) size loss small
  obtain ⟨mem,tail,holes,_,_⟩ := cluster_local (Nat.succ_pos r) size sym loss small u
  apply data_of_class rows H u mem r δ _ narrow size tail holes
  intro v hv
  have ident : cluster rows (r+1) v = H := cluster_eq_of_mem eq hv
  have loc := cluster_local (Nat.succ_pos r) size sym loss small v
  dsimp only at loc
  rw [ident] at loc
  obtain ⟨_,a,f,ins,outs⟩ := loc
  have bounds := block_error rows sym (rows v) H _ a f ins (fun y hy => outs y (mem_sdiff.mp hy).2)
  have miss : missing rows (rows v)=2*δ := (rowLoss_eq_missing size v).symm.trans (defect v)
  simpa only [size,miss] using bounds

end TriangleRegular
