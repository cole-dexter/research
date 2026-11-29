import PalTranslations
import Mathlib.GroupTheory.Perm.Fin

/-!
# Lexicographic codes for the permutations of four points

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

Both tables use little-endian fields. An image row has four two-bit
entries; a multiplication row has twenty-four five-bit entries.
Multiplication applies the right factor first, as in Mathlib.
-/

namespace PalindromeHamiltonian.Certificate

private def imageRows : Array Nat := #[0xe4, 0xb4, 0xd8, 0x78, 0x9c, 0x6c, 0xe1, 0xb1, 0xc9, 0x39, 0x8d, 0x2d, 0xd2, 0x72, 0xc6, 0x36, 0x4e, 0x1e, 0x93, 0x63, 0x87, 0x27, 0x4b, 0x1b]

private def mulRows : Array Nat := #[0xbdab49ca307b9ac5a928398a418820,
  0x8c1ee6b2f6ad2724a16a31c6229001,
  0xad2f694d6a4a0e68c1ee6b08508062,
  0x5a92839ab4bda537ba306342021443,
  0x7ba30635285a8c7bdab49c843004a4,
  0x4a16a31dee8c18dad2f694c0110c85,
  0xb5e72ad2116b1ee290620816a4a0e6,
  0x845ac7bad79cab4188a4005285a8c7,
  0x9cad7a54a418820845ac7b94b39928,
  0x2906208272b5e956b21173ce652d09,
  0x6b21173c6229001b5e72ad10931d6a,
  0x188a4005ac845cf9cad7a54c74254b,
  0xa5653bd94b399282142018a307b9ac,
  0x52ce64a29594ef60808510dee8c18d,
  0x94e95b5c850806252ce64a2116b1ee,
  0x2142018a53a56d73994b425ac845cf,
  0x3994b4242021443a5653bd9cf63630,
  0x808510ce652d0994e95b5d8d73e11,
  0x73d8d8c10931d6a10c01292f6ad272,
  0x424c75a9cf6363000443216b4bda53,
  0x635cf84443004a4424c75aad79cab4,
  0x10c012918d73e1131d0952e72b5e95,
  0x31d0952c0110c8573d8d8c29594ef6,
  0x443214c74254b635cf84653a56d7]

/-- Image of point `x` in the one-line notation for permutation `p`. -/
def image (p : Fin 24) (x : Fin 4) : Fin 4 :=
  ⟨((imageRows.getD p.val 0 >>> (2*x.val)) % 4), Nat.mod_lt _ (by decide)⟩

/-- Matrix product in lexicographic codes. -/
def mulCode (i j : Nat) : Nat := (mulRows.getD i 0 >>> (5*j)) % 32

def invCode (i : Nat) : Nat := (0xbc6af5a6d0a39489b64c398a320820 >>> (5*i)) % 32

/-- True for the odd permutations in the lexicographic order. -/
def oddCode (i : Nat) : Bool := Nat.testBit 0x666666 i

def repCode : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 9
  | _ => 0

private theorem mul_bound_fin : ∀ i j : Fin 24, mulCode i.val j.val < 24 := by decide +kernel
private theorem inv_bound_fin : ∀ i : Fin 24, invCode i.val < 24 := by decide +kernel

theorem mulCode_lt {i j : Nat} (hi : i<24) (hj : j<24) : mulCode i j < 24 :=
  mul_bound_fin ⟨i,hi⟩ ⟨j,hj⟩

theorem invCode_lt {i : Nat} (hi : i<24) : invCode i < 24 := inv_bound_fin ⟨i,hi⟩

private abbrev invIdx (i : Fin 24) : Fin 24 := ⟨invCode i.val, invCode_lt i.isLt⟩
private abbrev mulIdx (i j : Fin 24) : Fin 24 := ⟨mulCode i.val j.val, mulCode_lt i.isLt j.isLt⟩

private theorem image_inv : ∀ (i : Fin 24) (x : Fin 4), image (invIdx i) (image i x) = x := by
  decide +kernel

private theorem inv_image : ∀ (i : Fin 24) (x : Fin 4), image i (image (invIdx i) x) = x := by
  decide +kernel

private def decode (i : Fin 24) : FourLetters where
  toFun := image i
  invFun := image (invIdx i)
  left_inv := image_inv i
  right_inv := inv_image i

/-- The Lehmer rank, written directly at four points. -/
def rank (p : FourLetters) : Nat :=
  6*(p 0).val + 2*((if p 2 < p 1 then 1 else 0) + (if p 3 < p 1 then 1 else 0)) +
    (if p 3 < p 2 then 1 else 0)

private theorem rank_decode : ∀ i : Fin 24, rank (decode i) = i.val := by decide +kernel

private theorem decode_bijective : Function.Bijective decode := by
  apply (Fintype.bijective_iff_injective_and_card decode).mpr
  refine ⟨fun i j h => Fin.ext ((rank_decode i).symm.trans ((congrArg rank h).trans (rank_decode j))), ?_⟩
  rw [Fintype.card_fin,Fintype.card_perm,Fintype.card_fin]
  decide

/-- Enumeration by ascending lexicographic order of the four images. -/
noncomputable def element : Fin 24 ≃ FourLetters := Equiv.ofBijective decode decode_bijective

@[simp] theorem element_apply (i : Fin 24) (x : Fin 4) : element i x = image i x := rfl

theorem rank_element (i : Fin 24) : rank (element i) = i.val := rank_decode i

theorem lex_order : ∀ i j : Fin 24, i < j ↔
    [image i 0,image i 1,image i 2,image i 3] < [image j 0,image j 1,image j 2,image j 3] := by
  decide +kernel

private theorem image_mul : ∀ (i j : Fin 24) (x : Fin 4),
    image (mulIdx i j) x = image i (image j x) := by decide +kernel

theorem element_mul (i j : Fin 24) :
    element ⟨mulCode i.val j.val, mulCode_lt i.isLt j.isLt⟩ = element i * element j := by
  apply Equiv.ext
  intro x
  exact image_mul i j x

theorem element_inv (i : Fin 24) : element ⟨invCode i.val, invCode_lt i.isLt⟩ = (element i)⁻¹ := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem element_zero : element (0 : Fin 24) = 1 := by
  apply Equiv.ext
  intro x
  exact (by decide +kernel : ∀ x : Fin 4, image 0 x=x) x

private theorem sign_table : ∀ i : Fin 24, (∏ j : Fin 4, ∏ x ∈ Finset.Iio j,
    (if image i x < image i j then 1 else -1 : ℤˣ)) = (if oddCode i.val then -1 else 1) := by
  decide +kernel

theorem element_sign (i : Fin 24) :
    (element i).sign = (if oddCode i.val then -1 else 1) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  exact sign_table i

end PalindromeHamiltonian.Certificate
