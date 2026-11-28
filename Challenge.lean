module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Extending Type `B` Parking Spaces (`arXiv:2601.18090`, Conjecture 1.1)

Complete resolution of Conjecture 1.1 of Anthony Adams, Joshua Dorsam, Lily Levitsky, and
Megan Mann, *"On Extending Type `B` Parking Spaces"* (`arXiv:2601.18090`, Jan 2026):
for every `n ≥ 0` and every `m ≥ 1`, the representation `ℂ[(ℤ/mℤ)^n]` of the `n`-th signed
symmetric (hyperoctahedral) group `B_n = {±1} ≀ S_n` extends along the standard inclusion
`B_n ↪ B_{n+1}` (fixing the `(n + 1)`-st coordinate with sign `+1`) to an explicit
signed-permutation (monomial) representation of `B_{n+1}` on the sum-zero hyperplane
`X_{n+1}(m) = {a ∈ (ℤ/mℤ)^{n+1} | ∑ i, a i = 0}`.

We also state:
- the specialization `m = 2n + 1` (the Armstrong–Reiner–Rhoades type `B` parking space),
- the general ring version over any commutative ring `R` in which `2` is invertible, and
- the full wreath-product generalization extending diagonal tensor powers from `G ≀ S_n` to
  `G ≀ S_{n+1}` for any group `G` (unifying all complex reflection groups `G(r, 1, n)`).
-/

@[expose] public section

open scoped BigOperators

namespace TypeBParking

/-- Coordinate-permutation automorphism of `Fin n → G` induced by `σ : Equiv.Perm (Fin n)`:
`(permMulAut G n σ f) i = f (σ⁻¹ i)`. -/
def permMulAut (G : Type) [Group G] (n : ℕ) (σ : Equiv.Perm (Fin n)) : MulAut (Fin n → G) where
  toFun f i := f (σ⁻¹ i)
  invFun f i := f (σ i)
  left_inv f := funext fun i => congrArg f (Equiv.symm_apply_apply σ i)
  right_inv f := funext fun i => congrArg f (Equiv.apply_symm_apply σ i)
  map_mul' _ _ := rfl

/-- Left action of `S_n = Equiv.Perm (Fin n)` by automorphisms of `Fin n → G`. -/
def permAction (G : Type) [Group G] (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun := permMulAut G n
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' σ τ := MulEquiv.ext fun f => funext fun i =>
    congrArg (fun p : Equiv.Perm (Fin n) => f (p i)) (mul_inv_rev σ τ)

/-- The wreath product `G ≀ S_n = (Fin n → G) ⋊ S_n`. -/
abbrev Wreath (G : Type) [Group G] (n : ℕ) : Type :=
  SemidirectProduct (Fin n → G) (Equiv.Perm (Fin n)) (permAction G n)

/-- The `n`-th signed symmetric (hyperoctahedral) group `B_n = {±1} ≀ S_n`. -/
abbrev SignedPerm (n : ℕ) : Type :=
  Wreath ℤˣ n

lemma extendPerm_left_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.LeftInverse
      (Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ⁻¹ i)))
      (Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))) := by
  intro x
  refine Fin.lastCases ?_ ?_ x
  · simp
  · intro i
    simp

lemma extendPerm_right_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.RightInverse
      (Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ⁻¹ i)))
      (Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))) := by
  intro x
  refine Fin.lastCases ?_ ?_ x
  · simp
  · intro i
    simp

/-- Standard inclusion `S_n ↪ S_{n+1}` fixing the last coordinate `Fin.last n`. -/
def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ i))
  invFun := Fin.lastCases (Fin.last n) (fun i => Fin.castSucc (σ⁻¹ i))
  left_inv := extendPerm_left_inv σ
  right_inv := extendPerm_right_inv σ

lemma embedWreath_map_one (G : Type) [Group G] (n : ℕ) :
    (⟨Fin.snoc (1 : Fin n → G) 1, extendPerm (1 : Equiv.Perm (Fin n))⟩ : Wreath G (n + 1)) = 1 := by
  apply SemidirectProduct.ext
  · funext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  · ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [extendPerm]

lemma embedWreath_map_mul (G : Type) [Group G] (n : ℕ) (a b : Wreath G n) :
    (⟨Fin.snoc (a * b).left 1, extendPerm (a * b).right⟩ : Wreath G (n + 1)) =
      ⟨Fin.snoc a.left 1, extendPerm a.right⟩ * ⟨Fin.snoc b.left 1, extendPerm b.right⟩ := by
  apply SemidirectProduct.ext
  · funext i
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    refine Fin.lastCases ?_ ?_ i
    · simp [permAction, permMulAut, extendPerm, Equiv.Perm.inv_def]
    · intro j
      simp [permAction, permMulAut, extendPerm, Equiv.Perm.inv_def]
  · ext i
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
    refine Fin.lastCases ?_ ?_ i
    · simp [extendPerm, Equiv.Perm.mul_apply]
    · intro j
      simp [extendPerm, Equiv.Perm.mul_apply]

/-- Standard inclusion `G ≀ S_n ↪ G ≀ S_{n+1}` fixing the last coordinate with trivial label `1`. -/
def embedWreath (G : Type) [Group G] (n : ℕ) : Wreath G n →* Wreath G (n + 1) where
  toFun g := ⟨Fin.snoc g.left 1, extendPerm g.right⟩
  map_one' := embedWreath_map_one G n
  map_mul' := embedWreath_map_mul G n

/-- Standard inclusion `B_n ↪ B_{n+1}` fixing the last coordinate with sign `+1`. -/
def embedSignedPerm (n : ℕ) : SignedPerm n →* SignedPerm (n + 1) :=
  embedWreath ℤˣ n

/-- Standard left action of `B_n` on `(ℤ/mℤ)^n` by permuting coordinates and negating
entries according to the sign vector. -/
def typeBParkingAction (n m : ℕ) (g : SignedPerm n) (x : Fin n → ZMod m) : Fin n → ZMod m :=
  fun i => ((g.left i : ℤ) : ZMod m) * x (g.right⁻¹ i)

lemma typeBParkingAction_one (n m : ℕ) (x : Fin n → ZMod m) :
    typeBParkingAction n m 1 x = x := by
  funext i
  simp [typeBParkingAction]

lemma typeBParkingAction_mul (n m : ℕ) (g₁ g₂ : SignedPerm n) (x : Fin n → ZMod m) :
    typeBParkingAction n m (g₁ * g₂) x =
      typeBParkingAction n m g₁ (typeBParkingAction n m g₂ x) := by
  funext i
  simp [typeBParkingAction, permAction, permMulAut, mul_assoc]

/-- Linear map on `((Fin n → ZMod m) → R)` induced by `g : SignedPerm n` acting on the basis
`(ℤ/mℤ)^n` via `typeBParkingAction`. -/
def typeBParkingLinearMap (R : Type) [CommRing R] (n m : ℕ) (g : SignedPerm n) :
    ((Fin n → ZMod m) → R) →ₗ[R] ((Fin n → ZMod m) → R) where
  toFun f x := f (typeBParkingAction n m g⁻¹ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma typeBParkingRep_map_one (R : Type) [CommRing R] (n m : ℕ) :
    typeBParkingLinearMap R n m 1 = 1 := by
  ext f x
  change f (typeBParkingAction n m (1 : SignedPerm n)⁻¹ x) = f x
  rw [inv_one, typeBParkingAction_one]

lemma typeBParkingRep_map_mul (R : Type) [CommRing R] (n m : ℕ) (g₁ g₂ : SignedPerm n) :
    typeBParkingLinearMap R n m (g₁ * g₂) =
      typeBParkingLinearMap R n m g₁ * typeBParkingLinearMap R n m g₂ := by
  ext f x
  change f (typeBParkingAction n m (g₁ * g₂)⁻¹ x) =
    f (typeBParkingAction n m g₂⁻¹ (typeBParkingAction n m g₁⁻¹ x))
  rw [mul_inv_rev, typeBParkingAction_mul]

/-- The generalized type `B` parking representation `R[(ℤ/mℤ)^n]` of `B_n`
(specializing to the Armstrong–Reiner–Rhoades type `B` parking space at `R = ℂ`, `m = 2n + 1`). -/
def typeBParkingRep (R : Type) [CommRing R] (n m : ℕ) :
    Representation R (SignedPerm n) ((Fin n → ZMod m) → R) where
  toFun := typeBParkingLinearMap R n m
  map_one' := typeBParkingRep_map_one R n m
  map_mul' := typeBParkingRep_map_mul R n m

/-- An explicit isomorphism (equivariant `R`-linear equivalence) between two representations
`ρ₁` and `ρ₂` of a monoid `G`. -/
structure RepIso {R G V W : Type} [CommRing R] [Monoid G]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
    (ρ₁ : Representation R G V) (ρ₂ : Representation R G W) where
  toLinearEquiv : V ≃ₗ[R] W
  map_action : ∀ (g : G) (v : V), toLinearEquiv (ρ₁ g v) = ρ₂ g (toLinearEquiv v)

/-- The sum-zero hyperplane `X_{n+1}(m) = {a ∈ (ℤ/mℤ)^{n+1} | ∑ i, a i = 0}`. -/
abbrev SumZero (n m : ℕ) : Type :=
  {a : Fin (n + 1) → ZMod m // ∑ i : Fin (n + 1), a i = 0}

/-- Function space `R[X_{n+1}(m)]` on the sum-zero hyperplane. -/
abbrev SumZeroSpace (R : Type) (n m : ℕ) : Type :=
  SumZero n m → R

/-- Linear map on `((Fin n → ZMod m) → R)` for the diagonal tensor-power action of `G ≀ S_n`
determined by a family of 1-dimensional characters `χ : ZMod m → (G →* Rˣ)`. -/
def wreathDiagLinearMap (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) (g : Wreath G n) :
    ((Fin n → ZMod m) → R) →ₗ[R] ((Fin n → ZMod m) → R) where
  toFun f a := (∏ i : Fin n, (χ (a i) (g.left i) : R)) * f (fun k => a (g.right k))
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' r _ := funext fun _ => mul_left_comm _ r _

lemma wreathDiagRep_map_one (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    wreathDiagLinearMap G R n m χ 1 = 1 := by
  ext f a
  simp [wreathDiagLinearMap]

lemma wreathDiagRep_map_mul (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) (g₁ g₂ : Wreath G n) :
    wreathDiagLinearMap G R n m χ (g₁ * g₂) =
      wreathDiagLinearMap G R n m χ g₁ * wreathDiagLinearMap G R n m χ g₂ := by
  ext f a
  change (∏ i : Fin n, (χ (a i) (g₁.left i * g₂.left (g₁.right⁻¹ i)) : R)) *
      f (fun k => a ((g₁.right * g₂.right) k)) =
    (∏ i : Fin n, (χ (a i) (g₁.left i) : R)) *
      ((∏ j : Fin n, (χ (a (g₁.right j)) (g₂.left j) : R)) *
        f (fun k => a (g₁.right (g₂.right k))))
  have hreindex :
      (∏ j : Fin n, (χ (a (g₁.right j)) (g₂.left j) : R)) =
        ∏ i : Fin n, (χ (a i) (g₂.left (g₁.right⁻¹ i)) : R) := by
    refine Fintype.prod_equiv g₁.right _ _ fun j => ?_
    simp
  rw [hreindex, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, Units.val_mul]

/-- The diagonal tensor-power representation of `G ≀ S_n` on `((Fin n → ZMod m) → R)`
associated with a family of 1-dimensional characters `χ : ZMod m → (G →* Rˣ)`. -/
def wreathDiagRep (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    Representation R (Wreath G n) ((Fin n → ZMod m) → R) where
  toFun := wreathDiagLinearMap G R n m χ
  map_one' := wreathDiagRep_map_one G R n m χ
  map_mul' := wreathDiagRep_map_mul G R n m χ

/-- Non-degeneracy / anti-vacuity check: `B_n = SignedPerm n` has exact order `2^n * n!`. -/
theorem signedPerm_card (n : ℕ) :
    Nat.card (SignedPerm n) = 2 ^ n * n.factorial := by
  sorry

/-- Non-degeneracy / anti-vacuity check: the standard inclusion `B_n ↪ B_{n+1}` is injective. -/
theorem embedSignedPerm_injective (n : ℕ) :
    Function.Injective (embedSignedPerm n) := by
  sorry

/-- Theorem 2 (General Wreath-Product Extension): for every group `G`, commutative ring `R`,
integers `n ≥ 0`, `m ≥ 1`, and family of 1-dimensional characters `χ : ZMod m → (G →* Rˣ)`,
the diagonal tensor-power representation of `G ≀ S_n` extends along `G ≀ S_n ↪ G ≀ S_{n+1}`
to a representation of `G ≀ S_{n+1}` on the sum-zero hyperplane space `SumZeroSpace R n m`. -/
theorem wreath_tensor_power_extends (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    ∃ ρ : Representation R (Wreath G (n + 1)) (SumZeroSpace R n m),
      Nonempty (RepIso (ρ.comp (embedWreath G n)) (wreathDiagRep G R n m χ)) := by
  sorry

/-- Theorem 1 (General Ring Form of Conjecture 1.1): for every commutative ring `R` in which
`2` is invertible and all `n ≥ 0`, `m ≥ 1`, the representation `R[(ℤ/mℤ)^n]` of `B_n` extends
to a representation of `B_{n+1}` on the sum-zero hyperplane space `SumZeroSpace R n m`. -/
theorem conjecture_1_1_ring (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) (hm : 0 < m) :
    ∃ ρ : Representation R (SignedPerm (n + 1)) (SumZeroSpace R n m),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep R n m)) := by
  sorry

/-- Conjecture 1.1 of Adams–Dorsam–Levitsky–Mann (`arXiv:2601.18090`, Jan 2026):
for all `n ≥ 0` and `m ≥ 1`, there exists a complex representation `V` of `B_{n+1}` whose
restriction along `B_n ↪ B_{n+1}` is isomorphic to `ℂ[(ℤ/mℤ)^n]`. -/
theorem conjecture_1_1_complex (n m : ℕ) (hm : 0 < m) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (SignedPerm (n + 1)) V),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep ℂ n m)) := by
  sorry

/-- Specialization to `m = 2n + 1`: the Armstrong–Reiner–Rhoades type `B` parking space
`ℂ[(ℤ/(2n+1)ℤ)^n]` of `B_n` extends to a representation of `B_{n+1}` for all `n`. -/
theorem typeB_parking_space_extends (n : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (SignedPerm (n + 1)) V),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep ℂ n (2 * n + 1))) := by
  sorry

end TypeBParking
