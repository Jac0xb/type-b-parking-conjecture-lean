module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import TypeBParking.Defs

/-!
# Complete Proof of Conjecture 1.1 of `arXiv:2601.18090` and Wreath-Product Generalization
-/

@[expose] public section

open scoped BigOperators

namespace TypeBParking

/-! ## Section 1: Non-degeneracy / Anti-Vacuity Theorems -/

/-- `Wreath G n` is equivalent as a type to `(Fin n → G) × Equiv.Perm (Fin n)`. -/
def wreathEquivProd (G : Type) [Group G] (n : ℕ) :
    Wreath G n ≃ (Fin n → G) × Equiv.Perm (Fin n) where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_int_units : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [Fintype.card, huniv, Finset.card_pair]
  decide

theorem signedPerm_card (n : ℕ) :
    Nat.card (SignedPerm n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (wreathEquivProd ℤˣ n), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_pi_const, card_int_units, Fintype.card_perm, Fintype.card_fin]

theorem embedSignedPerm_injective (n : ℕ) :
    Function.Injective (embedSignedPerm n) := by
  intro a b h
  have hleft : (embedSignedPerm n a).left = (embedSignedPerm n b).left :=
    congrArg SemidirectProduct.left h
  have hright : (embedSignedPerm n a).right = (embedSignedPerm n b).right :=
    congrArg SemidirectProduct.right h
  apply SemidirectProduct.ext
  · funext i
    have hi := congrFun hleft (Fin.castSucc i)
    simpa [embedSignedPerm, embedWreath] using hi
  · exact Equiv.ext fun i => by
      have hi := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => p (Fin.castSucc i)) hright
      dsimp only [embedSignedPerm, embedWreath, MonoidHom.coe_mk, OneHom.coe_mk] at hi
      simp only [extendPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at hi
      exact Fin.castSucc_inj.mp hi

/-! ## Section 2: Wreath-Product Extension on the Sum-Zero Hyperplane (Theorem 2) -/

/-- Coordinate permutation preserves the sum-zero hyperplane `SumZero n m`. -/
def permSumZero {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (a : SumZero n m) : SumZero n m :=
  ⟨fun k => a.1 (σ k), by
    have h := Fintype.sum_equiv σ (fun k => a.1 (σ k)) a.1 (fun _ => rfl)
    exact h.trans a.2⟩

/-- Projection bijection `SumZero n m ≃ (Fin n → ZMod m)` dropping the last coordinate. -/
def sumZeroEquiv (n m : ℕ) : SumZero n m ≃ (Fin n → ZMod m) where
  toFun a i := a.1 (Fin.castSucc i)
  invFun x := ⟨Fin.snoc x (-∑ i : Fin n, x i), by
    rw [Fin.sum_univ_castSucc]
    simp⟩
  left_inv a := by
    apply Subtype.ext
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]
      have h := a.2
      rw [Fin.sum_univ_castSucc] at h
      exact (eq_neg_of_add_eq_zero_right h).symm
    · intro i
      simp
  right_inv x := by
    funext i
    simp

/-- Linear map on `SumZeroSpace R n m` for the monomial action of `G ≀ S_{n+1}`. -/
def wreathExtLinearMap (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) (g : Wreath G (n + 1)) :
    SumZeroSpace R n m →ₗ[R] SumZeroSpace R n m where
  toFun f a := (∏ i : Fin (n + 1), (χ (a.1 i) (g.left i) : R)) * f (permSumZero g.right a)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' r _ := funext fun _ => mul_left_comm _ r _

/-- The explicit monomial representation of `G ≀ S_{n+1}` on `SumZeroSpace R n m`. -/
def wreathExtRep (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    Representation R (Wreath G (n + 1)) (SumZeroSpace R n m) where
  toFun := wreathExtLinearMap G R n m χ
  map_one' := by
    ext f a
    simp [wreathExtLinearMap, permSumZero]
  map_mul' g₁ g₂ := by
    ext f a
    change (∏ i : Fin (n + 1), (χ (a.1 i) (g₁.left i * g₂.left (g₁.right⁻¹ i)) : R)) *
        f (permSumZero (g₁.right * g₂.right) a) =
      (∏ i : Fin (n + 1), (χ (a.1 i) (g₁.left i) : R)) *
        ((∏ j : Fin (n + 1), (χ (a.1 (g₁.right j)) (g₂.left j) : R)) *
          f (permSumZero g₂.right (permSumZero g₁.right a)))
    have hperm : permSumZero (g₁.right * g₂.right) a =
        permSumZero g₂.right (permSumZero g₁.right a) := by
      apply Subtype.ext
      funext k
      rfl
    have hreindex :
        (∏ j : Fin (n + 1), (χ (a.1 (g₁.right j)) (g₂.left j) : R)) =
          ∏ i : Fin (n + 1), (χ (a.1 i) (g₂.left (g₁.right⁻¹ i)) : R) := by
      refine Fintype.prod_equiv g₁.right _ _ fun j => ?_
      simp
    rw [hperm, hreindex, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, Units.val_mul]

/-- Explicit isomorphism `Res_{G ≀ S_n}^{G ≀ S_{n+1}}(wreathExtRep) ≃ wreathDiagRep`. -/
def wreathExtResIso (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    RepIso ((wreathExtRep G R n m χ).comp (embedWreath G n)) (wreathDiagRep G R n m χ) where
  toLinearEquiv :=
    { toFun := fun f x => f ((sumZeroEquiv n m).symm x)
      invFun := fun h a => h (sumZeroEquiv n m a)
      left_inv := fun f => funext fun a => by simp
      right_inv := fun h => funext fun x => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_action := fun g f => by
    funext x
    change (∏ i : Fin (n + 1),
        (χ (((sumZeroEquiv n m).symm x).1 i) (Fin.snoc (α := fun _ => G) g.left 1 i) : R)) *
        f (permSumZero (extendPerm g.right) ((sumZeroEquiv n m).symm x)) =
      (∏ i : Fin n, (χ (x i) (g.left i) : R)) *
        f ((sumZeroEquiv n m).symm (fun k => x (g.right k)))
    have hprod :
        (∏ i : Fin (n + 1),
          (χ (((sumZeroEquiv n m).symm x).1 i) (Fin.snoc (α := fun _ => G) g.left 1 i) : R)) =
          ∏ i : Fin n, (χ (x i) (g.left i) : R) := by
      rw [Fin.prod_univ_castSucc]
      simp [sumZeroEquiv]
    have harg :
        permSumZero (extendPerm g.right) ((sumZeroEquiv n m).symm x) =
          (sumZeroEquiv n m).symm (fun k => x (g.right k)) := by
      apply (sumZeroEquiv n m).injective
      rw [Equiv.apply_symm_apply]
      funext k
      simp [sumZeroEquiv, permSumZero, extendPerm]
    rw [hprod, harg]

theorem wreath_tensor_power_extends (G R : Type) [Group G] [CommRing R] (n m : ℕ)
    (χ : ZMod m → G →* Rˣ) :
    ∃ ρ : Representation R (Wreath G (n + 1)) (SumZeroSpace R n m),
      Nonempty (RepIso (ρ.comp (embedWreath G n)) (wreathDiagRep G R n m χ)) :=
  ⟨wreathExtRep G R n m χ, ⟨wreathExtResIso G R n m χ⟩⟩

/-! ## Section 3: Diagonalization of `B_1 = {±1}` on `R[ℤ/mℤ]` and Tensor Lift (Theorem 1) -/

/-- Sign-character family `χ : ZMod m → (ℤˣ →* Rˣ)`:
`χ(a)` is the trivial character if `2 * a.val ≤ m`, and the sign character `ℤˣ → Rˣ` otherwise. -/
def chiSign (R : Type) [CommRing R] (m : ℕ) (a : ZMod m) : ℤˣ →* Rˣ :=
  if 2 * a.val ≤ m then 1 else Units.map (Int.castRingHom R).toMonoidHom

lemma chiSign_apply_one (R : Type) [CommRing R] (m : ℕ) (a : ZMod m) :
    (chiSign R m a 1 : R) = 1 := by
  simp [chiSign]

lemma chiSign_apply_neg_one (R : Type) [CommRing R] (m : ℕ) (a : ZMod m) :
    (chiSign R m a (-1) : R) = if 2 * a.val ≤ m then 1 else -1 := by
  unfold chiSign
  split_ifs <;> simp

lemma zmod_val_neg_of_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    (-x).val = m - x.val := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h =>
    hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  have hxlt : x.val < m := ZMod.val_lt x
  have hlt : m - x.val < m := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne m)) hxpos
  have hcast : ((m - x.val : ℕ) : ZMod m) = -x := by
    rw [Nat.cast_sub (le_of_lt hxlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

lemma zmod_two_val_le_of_eq_neg {m : ℕ} [NeZero m] {x : ZMod m} (h : x = -x) :
    2 * x.val ≤ m := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hneg := zmod_val_neg_of_ne_zero hx
    have heq : x.val = m - x.val := by rw [← hneg, ← h]
    have hxlt : x.val < m := ZMod.val_lt x
    omega

lemma zmod_two_val_ne_of_ne_neg {m : ℕ} [NeZero m] {x : ZMod m} (h : x ≠ -x) :
    2 * x.val ≠ m := by
  intro heq
  apply h
  have hx : x ≠ 0 := by
    intro h0
    subst h0
    simp at heq
    exact NeZero.ne m heq.symm
  have hneg := zmod_val_neg_of_ne_zero hx
  apply ZMod.natCast_rightInverse.injective
  omega

lemma zmod_neg_two_val_gt {m : ℕ} [NeZero m] {x : ZMod m} (h : x ≠ -x) (hlt : 2 * x.val < m) :
    m < 2 * (-x).val := by
  have hx : x ≠ 0 := by
    intro h0; subst h0; exact h (by simp)
  have hneg := zmod_val_neg_of_ne_zero hx
  have hxlt : x.val < m := ZMod.val_lt x
  omega

lemma zmod_neg_two_val_lt {m : ℕ} [NeZero m] {x : ZMod m} (h : x ≠ -x) (hgt : ¬ 2 * x.val < m) :
    2 * (-x).val < m := by
  have hx : x ≠ 0 := by
    intro h0; subst h0; exact h (by simp)
  have hne := zmod_two_val_ne_of_ne_neg h
  have hneg := zmod_val_neg_of_ne_zero hx
  have hxlt : x.val < m := ZMod.val_lt x
  omega

/-- Explicit 1D change-of-basis matrix kernel `K x a` sending the diagonal `B_1`-basis
to the negation `B_1`-basis on `R[ℤ/mℤ]`. -/
def kernelK (R : Type) [CommRing R] (m : ℕ) (x a : ZMod m) : R :=
  if x = -x then
    if a = x then 1 else 0
  else if 2 * x.val < m then
    (if a = x then 1 else 0) - (if a = -x then 1 else 0)
  else
    (if a = x then 1 else 0) + (if a = -x then 1 else 0)

/-- Explicit 1D inverse matrix kernel `K⁻¹ a x` over any ring `R` with `Invertible (2 : R)`. -/
def kernelKInv (R : Type) [CommRing R] [Invertible (2 : R)] (m : ℕ) (a x : ZMod m) : R :=
  if a = -a then
    if x = a then 1 else 0
  else if 2 * a.val < m then
    ⅟(2 : R) * ((if x = a then 1 else 0) + (if x = -a then 1 else 0))
  else
    ⅟(2 : R) * ((if x = a then 1 else 0) - (if x = -a then 1 else 0))

lemma invOf_two_add_invOf_two {R : Type} [CommRing R] [Invertible (2 : R)] :
    ⅟(2 : R) + ⅟(2 : R) = 1 := by
  rw [← two_mul, mul_invOf_self]

lemma kernelKInv_mul_kernelK {R : Type} [CommRing R] [Invertible (2 : R)] {m : ℕ} [NeZero m]
    (a b : ZMod m) :
    ∑ x : ZMod m, kernelKInv R m a x * kernelK R m x b = if a = b then 1 else 0 := by
  unfold kernelKInv
  by_cases ha : a = -a
  · simp only [ite_eq_left ha, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    unfold kernelK
    simp only [ite_eq_left ha]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · simp only [ha, ↓reduceIte]
    have hna' : -a ≠ a := Ne.symm ha
    by_cases hlt : 2 * a.val < m
    · simp only [hlt, ↓reduceIte]
      have hsum :
          (∑ x : ZMod m,
              (⅟(2 : R) * ((if x = a then (1 : R) else 0) + (if x = -a then 1 else 0))) *
                kernelK R m x b) =
            ⅟(2 : R) * kernelK R m a b + ⅟(2 : R) * kernelK R m (-a) b := by
        calc
          _ = ∑ x : ZMod m,
                ((if x = a then ⅟(2 : R) * kernelK R m x b else 0) +
                  (if x = -a then ⅟(2 : R) * kernelK R m x b else 0)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          _ = _ := by
            rw [Finset.sum_add_distrib]
            simp
      rw [hsum]
      have hgt : ¬ 2 * (-a).val < m := not_lt.mpr (le_of_lt (zmod_neg_two_val_gt ha hlt))
      simp only [kernelK, ha, hlt, hna', hgt, neg_neg, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ha, sub_zero, zero_add, mul_one]
        exact invOf_two_add_invOf_two
      · by_cases hnb : b = -a
        · subst hnb
          simp only [↓reduceIte, hna', ha]
          ring
        · have hba : b ≠ a := Ne.symm hab
          simp only [hba, hnb, hab, ↓reduceIte]
          ring
    · simp only [hlt, ↓reduceIte]
      have hsum :
          (∑ x : ZMod m,
              (⅟(2 : R) * ((if x = a then (1 : R) else 0) - (if x = -a then 1 else 0))) *
                kernelK R m x b) =
            ⅟(2 : R) * kernelK R m a b - ⅟(2 : R) * kernelK R m (-a) b := by
        calc
          _ = ∑ x : ZMod m,
                ((if x = a then ⅟(2 : R) * kernelK R m x b else 0) -
                  (if x = -a then ⅟(2 : R) * kernelK R m x b else 0)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          _ = _ := by
            rw [Finset.sum_sub_distrib]
            simp
      rw [hsum]
      have hnlt : 2 * (-a).val < m := zmod_neg_two_val_lt ha hlt
      simp only [kernelK, ha, hlt, hna', hnlt, neg_neg, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ha, add_zero, zero_sub, mul_neg, sub_neg_eq_add, mul_one]
        exact invOf_two_add_invOf_two
      · by_cases hnb : b = -a
        · subst hnb
          simp only [↓reduceIte, hna', ha]
          ring
        · have hba : b ≠ a := Ne.symm hab
          simp only [hba, hnb, hab, ↓reduceIte]
          ring

lemma kernelK_mul_kernelKInv {R : Type} [CommRing R] [Invertible (2 : R)] {m : ℕ} [NeZero m]
    (x y : ZMod m) :
    ∑ a : ZMod m, kernelK R m x a * kernelKInv R m a y = if x = y then 1 else 0 := by
  unfold kernelK
  by_cases hx : x = -x
  · simp only [ite_eq_left hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    unfold kernelKInv
    simp only [ite_eq_left hx]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  · simp only [hx, ↓reduceIte]
    have hnx' : -x ≠ x := Ne.symm hx
    by_cases hlt : 2 * x.val < m
    · simp only [hlt, ↓reduceIte]
      have hsum :
          (∑ a : ZMod m,
              ((if a = x then (1 : R) else 0) - (if a = -x then 1 else 0)) *
                kernelKInv R m a y) =
            kernelKInv R m x y - kernelKInv R m (-x) y := by
        calc
          _ = ∑ a : ZMod m,
                ((if a = x then kernelKInv R m a y else 0) -
                  (if a = -x then kernelKInv R m a y else 0)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          _ = _ := by
            rw [Finset.sum_sub_distrib]
            simp
      rw [hsum]
      have hgt : ¬ 2 * (-x).val < m := not_lt.mpr (le_of_lt (zmod_neg_two_val_gt hx hlt))
      simp only [kernelKInv, hx, hlt, hnx', hgt, neg_neg, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, hx, add_zero, zero_sub, mul_neg, sub_neg_eq_add, mul_one]
        exact invOf_two_add_invOf_two
      · by_cases hny : y = -x
        · subst hny
          simp only [↓reduceIte, hnx', hx]
          ring
        · have hyx : y ≠ x := Ne.symm hxy
          simp only [hyx, hny, hxy, ↓reduceIte]
          ring
    · simp only [hlt, ↓reduceIte]
      have hsum :
          (∑ a : ZMod m,
              ((if a = x then (1 : R) else 0) + (if a = -x then 1 else 0)) *
                kernelKInv R m a y) =
            kernelKInv R m x y + kernelKInv R m (-x) y := by
        calc
          _ = ∑ a : ZMod m,
                ((if a = x then kernelKInv R m a y else 0) +
                  (if a = -x then kernelKInv R m a y else 0)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          _ = _ := by
            rw [Finset.sum_add_distrib]
            simp
      rw [hsum]
      have hnlt : 2 * (-x).val < m := zmod_neg_two_val_lt hx hlt
      simp only [kernelKInv, hx, hlt, hnx', hnlt, neg_neg, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, hx, sub_zero, zero_add, mul_one]
        exact invOf_two_add_invOf_two
      · by_cases hny : y = -x
        · subst hny
          simp only [↓reduceIte, hnx', hx]
          ring
        · have hyx : y ≠ x := Ne.symm hxy
          simp only [hyx, hny, hxy, ↓reduceIte]
          ring

lemma kernelK_intertwine {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (e : ℤˣ) (x a : ZMod m) :
    kernelK R m x a * (chiSign R m a e : R) = kernelK R m (((e : ℤ) : ZMod m) * x) a := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [chiSign_apply_one]
    simp
  · rw [chiSign_apply_neg_one]
    have hneg : (((-1 : ℤˣ) : ℤ) : ZMod m) * x = -x := by simp
    rw [hneg]
    unfold kernelK
    by_cases hx : x = -x
    · have hle : 2 * x.val ≤ m := zmod_two_val_le_of_eq_neg hx
      have hnx : -x = -(-x) := by rw [neg_neg]; exact hx.symm
      rw [ite_eq_left hx, ite_eq_left hnx]
      rw [← hx]
      by_cases hax : a = x
      · subst hax; simp [hle]
      · simp [hax]
    · have hnx' : -x ≠ x := Ne.symm hx
      by_cases hlt : 2 * x.val < m
      · have hle : 2 * x.val ≤ m := le_of_lt hlt
        have hgt : m < 2 * (-x).val := zmod_neg_two_val_gt hx hlt
        have hnlt : ¬ 2 * (-x).val < m := not_lt.mpr (le_of_lt hgt)
        have hnle : ¬ 2 * (-x).val ≤ m := not_le.mpr hgt
        simp only [hx, hlt, hnx', hnlt, neg_neg, ↓reduceIte]
        by_cases hax : a = x
        · subst hax; simp [hle, hx]
        · by_cases hanx : a = -x
          · subst hanx; simp [hnle, hnx']
          · simp [hax, hanx]
      · have hne := zmod_two_val_ne_of_ne_neg hx
        have hgt : m < 2 * x.val := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hnle : ¬ 2 * x.val ≤ m := not_le.mpr hgt
        have hnlt : 2 * (-x).val < m := zmod_neg_two_val_lt hx hlt
        have hle' : 2 * (-x).val ≤ m := le_of_lt hnlt
        simp only [hx, hlt, hnx', hnlt, neg_neg, ↓reduceIte]
        by_cases hax : a = x
        · subst hax; simp [hnle, hx]
        · by_cases hanx : a = -x
          · subst hanx; simp [hle', hnx']
          · simp [hax, hanx]

/-- `n`-dimensional tensor lift `Φ_n` intertwining `wreathDiagRep ℤˣ R n m (chiSign R m)`
with `typeBParkingRep R n m`. -/
def tensorTransform (R : Type) [CommRing R] (n m : ℕ) [NeZero m] :
    ((Fin n → ZMod m) → R) →ₗ[R] ((Fin n → ZMod m) → R) where
  toFun f x := ∑ a : Fin n → ZMod m, (∏ i : Fin n, kernelK R m (x i) (a i)) * f a
  map_add' f₁ f₂ := funext fun x => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

/-- Explicit two-sided inverse `Φ_n⁻¹` over any commutative ring `R` with `Invertible (2 : R)`. -/
def tensorTransformInv (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) [NeZero m] :
    ((Fin n → ZMod m) → R) →ₗ[R] ((Fin n → ZMod m) → R) where
  toFun h a := ∑ x : Fin n → ZMod m, (∏ i : Fin n, kernelKInv R m (a i) (x i)) * h x
  map_add' h₁ h₂ := funext fun a => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r h := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

lemma prod_delta_eq_ite {R : Type} [CommRing R] {n m : ℕ} (a b : Fin n → ZMod m) :
    (∏ i : Fin n, (if a i = b i then (1 : R) else 0)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

lemma tensorTransform_left_inv (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) [NeZero m]
    (f : (Fin n → ZMod m) → R) :
    tensorTransformInv R n m (tensorTransform R n m f) = f := by
  funext b
  simp only [tensorTransformInv, tensorTransform, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (∑ x : Fin n → ZMod m,
        (∏ i : Fin n, kernelKInv R m (b i) (x i)) *
          ∑ a : Fin n → ZMod m, (∏ i : Fin n, kernelK R m (x i) (a i)) * f a)
      = ∑ a : Fin n → ZMod m,
          (∑ x : Fin n → ZMod m,
            ∏ i : Fin n, (kernelKInv R m (b i) (x i) * kernelK R m (x i) (a i))) * f a := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, Finset.prod_mul_distrib]
    _ = ∑ a : Fin n → ZMod m,
          (∏ i : Fin n, ∑ y : ZMod m, kernelKInv R m (b i) y * kernelK R m y (a i)) * f a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        exact (Fintype.prod_sum fun i y => kernelKInv R m (b i) y * kernelK R m y (a i)).symm
    _ = ∑ a : Fin n → ZMod m, (if b = a then (1 : R) else 0) * f a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        simp_rw [kernelKInv_mul_kernelK]
        exact prod_delta_eq_ite b a
    _ = f b := by simp

lemma tensorTransform_right_inv (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) [NeZero m]
    (h : (Fin n → ZMod m) → R) :
    tensorTransform R n m (tensorTransformInv R n m h) = h := by
  funext x
  simp only [tensorTransformInv, tensorTransform, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (∑ a : Fin n → ZMod m,
        (∏ i : Fin n, kernelK R m (x i) (a i)) *
          ∑ y : Fin n → ZMod m, (∏ i : Fin n, kernelKInv R m (a i) (y i)) * h y)
      = ∑ y : Fin n → ZMod m,
          (∑ a : Fin n → ZMod m,
            ∏ i : Fin n, (kernelK R m (x i) (a i) * kernelKInv R m (a i) (y i))) * h y := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, Finset.prod_mul_distrib]
    _ = ∑ y : Fin n → ZMod m,
          (∏ i : Fin n, ∑ b : ZMod m, kernelK R m (x i) b * kernelKInv R m b (y i)) * h y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        exact (Fintype.prod_sum fun i b => kernelK R m (x i) b * kernelKInv R m b (y i)).symm
    _ = ∑ y : Fin n → ZMod m, (if x = y then (1 : R) else 0) * h y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp_rw [kernelK_mul_kernelKInv]
        exact prod_delta_eq_ite x y
    _ = h x := by simp

/-- Explicit `B_n`-module isomorphism from `wreathDiagRep ℤˣ R n m (chiSign R m)` to
`typeBParkingRep R n m` over any commutative ring `R` with `Invertible (2 : R)`. -/
def diagToParkingIso (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) [NeZero m] :
    RepIso (wreathDiagRep ℤˣ R n m (chiSign R m)) (typeBParkingRep R n m) where
  toLinearEquiv := LinearEquiv.ofLinearMap (tensorTransform R n m) (tensorTransformInv R n m)
    (LinearMap.ext (tensorTransform_right_inv R n m))
    (LinearMap.ext (tensorTransform_left_inv R n m))
  map_action := fun g f => by
    funext x
    change (∑ a : Fin n → ZMod m,
        (∏ i : Fin n, kernelK R m (x i) (a i)) *
          ((∏ i : Fin n, (chiSign R m (a i) (g.left i) : R)) * f (fun k => a (g.right k)))) =
      ∑ a' : Fin n → ZMod m,
        (∏ k : Fin n, kernelK R m (typeBParkingAction n m g⁻¹ x k) (a' k)) * f a'
    let ePerm : (Fin n → ZMod m) ≃ (Fin n → ZMod m) :=
      { toFun := fun a k => a (g.right k)
        invFun := fun a' i => a' (g.right.symm i)
        left_inv := fun a => funext fun i => by simp
        right_inv := fun a' => funext fun k => by simp }
    refine Fintype.sum_equiv ePerm _ _ fun a => ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    calc
      (∏ i : Fin n, kernelK R m (x i) (a i) * (chiSign R m (a i) (g.left i) : R))
        = ∏ i : Fin n, kernelK R m (((g.left i : ℤ) : ZMod m) * x i) (a i) := by
          refine Finset.prod_congr rfl fun i _ => kernelK_intertwine (g.left i) (x i) (a i)
      _ = ∏ k : Fin n,
            kernelK R m (((g.left (g.right k) : ℤ) : ZMod m) * x (g.right k)) (a (g.right k)) := by
          exact (Fintype.prod_equiv g.right _ _ fun _ => rfl).symm
      _ = ∏ k : Fin n, kernelK R m (typeBParkingAction n m g⁻¹ x k) (ePerm a k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          congr 1
          simp [typeBParkingAction, permAction, permMulAut]

/-- Composition of two representation isomorphisms. -/
def RepIso.trans {R G U V W : Type} [CommRing R] [Monoid G]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
    {ρ₁ : Representation R G U} {ρ₂ : Representation R G V} {ρ₃ : Representation R G W}
    (e₁ : RepIso ρ₁ ρ₂) (e₂ : RepIso ρ₂ ρ₃) : RepIso ρ₁ ρ₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_action g u := by
    simp [LinearEquiv.trans_apply, e₁.map_action, e₂.map_action]

/-! ## Section 4: Headline Resolutions of Conjecture 1.1 -/

theorem conjecture_1_1_ring (R : Type) [CommRing R] [Invertible (2 : R)] (n m : ℕ) (hm : 0 < m) :
    ∃ ρ : Representation R (SignedPerm (n + 1)) (SumZeroSpace R n m),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep R n m)) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine ⟨wreathExtRep ℤˣ R n m (chiSign R m), ?_⟩
  exact ⟨(wreathExtResIso ℤˣ R n m (chiSign R m)).trans (diagToParkingIso R n m)⟩

@[instance_reducible]
noncomputable def invertibleTwoComplex : Invertible (2 : ℂ) :=
  invertibleOfNonzero (two_ne_zero : (2 : ℂ) ≠ 0)

theorem conjecture_1_1_complex (n m : ℕ) (hm : 0 < m) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (SignedPerm (n + 1)) V),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep ℂ n m)) := by
  let : Invertible (2 : ℂ) := invertibleTwoComplex
  rcases conjecture_1_1_ring ℂ n m hm with ⟨ρ, hρ⟩
  exact ⟨SumZeroSpace ℂ n m, inferInstance, inferInstance, ρ, hρ⟩

theorem typeB_parking_space_extends (n : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (SignedPerm (n + 1)) V),
      Nonempty (RepIso (ρ.comp (embedSignedPerm n)) (typeBParkingRep ℂ n (2 * n + 1))) :=
  conjecture_1_1_complex n (2 * n + 1) (Nat.succ_pos (2 * n))

end TypeBParking
