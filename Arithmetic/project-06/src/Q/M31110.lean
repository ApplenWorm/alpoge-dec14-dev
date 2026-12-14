module
public import Q.M18194

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace v463352
variable {p : ℕ} [Fact p.Prime]

def v401834 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem w422679 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (v401834 x a) = v401834 (f x) (WittVector.map f a) := by
  ext j; simp [v401834, WittVector.map_coeff]

theorem w822192 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = v401834 x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, v401834, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem w143144 {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = v401834 x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, w422679, w822192]

theorem w313643 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = v401834 x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (w143144 (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, w422679, hx, ha] at this

end v463352

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w560912 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem w704070 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [v463352.w313643]; simp [v463352.v401834]

namespace v463352
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def w858464 (Φ : w560912 S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem w241106 {Φ : w560912 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ w858464 Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def w479606 (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem w896215 {A : Subring S} {w : WittVector p S} : w ∈ w479606 A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def w731930 (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem w950618 {Φ : w560912 S} {γ : ℤ} {c : WittVector p S} :
    w731930 γ c ∈ w479606 (w858464 Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [w896215]
  refine forall_congr' fun j => ?_
  rw [w731930, w704070, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, w241106]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem w466836 (γ : ℤ) (c d : WittVector p S) : w731930 γ (c + d) = w731930 γ c + w731930 γ d := by
  simp [w731930, mul_add]

theorem w155653 (γ : ℤ) (c : WittVector p S) : w731930 γ (-c) = -w731930 γ c := by
  rw [w731930, w731930, map_neg, mul_neg]

theorem w227787 (γ δ : ℤ) (c d : WittVector p S) : w731930 (γ + δ) (c * d) = w731930 γ c * w731930 δ d := by
  simp only [w731930, map_mul, LaurentPolynomial.T_add]; ring

def v159054 (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem w127391 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (v159054 m a).coeff j = a.coeff j := by
  simp [v159054, h]

theorem w663388 {Φ : w560912 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : w265716 Φ γ m a) :
    w731930 γ (v159054 m a) ∈ w479606 (w858464 Φ) := by
  rw [w950618]; intro j
  simp only [v159054, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem w245663 {Φ : w560912 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : w731930 γ c ∈ w479606 (w858464 Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : w265716 Φ γ m a := fun j hj => by
  rw [e j hj]; exact w950618.1 h j

end v463352

open v463352

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w560912 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem w763967 : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace v463352
theorem w078104 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := w763967.2 h
theorem w189529 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (v159054 m a) = WittVector.truncate (m + 1) a :=
  w078104 fun j hj => w127391 a hj
end v463352

set_option linter.unusedSectionVars false
theorem w265716.v665726 : w265716 Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem w265716.v122109 : w265716 Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem w265716.v712382 (ha : w265716 Φ γ m a) (e : γ = δ) : w265716 Φ δ m a := e ▸ ha

theorem w265716.add (ha : w265716 Φ γ m a) (hb : w265716 Φ γ m b) : w265716 Φ γ m (a + b) := by
  refine w245663 (c := v159054 m a + v159054 m b) ?_ ?_
  · rw [w466836]; exact add_mem (w663388 ha) (w663388 hb)
  · refine w763967.1 ?_
    rw [map_add, map_add, w189529, w189529]

theorem w265716.v480196 (ha : w265716 Φ γ m a) : w265716 Φ γ m (-a) := by
  refine w245663 (c := -v159054 m a) ?_ ?_
  · rw [w155653]; exact neg_mem (w663388 ha)
  · refine w763967.1 ?_
    rw [map_neg, map_neg, w189529]

theorem w265716.mul (ha : w265716 Φ γ m a) (hb : w265716 Φ δ m b) : w265716 Φ (γ + δ) m (a * b) := by
  refine w245663 (c := v159054 m a * v159054 m b) ?_ ?_
  · rw [w227787]; exact mul_mem (w663388 ha) (w663388 hb)
  · refine w763967.1 ?_
    rw [map_mul, map_mul, w189529, w189529]

theorem w265716.pow (ha : w265716 Φ γ m a) (r : ℕ) : w265716 Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact w265716.v122109.v712382 (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).v712382 (by push_cast; ring)

theorem w265716.v078602 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, w265716 Φ γ m (c i)) :
    w265716 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w265716.v665726
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem w265716.w742607 {x : S} (hx : x ∈ Φ.F γ) : w265716 Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem w265716.mono (hm : Monotone Φ.F) (ha : w265716 Φ γ m a) (h : γ ≤ δ) : w265716 Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem w265716.w220534 {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : w265716 Φ 0 m (w220534 p k S c) := fun j _ => by
  rw [w548559.w220534, WittVector.map_coeff, zero_mul]; exact hk _

theorem w265716.v089970 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, w265716 Φ γ m (z i)) (i : Fin n) :
    w265716 Φ γ m (v089970 B z i) := by
  simp only [w548559.v089970, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact w265716.v078602 fun l _ => ((w265716.w220534 hk (B i l)).mul (hz l)).v712382 (zero_add γ)

namespace v463352
theorem w394201 {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end v463352

theorem w625388 (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have w970366 : ∀ l, c.coeff l ∈ A := by
    have : c ∈ w479606 A := by
      refine add_mem (w896215.2 fun l => ?_) (w896215.2 fun l => ?_) <;>
      · rw [w996693]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact w896215.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set w583709 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [w996693]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + w583709)) := by
    have w986238 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have w779527 : WittVector.select P b + w583709 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -w986238 - w779527
  have hab := v463352.w394201 (hi a) (hi b)
  have hcab := v463352.w394201 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [w996693, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [w996693]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [w996693]; simp [P]
    have h3 : w583709.coeff j = b.coeff j := by rw [w996693]; simp [P]
    rw [h1, h2, h3]
    convert w970366 j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [w996693, if_neg hl]

end w548559
