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
  ext j
  simp only [v401834, WittVector.map_coeff, WittVector.coeff_mk, map_mul, map_pow]
theorem w822192 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = v401834 x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  funext n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply]
  rw [WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
  simp only [v401834, WittVector.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : p ^ i * p ^ (n - i) = p ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [mul_pow, ← pow_mul, e]
  ring
theorem w143144 {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = v401834 x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, w422679, w822192]
theorem w313643 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = v401834 x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hA : WittVector.map f (WittVector.mk p fun j => MvPolynomial.X (some j)) = a := by
    ext j
    simp [f, WittVector.map_coeff, WittVector.coeff_mk]
  have key := congrArg (WittVector.map f)
    (w143144 (p := p) (MvPolynomial.X none) (WittVector.mk p fun j => MvPolynomial.X (some j)))
  rw [map_mul, WittVector.map_teichmuller, w422679, hA] at key
  simpa [f] using key
end v463352

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w560912 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem w704070 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [v463352.w313643]
  rfl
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

private theorem w661731 {Φ : w560912 S} {f : LaurentPolynomial S} :
    f ∈ w858464 Φ ↔ ∀ x, f.coeff x ∈ Φ.F x :=
  Iff.rfl

theorem w241106 {Φ : w560912 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ w858464 Φ ↔ s ∈ Φ.F x := by
  rw [w661731]
  refine ⟨fun h => by
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using h x, fun h y => ?_⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with e
  · exact e ▸ h
  · exact zero_mem _
def w479606 (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem w896215 {A : Subring S} {w : WittVector p S} : w ∈ w479606 A ↔ ∀ j, w.coeff j ∈ A := by
  rw [w479606, RingHom.mem_range]
  constructor
  · rintro ⟨v, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (v.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩
def w731930 (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem w950618 {Φ : w560912 S} {γ : ℤ} {c : WittVector p S} :
    w731930 γ c ∈ w479606 (w858464 Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [w896215]
  refine forall_congr' fun j => ?_
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [w731930, w704070, WittVector.map_coeff, LaurentPolynomial.T_pow, e,
    mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T, w241106]
theorem w466836 (γ : ℤ) (c d : WittVector p S) : w731930 γ (c + d) = w731930 γ c + w731930 γ d := by
  simp only [w731930, map_add, mul_add]
theorem w155653 (γ : ℤ) (c : WittVector p S) : w731930 γ (-c) = -w731930 γ c := by
  simp only [w731930, map_neg, mul_neg]
theorem w227787 (γ δ : ℤ) (c d : WittVector p S) : w731930 (γ + δ) (c * d) = w731930 γ c * w731930 δ d := by
  simp only [w731930, LaurentPolynomial.T_add, map_mul]
  ring
def v159054 (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem w127391 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (v159054 m a).coeff j = a.coeff j := by
  rw [v159054, WittVector.coeff_mk, if_pos h]
theorem w663388 {Φ : w560912 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : w265716 Φ γ m a) :
    w731930 γ (v159054 m a) ∈ w479606 (w858464 Φ) := by
  rw [w950618]
  intro j
  rw [v159054, WittVector.coeff_mk]
  split_ifs with hj
  exacts [h j hj, zero_mem _]
theorem w245663 {Φ : w560912 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : w731930 γ c ∈ w479606 (w858464 Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : w265716 Φ γ m a := by
  intro j hj
  rw [e j hj]
  exact w950618.1 h j
end v463352

open v463352

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w560912 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem w763967 : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
    simpa only [WittVector.coeff_truncate] using this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.1 i.2)
namespace v463352
theorem w078104 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b :=
  w763967.2 h
theorem w189529 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (v159054 m a) = WittVector.truncate (m + 1) a :=
  w078104 fun _ hj => w127391 a hj
end v463352

set_option linter.unusedSectionVars false
theorem w265716.v665726 : w265716 Φ γ m (0 : WittVector p S) := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _
theorem w265716.v122109 : w265716 Φ 0 m (1 : WittVector p S) := by
  intro j _
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]
    exact Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
    exact zero_mem _
theorem w265716.v712382 (ha : w265716 Φ γ m a) (e : γ = δ) : w265716 Φ δ m a :=
  e ▸ ha
theorem w265716.add (ha : w265716 Φ γ m a) (hb : w265716 Φ γ m b) : w265716 Φ γ m (a + b) := by
  refine w245663 (c := v159054 m a + v159054 m b) ?_ (w763967.1 ?_)
  · rw [w466836]
    exact add_mem (w663388 ha) (w663388 hb)
  · rw [map_add, map_add, w189529, w189529]
theorem w265716.v480196 (ha : w265716 Φ γ m a) : w265716 Φ γ m (-a) := by
  refine w245663 (c := -v159054 m a) ?_ (w763967.1 ?_)
  · rw [w155653]
    exact neg_mem (w663388 ha)
  · rw [map_neg, map_neg, w189529]
theorem w265716.mul (ha : w265716 Φ γ m a) (hb : w265716 Φ δ m b) : w265716 Φ (γ + δ) m (a * b) := by
  refine w245663 (c := v159054 m a * v159054 m b) ?_ (w763967.1 ?_)
  · rw [w227787]
    exact mul_mem (w663388 ha) (w663388 hb)
  · rw [map_mul, map_mul, w189529, w189529]
theorem w265716.pow (ha : w265716 Φ γ m a) (r : ℕ) : w265716 Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact w265716.v122109.v712382 (by simp)
  | succ r ih =>
    rw [pow_succ]
    exact (ih.mul ha).v712382 (by push_cast; ring)
theorem w265716.v078602 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, w265716 Φ γ m (c i)) :
    w265716 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact w265716.v665726
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem w265716.w742607 {x : S} (hx : x ∈ Φ.F γ) : w265716 Φ γ m (WittVector.teichmuller p x) := by
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]
    exact zero_mem _
theorem w265716.mono (hm : Monotone Φ.F) (ha : w265716 Φ γ m a) (h : γ ≤ δ) : w265716 Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)
theorem w265716.w220534 {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : w265716 Φ 0 m (w220534 p k S c) := by
  intro j _
  rw [w548559.w220534, WittVector.map_coeff, zero_mul]
  exact hk _
theorem w265716.v089970 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, w265716 Φ γ m (z i)) (i : Fin n) :
    w265716 Φ γ m (v089970 B z i) := by
  simp only [w548559.v089970, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact w265716.v078602 fun j _ => ((w265716.w220534 hk _).mul (hz j)).v712382 (zero_add γ)
namespace v463352
theorem w394201 {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    ← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have e := fun z : WittVector p S => WittVector.iterate_verschiebung_coeff z j 0
  simp only [zero_add] at e
  rw [e, e, e, WittVector.add_coeff_zero]
end v463352

private theorem w381316 (c : WittVector p S) (j : ℕ) :
    c = WittVector.mk p (fun l => if l < j then c.coeff l else 0) +
      WittVector.mk p (fun l => if l < j then 0 else c.coeff l) := by
  ext l
  rw [WittVector.coeff_add_of_disjoint l _ _ fun n => by
    simp only [WittVector.coeff_mk]; split_ifs <;> simp]
  simp only [WittVector.coeff_mk]
  split_ifs <;> simp

private theorem w127928 {L H : WittVector p S} {j : ℕ} (hH : ∀ l < j, H.coeff l = 0) :
    (L + H).coeff j = L.coeff j + H.coeff j := by
  obtain ⟨h0, hj⟩ := w394201 (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else L.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) hH
  have hd : ∀ n, (WittVector.mk p fun l => if l < j then L.coeff l else 0).coeff n = 0 ∨
      (WittVector.mk p (fun l => if l < j then 0 else L.coeff l) + H).coeff n = 0 := by
    intro n
    by_cases hn : n < j
    · exact Or.inr (h0 n hn)
    · left
      simp [WittVector.coeff_mk, hn]
  conv_lhs => rw [w381316 L j, add_assoc, WittVector.coeff_add_of_disjoint j _ _ hd, hj]
  simp [WittVector.coeff_mk]

theorem w625388 (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A)
    (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  have hlo : ∀ c : WittVector p S, (∀ l < j, c.coeff l ∈ A) →
      (WittVector.mk p fun l => if l < j then c.coeff l else 0) ∈ w479606 A := fun c hc =>
    w896215.2 fun l => by
      rw [WittVector.coeff_mk]
      split_ifs with hl
      exacts [hc l hl, zero_mem _]
  obtain ⟨h0, hj⟩ := w394201 (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else a.coeff l)
    (y := WittVector.mk p fun l => if l < j then 0 else b.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) (fun l hl => by simp [WittVector.coeff_mk, hl])
  have key := w127928 (L := (WittVector.mk p fun l => if l < j then a.coeff l else 0) +
    WittVector.mk p fun l => if l < j then b.coeff l else 0) h0
  rw [add_add_add_comm, ← w381316 a j, ← w381316 b j, hj] at key
  rw [key]
  simp only [WittVector.coeff_mk, lt_self_iff_false, if_false]
  convert w896215.1 (add_mem (hlo a ha) (hlo b hb)) j using 1
  ring
end w548559
