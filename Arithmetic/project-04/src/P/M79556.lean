import P.M75234

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Set
theorem w341392 (m j R : ℕ) : (ack m)^[j] R ≤ ack (m + 1) (R + j) := by
  induction j with
  | zero => exact (lt_ack_right _ _).le
  | succ j t => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m t
theorem w042049 (y : ℕ) : 2 ^ y ≤ ack 3 y := by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
section
variable {x y : ℕ} (h : x ≤ y)
include h
theorem v799560 : 2 * x + 3 ≤ ack 4 y := ack_two x ▸ ack_le_ack (by omega) h
theorem v150566 : 2 ^ x ≤ ack 4 y := (w042049 x).trans (ack_le_ack (by omega) h)
theorem v865427 {z : ℕ} (h' : z ≤ y) : x * z ≤ ack 4 (ack 4 y) :=
  (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans (pow_add 2 x z ▸ v150566 (by have := v799560 (le_refl y); omega))
theorem w560602 (j : ℕ) : x ≤ (ack 4)^[j] y := h.trans (Function.id_le_iterate_of_id_le (fun _ => (lt_ack_right _ _).le) j y)
end
theorem w142267 {R c : ℕ} (h : 9 ≤ R) (l : c ≤ 99 * R) : (ack 4)^[c] R ≤ ack 6 R := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 8 + 1 := ⟨R - 9, by omega⟩
  have := (pow_add 2 r 8).ge.trans (v150566 (le_refl (r + 8)))
  have := @Nat.lt_two_pow_self r
  have := v799560 (v799560 (le_refl (ack 4 (r + 8))))
  have := (w341392 4 3 (r + 8)).trans ((ack_mono_right 5 (show r + 8 + 3 ≤ ack 6 (r + 7) from
    (show _ ≤ 2 * (r + 7) + 3 by omega).trans ((v799560 le_rfl).trans (ack_le_ack (by omega) le_rfl)))).trans_eq (ack_succ_succ 5 _).symm)
  exact (w341392 4 c _).trans ((ack_mono_right 5 (le_trans (show _ ≤ ack 4 (ack 4 (ack 4 (r + 8))) by omega) this)).trans_eq
    (ack_succ_succ 5 _).symm)
section
variable {K K' : Type} [Field K] [Field K'] {r : K → K → Prop} {r' : K' → K' → Prop} (ρ : w287700 r) (ρ' : w287700 r') {S : Set (K × K')}
include ρ ρ'
theorem v791119 (c : Core r r') (f : S.Finite) {k : ℕ} (h : v364617 r r' (v510590 ((ack 4)^[7] k) S)) (b : K) :
    ∃ b', v364617 r r' (v510590 k (insert (b, b') S)) := by
  have p : 8 ^ (2 * k + 2) ≤ (ack 4)^[4] k := by
    have := v799560 (v799560 (v799560 (le_refl k)))
    rw [show 8 = 2 ^ 3 from rfl, ← pow_mul]; exact v150566 (le_trans (by omega) this)
  have q := v799560 (ack_mono_right 4 (ack_mono_right 4 p))
  have q' : _ ≤ ack 4 (ack 4 _) := w560602 (le_refl (8 ^ (2 * k + 2))) 2
  have q'' := ack_mono_right 4 (ack_mono_right 4 (Nat.pow_le_pow_left (show 2 ≤ 8 by omega) (2 * k + 2)))
  exact (c _ _ (w199528 f) (h.mono fun _ a => up (w799273 subset_rfl a) (le_trans (by omega) q)) b).imp fun _ h =>
    (h.mono (image_mono fun _ a => v288669.mono a (fun _ => v929462) le_rfl)).v955376 ρ ρ'
theorem v160903 (c : Core r r') (f : S.Finite) {ι : Type} (b : ι → K) (s : Finset ι) : ∀ k, v364617 r r' (v510590 ((ack 4)^[7 * s.card] k) S) →
    ∃ b' : ι → K', v364617 r r' (v510590 k (S ∪ (fun i => (b i, b' i)) '' s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun k h => ⟨0, by simpa using h⟩
  | insert i s n t =>
    intro k h
    rw [Finset.card_insert_of_notMem n, mul_add, Function.iterate_add_apply] at h
    obtain ⟨b', h⟩ := t _ h
    obtain ⟨x, h⟩ := v791119 ρ ρ' c (f.union (s.finite_toSet.image _)) h (b i)
    refine ⟨Function.update b' i x, h.mono (w885135 ?_)⟩
    rintro _ (a | ⟨j, a, rfl⟩)
    · exact .inr (.inl a)
    obtain rfl | a := Finset.mem_insert.1 a
    exacts [.inl (by simp), .inr (.inr ⟨j, a, by simp [Function.update_of_ne (ne_of_mem_of_not_mem a n)]⟩)]
end
theorem w840385.v078602 {A ι : Type} [CommRing A] {G : ℕ → Set A} (g : w840385 G) {k : ℕ} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ G k) :
    ∑ i ∈ s, x i ∈ G (k + s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact g.up (Nat.zero_le _) g.one.1
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((g.st _ _ (g.up (Nat.le_add_right _ _) (h i (by simp)))).2.2 _ (t fun i m => h i (by simp [m]))).1
open MvPolynomial
variable {σ K : Type} [Fintype σ] [Field K] {P : MvPolynomial σ K} {d : ℕ}
theorem v281426 (h : P.totalDegree ≤ d) {m} (a : m ∈ P.support) (i : σ) : m i ≤ d :=
  (monomial_le_degreeOf i a).trans ((degreeOf_le_totalDegree P i).trans h)
theorem w399777 (h : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  simpa using Finset.card_le_card_of_injOn (s := P.support) (t := Fintype.piFinset fun _ : σ => Finset.range (d + 1)) (fun m => ⇑m)
    (fun m a => by simpa [Nat.lt_succ_iff] using v281426 h a) DFunLike.coe_injective.injOn
theorem w840385.v481252 {N : ℕ → Set K} (g : w840385 N) :
    w840385 fun j => {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ j ∧ ∀ m, P.coeff m ∈ N (2 ^ ((j + 1) * (Fintype.card σ + 2)))} := by
  classical
  have z : ∀ {k}, 0 ∈ N k := g.up (Nat.zero_le _) g.one.1
  refine ⟨⟨⟨by simp, fun _ => z⟩, by simp, fun m => by rw [coeff_one]; split_ifs; exacts [g.up (Nat.zero_le _) g.one.2, z]⟩, fun j P p => ?_⟩
  have c : 2 ^ ((j + 1) * (Fintype.card σ + 2)) + 1 + P.support.card ≤ 2 ^ ((j + 1 + 1) * (Fintype.card σ + 2)) := by
    have := (w399777 p.1).trans ((Nat.pow_le_pow_left (Nat.pow_lt_pow_succ one_lt_two) _).trans ((pow_mul 2 _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)))))
    have := (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (j + 1) * (Fintype.card σ + 2) + 2 ≤ (j + 1 + 1) * (Fintype.card σ + 2) by nlinarith))
    have := Nat.two_pow_pos ((j + 1) * (Fintype.card σ + 2))
    omega
  have e : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos j.le_succ
  refine ⟨⟨p.1.trans e, fun m => g.up (by omega) (p.2 m)⟩, ⟨(totalDegree_neg P).trans_le (p.1.trans e), fun m =>
    g.up (by omega) (g.st _ _ (p.2 m)).2.1⟩, fun Q q => ⟨⟨(totalDegree_add P Q).trans ((max_le p.1 q.1).trans e), fun m =>
      g.up (by omega) ((g.st _ _ (p.2 m)).2.2 _ (q.2 m)).1⟩, (totalDegree_mul P Q).trans (by have := p.1; have := q.1; omega), fun m => ?_⟩⟩
  rw [P.as_sum, Finset.sum_mul, coeff_sum]
  exact g.up c (g.v078602 fun i _ => by rw [coeff_monomial_mul']; split_ifs; exacts [((g.st _ _ (p.2 _)).2.2 _ (q.2 _)).2, z])
variable (N : Set K) (a a' : σ → K)
def w869194 : Set (K × K) := (fun z => (z, z)) '' N ∪ range fun i => (a i, a' i)
variable {N}
theorem w047497 (h : P.totalDegree ≤ d) (c : ∀ m, P.coeff m ∈ N) :
    (eval a P, eval a' P) ∈ v510590 (d + Fintype.card σ + 1 + (d + 1) ^ Fintype.card σ) (w869194 N a a') := by
  rw [show (eval a P, eval a' P) = ∑ m ∈ P.support, (P.coeff m, P.coeff m) * ∏ i, (a i, a' i) ^ m i from
    Prod.ext (by simp [eval_eq', Prod.fst_sum, Prod.fst_prod]) (by simp [eval_eq', Prod.snd_sum, Prod.snd_prod])]
  exact up (v078602 fun m b => mul (v929462 (.inl ⟨_, c m, rfl⟩)) (v227210 (k := d) fun i _ => up (pow (k := 0) (v929462 (.inr ⟨i, rfl⟩)) _)
    (by have := v281426 h b i; omega))) (Nat.add_le_add_left (w399777 h) _)
theorem w506236 {r r' : K → K → Prop} (ρ : w287700 r) (ρ' : w287700 r') {N : ℕ → Set K} (g : w840385 N) {k : ℕ}
    (h : v364617 r r' ((fun P => (eval a P, eval a' P)) '' {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ (2 * k + 2) ∧
      ∀ m, P.coeff m ∈ N (2 ^ ((2 * k + 2 + 1) * (Fintype.card σ + 2)))})) : v364617 r r' (v510590 k (w869194 (N 0) a a')) := by
  classical
  have t := g.v481252 (σ := σ)
  have u : N 0 ⊆ N (2 ^ ((0 + 1) * (Fintype.card σ + 2))) := g.up (Nat.zero_le _)
  refine v364617.w348245 ρ ρ' (G := fun j => (eval a).prod (eval a') '' {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ j ∧
    ∀ m, P.coeff m ∈ N (2 ^ ((j + 1) * (Fintype.card σ + 2)))}) ⟨⟨⟨_, t.one.1, map_zero _⟩, _, t.one.2, map_one _⟩, ?_⟩ ?_ h
  · rintro j _ ⟨P, p, rfl⟩
    obtain ⟨b, c, e⟩ := t.st j P p
    exact ⟨⟨_, b, rfl⟩, ⟨_, c, map_neg _ _⟩, by rintro _ ⟨Q, q, rfl⟩; exact ⟨⟨_, (e Q q).1, map_add _ _ _⟩, _, (e Q q).2, map_mul _ _ _⟩⟩
  · rintro _ (⟨z, m, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C z, ⟨by simp, fun i => by rw [coeff_C]; split_ifs; exacts [u m, u g.one.1]⟩, by simp [RingHom.prod_apply]⟩
    · exact ⟨X i, ⟨by simp, fun j => by rw [X, coeff_monomial]; split_ifs; exacts [u g.one.2, u g.one.1]⟩, by simp [RingHom.prod_apply]⟩
end w399838.w419881
