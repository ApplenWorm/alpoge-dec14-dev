import Mathlib
import P.M50363
import P.M83854

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open MvPolynomial Finset

noncomputable section

namespace R

theorem w251443 {k ι : Type} [Field k] {K : Set k} {δ δ' : ℕ} {S S' : Finset ι} {G : MvPolynomial ι k} (a : δ ≤ δ')
    (b : S ⊆ S') (h : w662836 K δ S G) : w662836 K δ' S' G := ⟨h.1, h.2.1.trans a, h.2.2.1.trans b, h.2.2.2⟩

variable {n : ℕ}

theorem w744359 {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (a : e ≤ e') (h : w239815 K e q) :
    w239815 K e' q := fun S s => (h S s).imp fun _ g => ⟨g.1, g.2.1, g.2.2.1.trans a, g.2.2.2⟩

theorem w700941 {q : Ideal (MvPolynomial (Fin n) ℂ)} {I : Finset (Fin n)} (h : ∀ F ∈ q, F.vars ⊆ I → F = 0) :
    I.card ≤ w211692.w455328 q := by
  by_contra! c
  obtain ⟨S, a, b⟩ := exists_subset_card_eq (Nat.succ_le_of_lt c)
  obtain ⟨G, u, v⟩ := w211692.Z.w798481.w547718 q id S b
  exact u (rename_injective _ Subtype.val_injective ((h _ v fun i hi => (mem_vars_rename _ G hi).elim
    fun s e => a (e.2 ▸ s.2)).trans (map_zero _).symm))

theorem v272779 (w331580 : w586338) {e u : ℕ} (K : Subfield ℂ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))) (hn : n ≤ e) (h2 : 2 ≤ e)
    (hu : e ≤ u) (H : ∀ q', q'.IsPrime → w239815 K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ u ∧
      (∀ F ∈ Fs, w662836 (K : Set ℂ) u univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q)
    (G : Finset (Fin n) → MvPolynomial (Fin n) ℂ) (I : Finset (Fin n)) (hG : ∀ S, S.card = I.card + 1 → w662836 K e S (G S)) :
    ∃ (Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ))) (A : Finset (MvPolynomial (Fin n) ℂ)), Qs.card ≤ u ^ n ∧
      A.card ≤ u ^ (n + 2) ∧ (∀ F ∈ A, w662836 K (u ^ (2 * n + 4)) I F) ∧ ∀ q ∈ 𝒬, q.IsPrime →
        (∀ S, S.card = I.card + 1 → G S ∈ q) → (q ∈ Qs ∧ w239815 K e q) ∨ ∃ F ∈ A, F ∈ q := by
  classical
  obtain ⟨R, Qs, w575353, r1, r2, w080042⟩ := w331580 ℂ (Fin n) n e K I (fun j => G (insert j I)) (by simp) hn h2
    fun j h => hG _ (card_insert_of_notMem h)
  have ex : ∀ q' ∈ Qs, ∃ A : Finset (MvPolynomial (Fin n) ℂ), A.card ≤ u ∧ (∀ F ∈ A, w662836 K (u ^ (2 * n + 4)) I F) ∧
      ∀ q ∈ 𝒬, q' ≤ q → (∀ S, S.card = I.card + 1 → G S ∈ q) → (q' = q ∧ w239815 K e q') ∨ ∃ F ∈ A, F ∈ q := fun q' hq => by
    obtain ⟨a, -, b, c⟩ := r2 q' hq
    choose! ρ c1 c2 using fun F => c u F hu
    have w915672 : ∀ q F, q' ≤ q → F ∈ q → q' ⊔ Ideal.span {F} ≤ q := fun q F h h' =>
      sup_le h ((Ideal.span_singleton_le_iff_mem _).2 h')
    by_cases! h : ∀ S, S.card = I.card + 1 → G S ∈ q'
    · have d : w239815 K e q' := fun S hS => by
        obtain ⟨S', s1, s2⟩ := exists_subset_card_eq (s := S) (n := I.card + 1) (by have := w700941 b; omega)
        exact ⟨_, h S' s2, w251443 le_rfl s1 (hG S' s2)⟩
      obtain ⟨Fs, f1, f2, w207706⟩ := H q' a d
      refine ⟨Fs.image ρ, card_image_le.trans f1, forall_mem_image.2 fun F hF => c2 F (f2 F hF).1 (f2 F hF).2,
        fun q hq le _ => le.eq_or_lt.imp (fun e => ⟨e, d⟩) fun lt => ?_⟩
      obtain ⟨F, a, b⟩ := w207706 q hq lt
      exact ⟨_, mem_image_of_mem ρ a, w915672 q F le b (c1 F (f2 F a).1 (f2 F a).2)⟩
    · obtain ⟨S, s1, s2⟩ := h
      have o := w251443 hu (subset_univ S) (hG S s1)
      exact ⟨{ρ (G S)}, by simp; omega, by simpa using c2 _ o s2,
        fun q _ le g => .inr ⟨_, mem_singleton_self _, w915672 q _ le (g S s1) (c1 _ o s2)⟩⟩
  choose! A a1 a2 a3 using ex
  replace w575353 := w575353.trans (Nat.pow_le_pow_left hu n)
  refine ⟨Qs, univ.image R ∪ Qs.biUnion A, w575353, (card_union_le _ _).trans ((add_le_add
    (card_image_le.trans_eq (card_fin n)) ((card_biUnion_le_card_mul _ _ u a1).trans (Nat.mul_le_mul_right u w575353))).trans ?_),
    fun F hF => ?_, fun q hq hp g => ?_⟩
  · have : u ≤ u ^ n * u := Nat.le_mul_of_pos_left u (Nat.pow_pos (by omega))
    have := Nat.mul_le_mul_left (u ^ n * u) (h2.trans hu)
    rw [pow_succ, pow_succ]
    omega
  · rcases mem_union.1 hF with h | h
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact w251443 (hu.trans (Nat.le_self_pow (by omega) u)) subset_rfl (r1 j).1
    · obtain ⟨q', a, b⟩ := mem_biUnion.1 h
      exact a2 q' a F b
  · rcases w080042 q hp fun j h => g _ (card_insert_of_notMem h) with ⟨j, h⟩ | ⟨q', a, b⟩
    · exact .inr ⟨_, mem_union_left _ (mem_image_of_mem R (mem_univ j)), h⟩
    · exact (a3 q' a q hq b g).imp (fun ⟨h, h'⟩ => h ▸ ⟨a, h'⟩)
        fun ⟨F, c, d⟩ => ⟨F, mem_union_right _ (mem_biUnion.2 ⟨q', a, c⟩), d⟩

theorem w232604 {u E X : ℕ} (h2 : 2 ≤ u) (hE : u ^ 2 ^ (n + 5) ≤ E) (hX : 1 ≤ X) :
    2 ^ n * u ^ n + (u ^ (n + 2)) ^ 2 ^ n * X ≤ X * E ^ (n + 1) := by
  have l : n < 2 ^ n := Nat.lt_two_pow_self
  have a : 2 ^ n * u ^ n ≤ (u ^ (n + 2)) ^ 2 ^ n := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 n)).trans (by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith))
  have b : (u ^ (n + 2)) ^ 2 ^ n * u ≤ E ^ (n + 1) := le_trans (by
    rw [← pow_mul, ← pow_mul, ← pow_succ, pow_add 2]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)) (Nat.pow_le_pow_left hE _)
  generalize (u ^ (n + 2)) ^ 2 ^ n = W at *
  have := Nat.mul_le_mul_left X ((Nat.mul_le_mul_left W h2).trans b)
  nlinarith [Nat.mul_le_mul_left W hX]

end R

open R

theorem w423606 : w586338 → w660110 := by
  classical
  intro w331580 n δ K f 𝒬 hn h2 _ hf hp H
  generalize hφ : (fun e => f e ^ 2 ^ (n + 5)) = φ
  replace hφ : ∀ e, f e ^ 2 ^ (n + 5) = φ e := congrFun hφ
  have w143137 : ∀ e, e ≤ φ e := fun e => (hf e).trans ((Nat.le_self_pow (by positivity) _).trans_eq (hφ e))
  have key : ∀ m e, δ ≤ e → ∀ G : Finset (Fin n) → MvPolynomial (Fin n) ℂ, (∀ S, S.card = m → w662836 K e S (G S)) →
      ∃ T : Finset (Ideal (MvPolynomial (Fin n) ℂ)), T.card ≤ (φ^[m] e) ^ ((n + 1) * m) ∧
        ∀ q ∈ 𝒬, (∀ S, S.card = m → G S ∈ q) → q ∈ T ∧ w239815 K (φ^[m] e) q := fun m => by
    induction m with
    | zero =>
      refine fun e _ G hG => ⟨∅, by simp, fun q hq g => ((hG ∅ rfl).1 ?_).elim⟩
      have := hp q hq
      obtain ⟨F, _, _, y, hy⟩ := w341665 q
      exact w442990 algebraicIndependent_empty_type (hG ∅ rfl).2.2.1 ((hy _).2 (g ∅ rfl))
    | succ m ih =>
      intro e he G hG
      have w780697 := (h2.trans he).trans (hf e)
      have l : n < 2 ^ n := Nat.lt_two_pow_self
      have ex : ∀ I : Finset (Fin n), ∃ (Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ))) (A : Finset (MvPolynomial (Fin n) ℂ)),
          Qs.card ≤ f e ^ n ∧ A.card ≤ f e ^ (n + 2) ∧ (I.card = m → ∀ F ∈ A, w662836 K (φ e) I F) ∧ ∀ q ∈ 𝒬,
            (∀ S, S.card = m + 1 → G S ∈ q) → (q ∈ Qs ∧ w239815 K e q) ∨ ∃ F ∈ A, F ∈ q := fun I => by
        by_cases h : I.card = m
        · subst h
          obtain ⟨Qs, A, a, b, c, d⟩ := v272779 w331580 K.toSubfield 𝒬 (hn.trans he) (h2.trans he) (hf e) (fun q' => H e q' he) G I hG
          exact ⟨Qs, A, a, b, fun _ F hF => w251443 ((Nat.pow_le_pow_right (by omega) (by rw [pow_add]; omega)).trans_eq (hφ e))
            subset_rfl (c F hF), fun q hq => d q hq (hp q hq)⟩
        · exact ⟨∅, {0}, by simp, Nat.pow_pos (by omega), fun h' => absurd h' h,
            fun q _ _ => .inr ⟨0, mem_singleton_self _, zero_mem q⟩⟩
      choose Qs A a1 a2 a3 w560602 using ex
      choose! T t1 t2 using ih (φ e) (he.trans (w143137 e))
      have nd : ∀ G' ∈ Fintype.piFinset A, ∀ S, S.card = m → w662836 K (φ e) S (G' S) := fun G' h S s =>
        a3 S s _ (Fintype.mem_piFinset.1 h S)
      have it : φ e ≤ φ^[m] (φ e) := Function.id_le_iterate_of_id_le w143137 m _
      have c : (univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
      rw [Function.iterate_succ_apply, mul_add_one, pow_add]
      refine ⟨univ.biUnion Qs ∪ (Fintype.piFinset A).biUnion T, (card_union_le _ _).trans ((add_le_add
        (card_biUnion_le_card_mul _ _ _ fun I _ => a1 I) ((card_biUnion_le_card_mul _ _ _ fun G' h => t1 G' (nd G' h)).trans
          (Nat.mul_le_mul_right _ ((Fintype.card_piFinset A).trans_le (prod_le_pow_card _ _ _ fun I _ => a2 I))))).trans
        (c ▸ w232604 w780697 ((hφ e).trans_le it) (Nat.pow_pos (by have := w143137 e; omega)))), fun q hq g => ?_⟩
      by_cases h : ∃ I, q ∈ Qs I ∧ w239815 K e q
      · exact h.elim fun I h => ⟨mem_union_left _ (mem_biUnion.2 ⟨I, mem_univ I, h.1⟩), w744359 ((w143137 e).trans it) h.2⟩
      choose G' g1 g2 using fun I => (w560602 I q hq g).resolve_left fun h' => h ⟨I, h'⟩
      have b := Fintype.mem_piFinset.2 g1
      exact (t2 G' (nd G' b) q hq fun S _ => g2 S).imp_left fun c => mem_union_right _ (mem_biUnion.2 ⟨G', b, c⟩)
  obtain ⟨T, a, b⟩ := key (n + 1) δ le_rfl (fun _ => 0) fun S s => absurd (card_finset_fin_le S) (by omega)
  have s : 𝒬 ⊆ T := fun q hq => (b q hq fun _ _ => zero_mem q).1
  exact ⟨T.finite_toSet.subset s, (Set.ncard_le_ncard s T.finite_toSet).trans (by rwa [Set.ncard_coe_finset, sq]),
    fun q hq => (b q hq fun _ _ => zero_mem q).2⟩

end

end w510821
