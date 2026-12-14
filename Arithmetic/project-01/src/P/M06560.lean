import Mathlib
import P.M50363
import P.M27335
import P.M70065
import P.M35541

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open MvPolynomial Finset
open w598703 (w627172)

noncomputable section

namespace R

variable {k F ι : Type} [Field k] [Field F] [Algebra k F]

theorem v469795 [Fintype ι] (x : ι → F) : ∃ I : Finset ι, I.card = w627172 k x ∧ AlgebraicIndependent k (fun i : I => x i) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i : I => x i)) (x i) := w598703.w645496.w471897.2.2.2 k F ι x

theorem w905904 [Fintype ι] {x : ι → F} (h : Fintype.card ι ≤ w627172 k x) : AlgebraicIndependent k x := by
  obtain ⟨I, a, b, -⟩ := v469795 (k := k) x
  obtain rfl := eq_univ_of_card I (le_antisymm (card_le_univ I) (a ▸ h))
  exact b.comp (fun i => ⟨i, mem_univ i⟩) fun _ _ e => congrArg Subtype.val e

theorem w718298 {κ : Type} [Fintype κ] {x : ι → F} {g : κ → F} (h : ∀ i, x i ∈ w902030.w682469.w190958 k (Set.range g)) :
    w627172 k x ≤ w627172 k g := by
  obtain ⟨I, a, -, b⟩ := v469795 (k := k) g
  exact (w902030.w682469.w658368 x (fun i : I => g i) fun i => w902030.w682469.w414177
    (Set.range_subset_iff.2 fun j => w902030.w682469.w172242.2 (b j)) (h i)).trans_eq ((Fintype.card_coe I).trans a)

theorem w320139 [DecidableEq ι] {δ : ℕ} {y : ι → F} {S : Finset ι} {j : ι} (h : w287700 k δ y (insert j S)) (h' : ¬ w287700 k δ y S) :
    y j ∈ w902030.w682469.w190958 k (Set.range fun i : S => y i) := by
  by_cases hj : j ∈ S
  · exact w902030.w682469.w768784 _ ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨G, a, b, c, d⟩ := h
  obtain ⟨m, m0, -, w066881, w894543⟩ := split ⊤ hj ⟨a, b, c, fun _ => trivial⟩
  have o := w241079 ⊤ Subtype.val_injective (·.2) (Polynomial.leadingCoeff_ne_zero.2 m0) (w066881 _)
  let E := IntermediateField.adjoin k (Set.range fun i : S => y i)
  let φ : MvPolynomial S (⊤ : Subfield k) →+* E :=
    (aeval fun i : S => (⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) : _ →ₐ[(⊤ : Subfield k)] E).toRingHom
  have e : (algebraMap E F).comp φ = (aeval fun i : S => y i : _ →ₐ[(⊤ : Subfield k)] F).toRingHom :=
    ringHom_ext (fun a => by simp [φ]; rfl) fun i => by simp [φ]
  refine w902030.w682469.w172242.2 ⟨m.map φ, fun z => h' ⟨_, o.1, o.2.1, o.2.2.1, (w051246 _ _ y _).trans
    ((RingHom.congr_fun e _).symm.trans ((map_eq_zero (algebraMap E F)).2 ((Polynomial.coeff_map φ _).symm.trans
      (congrArg (·.coeff m.natDegree) z))))⟩, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
  exact (w894543 F y).trans d

theorem v113546 [Fintype ι] (D : Derivation k F F) (y : ι → F) (G : MvPolynomial ι k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p i hp => simp [hp, add_mul, sum_add_distrib, Pi.single_apply, apply_ite (aeval y), mul_sum, mul_assoc]

theorem w651257 {G : MvPolynomial ι k} {j : ι} {m : ι →₀ ℕ} (h : m ∈ (pderiv j G).support) :
    m + Finsupp.single j 1 ∈ G.support :=
  mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv G m ▸ mem_support_iff.1 h))

theorem w264669 {G : MvPolynomial ι k} (j : ι) {d : ℕ} (h : G.totalDegree ≤ d + 1) : (pderiv j G).totalDegree ≤ d :=
  Finset.sup_le fun m hm => by
    have := (le_totalDegree (w651257 hm)).trans h
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
    omega

theorem w111636 {G : MvPolynomial ι k} (j : ι) : (pderiv j G).vars ⊆ G.vars := fun i hi => by
  obtain ⟨m, a, b⟩ := (mem_vars i).1 hi
  exact (mem_vars i).2 ⟨_, w651257 a, Finsupp.support_mono le_self_add b⟩

theorem w000940 [CharZero k] {G : MvPolynomial ι k} {j : ι} (h : pderiv j G = 0) : j ∉ G.vars := fun hj => by
  obtain ⟨m, a, b⟩ := (mem_vars j).1 hj
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 b)))
  exact mul_ne_zero (mem_support_iff.1 a) (Nat.cast_add_one_ne_zero _) (by rw [← coeff_pderiv, h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])

theorem w455873 [Countable k] {S : Set F} (h : S.Countable) : Countable (IntermediateField.adjoin k S) :=
  Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le k S).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))

theorem v003468 (K : IntermediateField ℚ ℂ) [Countable K] [Algebra K F] [Finite ι] (y : ι → F) :
    ∃ η : ι → ℂ, ∀ G : MvPolynomial ι K, aeval η G = 0 ↔ aeval y G = 0 := by
  have := w455873 (k := K) (Set.countable_range y)
  obtain ⟨φ⟩ := w862368 K (IntermediateField.adjoin K (Set.range y))
  refine ⟨fun i => φ ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fun G => ?_⟩
  rw [← comp_aeval_apply, map_eq_zero, ← map_eq_zero (IntermediateField.adjoin K (Set.range y)).val, comp_aeval_apply]
  rfl

theorem w252806 {δ δ' : ℕ} (h : δ ≤ δ') {y : ι → F} {S : Finset ι} : w287700 k δ y S → w287700 k δ' y S :=
  fun ⟨G, a, b, c⟩ => ⟨G, a, b.trans h, c⟩

theorem w489194 [DecidableEq ι] {σ : Type} {δ : ℕ} {f : σ → ι} (hf : Function.Injective f) {y : ι → F} {S : Finset σ} :
    w287700 k δ y (S.image f) ↔ w287700 k δ (y ∘ f) S := by
  refine ⟨fun ⟨G, g1, g2, w731638, w969539⟩ => ?_, fun ⟨G, g1, g2, w731638, w969539⟩ => ⟨rename f G,
    (map_ne_zero_iff _ (rename_injective f hf)).2 g1, (totalDegree_rename_le _ _).trans g2,
    fun i hi => (mem_vars_rename f G hi).elim fun s e => e.2 ▸ mem_image_of_mem f (w731638 s e.1), (aeval_rename _ _ _).trans w969539⟩⟩
  obtain ⟨G', u, v, rfl⟩ := w622304 ⊤ (f := fun i : S => f i.1) (hf.comp Subtype.val_injective)
    (fun i hi => (mem_image.1 hi).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩) ⟨g1, g2, w731638, fun _ => trivial⟩
  have o := w241079 ⊤ Subtype.val_injective (·.2) u v
  exact ⟨_, o.1, o.2.1, o.2.2.1, (w051246 _ _ (y ∘ f) G').trans ((w051246 _ _ y G').symm.trans w969539)⟩

theorem w025380 {σ F' : Type} [Field F'] [Algebra k F'] {δ e : ℕ} {f : σ → ι} (hf : Function.Injective f) {η : ι → F}
    {y : ι → F'} (h : w987886 k δ e η y) : w987886 k δ e (η ∘ f) (y ∘ f) := by
  classical
  exact ⟨fun G z => (aeval_rename f y G).symm.trans (h.1 _ ((aeval_rename f η G).trans z)), fun G g z =>
    (aeval_rename f η G).symm.trans (h.2.1 _ ((totalDegree_rename_le _ _).trans g) ((aeval_rename f y G).trans z)),
    fun S => (h.2.2 (S.image f)).imp (fun a => a.comp (fun i : S => ⟨f i, mem_image_of_mem f i.2⟩)
      fun _ _ e => Subtype.ext (hf (congrArg (·.1) e))) (w489194 hf).1⟩

theorem w557086 (w324956 : w078078) [CharZero k] [Fintype ι] {E Ω : Type} [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]
    (φ : E →ₐ[k] Ω) (ψ : E →ₐ[k] F) (y l : ι → E) (h : ∀ G : MvPolynomial ι k, aeval (fun i => ψ (y i)) G = 0 →
      ∑ j, aeval (fun i => ψ (y i)) (pderiv j G) * ψ (l j) = 0) : ∃ D : Derivation k Ω Ω, ∀ j, D (φ (y j)) = φ (l j) := by
  classical
  have ex : ∀ S : Finset ι, ∃ d, AlgebraicIndependent k (fun i : S => φ (y i)) ∨ w287700 k d (fun i => φ (y i)) S := fun S =>
    by_contra fun n => n ⟨0, .inl (w495463 (y := fun i => φ (y i)) fun G a b =>
      by_contra fun c => n ⟨_, .inr ⟨G, c, le_rfl, a, b⟩⟩)⟩
  choose d hd using ex
  refine w324956 k Ω ι (univ.sup d) _ (fun i => φ (l i)) (fun S => (hd S).imp_right (w252806 (le_sup (mem_univ S))))
    fun G _ z => ?_
  have a : ∀ G : MvPolynomial ι k, aeval (fun i => φ (y i)) G = φ (aeval y G) := fun G => by rw [comp_aeval_apply]
  have b : ∀ G : MvPolynomial ι k, aeval (fun i => ψ (y i)) G = ψ (aeval y G) := fun G => by rw [comp_aeval_apply]
  simp only [a, b, ← map_mul, ← map_sum, map_eq_zero] at h z ⊢
  exact h G z

theorem w015724 (w324956 : w078078) [CharZero k] [Fintype ι] {d : ℕ} (h2 : 2 ≤ d) {η : ι ⊕ ι → F} {y : ι → F} {D : Derivation k F F}
    (h : w987886 k d (d ^ 2) η (Sum.elim y fun i => D (y i))) : ∃ D' : Derivation k F F, ∀ j, D' (η (.inl j)) = η (.inr j) := by
  have c := w025380 Sum.inl_injective h
  refine w324956 k F ι d (η ∘ .inl) (η ∘ .inr) c.2.2 fun G g z => ?_
  have z' : aeval y G = 0 := c.1 G z
  simpa [aeval_rename] using h.2.1 (∑ j, rename .inl (pderiv j G) * X (.inr j)) (totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans (w264669 j (g.trans d.le_succ)))
      (totalDegree_X _).le).trans (by nlinarith))) (by simpa [aeval_rename, z'] using (v113546 D y G).symm)

end R

open R

theorem w765134 : w243048 → w976268 → w775187 := by
  classical
  intro rel lift K ι _ M δ y _ hM hδ h2
  let 𝓘 : ℕ → Finset (Finset ι) := fun k => univ.filter fun S => ¬ w287700 K (δ ^ (4 * M + 8) ^ k) y S
  have w097175 : ∀ {a b}, a ≤ b → δ ^ (4 * M + 8) ^ a ≤ δ ^ (4 * M + 8) ^ b := fun h =>
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h)
  obtain ⟨k, hk, e⟩ : ∃ k ≤ 2 ^ M, 𝓘 (k + 1) = 𝓘 k := by
    by_contra! h
    have : ∀ k ≤ 2 ^ M + 1, (𝓘 k).card + k ≤ 2 ^ M := fun k => by
      induction k with
      | zero => exact fun _ => (card_le_univ _).trans (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos hM))
      | succ k ih =>
        intro hk
        have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨monotone_filter_right _ fun S _ => mt (w252806 (w097175 k.le_succ)),
          h k (by omega)⟩)
        have := ih (by omega)
        change (𝓘 (k + 1)).card < (𝓘 k).card at *
        omega
    have := this _ le_rfl
    omega
  have d1 : δ ≤ δ ^ (4 * M + 8) ^ k := by simpa using w097175 k.zero_le
  have e' : ∀ S, w287700 K (((δ ^ (4 * M + 8) ^ k) ^ 2) ^ (2 * M + 4)) y S → w287700 K (δ ^ (4 * M + 8) ^ k) y S := fun S h =>
    by_contra fun h' => (mem_filter.1 (e.ge (mem_filter.2 ⟨mem_univ S, h'⟩))).2 (by convert h using 1; ring)
  refine ⟨δ ^ (4 * M + 8) ^ k, ?_⟩
  have d2 := w097175 hk
  clear e
  generalize δ ^ (4 * M + 8) ^ k = d at *
  have w382937 : ∀ S, ¬ w287700 K d y S → ∃ I, S ⊆ I ∧ ¬ w287700 K d y I ∧ (∀ j, j ∉ I → w287700 K d y (insert j I)) ∧
      ∀ I', S ⊆ I' → ¬ w287700 K d y I' → I'.card ≤ I.card := fun S h => by
    obtain ⟨I, a, b⟩ := Set.exists_max_image {I | S ⊆ I ∧ ¬ w287700 K d y I} card (Set.toFinite _) ⟨S, subset_rfl, h⟩
    exact ⟨I, a.1, a.2, fun j hj => by_contra fun h' => (b _ ⟨a.1.trans (subset_insert _ _), h'⟩).not_gt
      (by rw [card_insert_of_notMem hj]; omega), fun I' c d => b I' ⟨c, d⟩⟩
  obtain ⟨I, -, w674330, w399631, w514551⟩ := w382937 ∅ fun ⟨G, a, _, c, d⟩ => a (w442990 (algebraicIndependent_empty_type) c d)
  choose! G g1 g2 w731638 w969539 using w399631
  obtain ⟨R, Qs, -, r1, r2, w080042⟩ := w091492 rel lift K ι M d ⊤ I G hM (hδ.trans d1) (h2.trans d1)
    fun j h => ⟨g1 j h, g2 j h, w731638 j h, fun _ => trivial⟩
  obtain ⟨q, hq, le⟩ := (w080042 _ (RingHom.ker_isPrime (aeval y)) w969539).resolve_left fun ⟨j, h⟩ =>
    w674330 ⟨_, (r1 j).1.1, (r1 j).1.2.1, (r1 j).1.2.2.1, h⟩
  obtain ⟨_, -, w105579, w358612⟩ := r2 q hq
  obtain ⟨F, _, _, y', hy⟩ := w341665 q
  obtain ⟨η, hη⟩ := v003468 K y'
  replace hη := fun G => (hη G).trans (hy G)
  have w396367 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have p2 : ∀ G : MvPolynomial ι K, G.totalDegree ≤ d ^ 2 → aeval y G = 0 → aeval η G = 0 := fun G a b =>
    (hη G).2 (by_contra fun c => by
      obtain ⟨R', u, v⟩ := w358612 _ G w396367 ⟨fun z => c (z ▸ zero_mem q), a, subset_univ _, fun _ => trivial⟩ c
      exact w674330 (e' I ⟨R', v.1, v.2.1, v.2.2.1, sup_le le ((Ideal.span_singleton_le_iff_mem _).2 b) u⟩))
  have w042049 : ∀ S, w287700 K d η S ↔ w287700 K d y S := fun S => exists_congr fun G => and_congr_right fun _ =>
    and_congr_right fun a => and_congr_right fun _ => ⟨fun z => le ((hη G).1 z), p2 G (a.trans w396367)⟩
  refine ⟨η, d1, d2, fun G z => le ((hη G).1 z), p2, fun S => or_iff_not_imp_right.2 fun h => ?_⟩
  obtain ⟨I', a, b, c, -⟩ := w382937 S (mt (w042049 S).2 h)
  refine (w905904 (x := fun i : I' => η i) (le_trans (by simpa using w514551 I' (empty_subset _) b)
    ((w902030.w682469.w533814 η _ (w495463 fun G u v => w105579 G ((hη G).1 v) u)).trans (w718298 fun j => ?_)))).comp
      (fun i : S => ⟨i, a i.2⟩) fun _ _ e => Subtype.ext (congrArg (·.1) e)
  by_cases hj : j ∈ I'
  exacts [w902030.w682469.w768784 _ ⟨⟨j, hj⟩, rfl⟩, w320139 ((w042049 _).2 (c j hj)) (mt (w042049 _).1 b)]

theorem w959893 : w078078 := by
  classical
  intro K F ι _ _ _ _ _ δ η l h1 h2
  obtain ⟨I, a, b, -⟩ := v469795 (k := K) η
  obtain ⟨D, hD⟩ := w598703.w210908.w037199 K F I _ b fun i => l i
  refine ⟨D, fun j => by_contra fun ne => ?_⟩
  have hj : j ∉ I := fun h => ne (hD ⟨j, h⟩)
  have key : ∀ d ≤ δ, ¬ w287700 K d η (insert j I) := fun d => by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    rintro hd ⟨G, g1, g2, w731638, w969539⟩
    have p0 : pderiv j G ≠ 0 := fun z => g1 (w442990 b
      (fun i hi => (mem_insert.1 (w731638 i hi)).resolve_left fun e => w000940 z (e ▸ hi)) w969539)
    rcases d with _ | d
    · exact p0 (by rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 g2), pderiv_C])
    refine ih d d.lt_succ_self (by omega) ⟨_, p0, w264669 j g2, fun i hi => w731638 i (w111636 j hi), ?_⟩
    have c := sub_eq_zero.2 ((v113546 D η G).symm.trans ((congrArg D w969539).trans (D.map_zero.trans (h2 G (g2.trans hd) w969539).symm)))
    rw [← sum_sub_distrib, sum_eq_single j (fun i _ e => by
      by_cases hi : i ∈ I
      · rw [hD ⟨i, hi⟩, sub_self]
      · simp [pderiv_eq_zero_of_notMem_vars fun v => (mem_insert.1 (w731638 i v)).elim e hi]) (by simp), ← mul_sub] at c
    exact (mul_eq_zero.1 c).resolve_right (sub_ne_zero.2 ne)
  have := w902030.w682469.w533814 η _ ((h1 _).resolve_right (key δ le_rfl))
  rw [Fintype.card_coe, card_insert_of_notMem hj] at this
  omega

theorem w474629 : w078078 → w303248 := by
  intro w324956 K F ι κ _ _ _ _ y l w _ h
  obtain ⟨E, _, u, hu⟩ : ∃ E : IntermediateField K F, Countable E ∧ ∃ u : (ι ⊕ ι) ⊕ κ → E,
      ∀ i, (u i : F) = Sum.elim (Sum.elim y l) w i :=
    ⟨_, w455873 (Set.countable_range _), fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fun _ => rfl⟩
  obtain ⟨φ⟩ := w862368 K E
  have a : ∀ i, E.val (u (.inl (.inl i))) = y i := fun i => hu _
  have b : ∀ i, E.val (u (.inl (.inr i))) = l i := fun i => hu _
  obtain ⟨D, hD⟩ := w557086 w324956 φ E.val (fun i => u (.inl (.inl i))) (fun i => u (.inl (.inr i))) (by simpa only [a, b] using h)
  exact ⟨E, φ, D, _, _, fun k => u (.inr k), fun j => ⟨a j, b j, hD j⟩, fun _ => hu _⟩

theorem w164104 : w078078 → w775187 → w466424 := by
  intro w324956 w493601 K ι _ M δ y D hK hM hδ h2
  obtain ⟨d, η, d1, d2, h⟩ := w493601 K (ι ⊕ ι) M δ (Sum.elim y fun i => D (y i)) hK (by simp; omega) hδ h2
  obtain ⟨D', hD⟩ := w015724 w324956 (h2.trans d1) h
  refine ⟨d, η ∘ .inl, D', d1, d2, ?_⟩
  rw [show (Sum.elim (η ∘ .inl) fun i => D' ((η ∘ .inl) i)) = η from funext (by rintro (i | i); exacts [rfl, hD i])]
  exact ⟨h.1, fun G g => h.2.1 G (g.trans (Nat.le_self_pow two_ne_zero d)), h.2.2⟩

end

end w510821
