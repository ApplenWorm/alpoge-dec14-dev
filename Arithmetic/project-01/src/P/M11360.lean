import P.M45289
set_option autoImplicit false

noncomputable section
namespace w675311.C.w186441
open MvPolynomial Set w341306 w341306.w618655 w675311.E IntermediateField Module
variable {K Ω R σ τ ι : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra K R]

theorem lift {P : MvPolynomial σ Ω} (h : ∀ α ∈ P.support, P.coeff α ∈ range (algebraMap K Ω)) : ∃ Q, map (algebraMap K Ω) Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => (mem_coeffs_iff.1 m).elim fun α q => q.2 ▸ h α q.1
theorem w397363 {s : ℕ} (S : Finset Ω) (h : ∀ a ∈ S, IsIntegral K a ∧ (minpoly K a).natDegree ≤ s) : finrank K (adjoin K (S : Set Ω)) ≤ s ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert a S n ih =>
    rw [Finset.coe_insert, insert_eq, adjoin_union, Finset.card_insert_of_notMem n, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (Finset.mem_insert_self a S)).1).trans_le (h a (Finset.mem_insert_self a S)).2)
      (ih fun b m => h b (Finset.mem_insert_of_mem m)))
theorem w074208 {N s : ℕ} {P : v288669 N Ω} (h : P.totalDegree < s) (l : N ≤ s) : P.support.card ≤ s ^ s :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin N => Finset.range s) (fun α : Fin N →₀ ℕ => ⇑α) (fun α m => by
    simpa using fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans_lt h) DFunLike.coe_injective.injOn).trans
    (by simpa using Nat.pow_le_pow_right (n := s) (by omega) l)
variable [Fintype ι] {k : ℕ} {y : ι → K}
theorem val {t : Ω} (h : w618655.Val k (algebraMap K Ω ∘ y) t) : ∃ b, w618655.Val k y b ∧ algebraMap K Ω b = t :=
  h.elim fun P q => ⟨_, ⟨P, q.1, rfl⟩, (comp_aeval_apply y (algebraMap K Ω).toIntAlgHom P).trans q.2⟩
theorem v784864 {t : Ω} (h : w851393 k (algebraMap K Ω ∘ y) t) : IsIntegral K t ∧ (minpoly K t).natDegree ≤ k := by
  obtain ⟨a, a0, v, z⟩ := h
  choose b _ e using fun j => val (v j)
  have n : ∑ j : Fin k, Polynomial.monomial j (b j) ≠ 0 := fun q => a0 (funext fun j => by
    have := congrArg (Polynomial.coeff · j) q
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Polynomial.coeff_zero] at this
    rw [← e, this, map_zero]
    rfl)
  have r : Polynomial.aeval t (∑ j : Fin k, Polynomial.monomial j (b j)) = 0 := by simpa only [map_sum, Polynomial.aeval_monomial, e] using z
  exact ⟨IsAlgebraic.isIntegral ⟨_, n, r⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd K t r) n).trans
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_monomial_le _).trans j.2.le)⟩
theorem v467982 [Fintype σ] [Fintype τ] {N N' s : ℕ} (l : k < s ∧ N ≤ s ∧ N' ≤ s ∧ Fintype.card σ ≤ s ∧ Fintype.card τ ≤ s) {a : σ → v288669 N Ω} {f : τ → v288669 N' Ω}
    (ha : ∀ o, w231743 {t | w851393 k (algebraMap K Ω ∘ y) t} k (a o)) (hf : ∀ o, w231743 {t | w851393 k (algebraMap K Ω ∘ y) t} k (f o)) : ∃ (L : IntermediateField K Ω) (a' : σ → v288669 N L) (f' : τ → v288669 N' L),
      FiniteDimensional K L ∧ finrank K L ≤ s ^ (2 * (s * s ^ s)) ∧ (fun o => map (algebraMap L Ω) (a' o)) = a ∧ (fun o => map (algebraMap L Ω) (f' o)) = f := by
  classical
  obtain ⟨S, c, h, p, q⟩ : ∃ S : Finset Ω, S.card ≤ 2 * (s * s ^ s) ∧ (∀ t ∈ S, w851393 k (algebraMap K Ω ∘ y) t) ∧ (∀ o, ∀ α ∈ (a o).support, (a o).coeff α ∈ S) ∧ ∀ o, ∀ α ∈ (f o).support, (f o).coeff α ∈ S := by
    refine ⟨(Finset.univ.biUnion fun o => (a o).support.image (a o).coeff) ∪ Finset.univ.biUnion fun o => (f o).support.image (f o).coeff, (Finset.card_union_le _ _).trans
      ((add_le_add ((Finset.card_biUnion_le_card_mul _ _ _ fun o _ => Finset.card_image_le.trans (w074208 ((ha o).1.trans_lt l.1) l.2.1)).trans (Nat.mul_le_mul_right _ l.2.2.2.1))
        ((Finset.card_biUnion_le_card_mul _ _ _ fun o _ => Finset.card_image_le.trans (w074208 ((hf o).1.trans_lt l.1) l.2.2.1)).trans (Nat.mul_le_mul_right _ l.2.2.2.2))).trans_eq (two_mul _).symm),
      fun t m => ?_, fun o α m => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, Finset.mem_image_of_mem _ m⟩),
      fun o α m => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, Finset.mem_image_of_mem _ m⟩)⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at m
    rcases m with ⟨o, -, α, -, rfl⟩ | ⟨o, -, α, -, rfl⟩
    exacts [(ha o).2 α, (hf o).2 α]
  choose a' p' using fun o => lift (K := adjoin K (S : Set Ω)) fun α m => ⟨⟨_, subset_adjoin K _ (p o α m)⟩, rfl⟩
  choose f' q' using fun o => lift (K := adjoin K (S : Set Ω)) fun α m => ⟨⟨_, subset_adjoin K _ (q o α m)⟩, rfl⟩
  exact ⟨_, a', f', finiteDimensional_adjoin fun t m => (v784864 (h t m)).1, (w397363 S fun t m => (v784864 (h t m)).imp_right fun u => u.trans l.1.le).trans (Nat.pow_le_pow_right (by omega) c),
    funext p', funext q'⟩
theorem v294300 (w : w903617) {N : ℕ} {χ : v288669 N Ω} (h : w231743 {t | w618655.Val k (algebraMap K Ω ∘ y) t} k χ) : ∃ χ' : v288669 N K, map (algebraMap K Ω) χ' = χ ∧ χ'.totalDegree ≤ k ∧ ∀ α, w787591 (k + 1) y (χ'.coeff α) := by
  obtain ⟨χ', rfl⟩ := lift (K := K) fun α _ => (val (h.2 α)).imp fun _ q => q.2
  refine ⟨χ', rfl, le_of_eq_of_le (by rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap K Ω).injective]) h.1, fun α => ⟨1, one_ne_zero,
    ⟨1, (w ι 1 _).1 (by simp) fun β => by classical rw [coeff_one]; split_ifs <;> simp, map_one _⟩, ?_⟩⟩
  obtain ⟨b, ⟨P, p, rfl⟩, e⟩ := val (h.2 α)
  exact ⟨P, ((w ι P k).2.2 p).1 _ k.le_succ, ((algebraMap K Ω).injective (e.trans (coeff_map _ _ _))).trans (one_mul _).symm⟩
variable {e : ℕ} {a : Option τ → MvPolynomial σ K} (ha : ∀ o, (a o).IsHomogeneous e)
include ha
theorem w029846 (P : MvPolynomial τ K) : ∃ (D : ℕ) (H : MvPolynomial σ K), H.IsHomogeneous (e * D) ∧ ∀ (F : Type) [Field F] [Algebra K F] (x : σ → F) (t : τ → F),
    (∀ o, aeval x (a (some o)) = aeval x (a none) * t o) → aeval x H = aeval x (a none) ^ D * aeval t P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ _, fun F _ _ x t _ => by simp⟩
  | add P P' p p' =>
    obtain ⟨D, H, m, p⟩ := p
    obtain ⟨D', H', m', p'⟩ := p'
    refine ⟨D + D', H * a none ^ D' + a none ^ D * H', by rw [mul_add]; exact (m.mul ((ha _).pow _)).add (((ha _).pow _).mul m'), fun F _ _ x t h => ?_⟩
    simp only [map_add, map_mul, map_pow, p F x t h, p' F x t h]
    ring
  | mul_X P j p =>
    obtain ⟨D, H, m, p⟩ := p
    refine ⟨D + 1, H * a (some j), m.mul (ha _), fun F _ _ x t h => ?_⟩
    simp only [map_mul, aeval_X, p F x t h, h j]
    ring
theorem w448229 {Z : (σ → Ω) → Prop} {x : σ → R} (x0 : x ≠ 0) (top : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) (up : ∀ H : MvPolynomial σ K, (∀ p, Z p → aeval p H = 0) → aeval x H = 0)
    (w807418 : ∀ (H : MvPolynomial σ K) m, H.IsHomogeneous m → aeval x H = 0 → ∀ p, Z p → aeval p H = 0) {χ : MvPolynomial τ K} {f : σ → MvPolynomial τ K}
    (h : ∀ p t, Z p → aeval p (a none) ≠ 0 → (∀ o, aeval p (a (some o)) = aeval p (a none) * t o) → aeval t χ = 0 ∧ ∀ i j, p i * aeval t (f j) = p j * aeval t (f i))
    (h' : ∃ p t i, Z p ∧ aeval p (a none) ≠ 0 ∧ (∀ o, aeval p (a (some o)) = aeval p (a none) * t o) ∧ aeval t (f i) ≠ 0) : ∃ t : τ → R, adjoin K (range t) = ⊤ ∧ aeval t χ = 0 := by
  obtain ⟨p, s, i, z, n, u, v⟩ := h'
  have a0 : aeval x (a none) ≠ 0 := fun q => n (w807418 _ e (ha _) q p z)
  obtain ⟨t, ht⟩ : ∃ t : τ → R, ∀ o, aeval x (a (some o)) = aeval x (a none) * t o := ⟨_, fun o => (mul_div_cancel₀ _ a0).symm⟩
  have up' : ∀ H : MvPolynomial σ K, (∀ p (t : τ → Ω), Z p → aeval p (a none) ≠ 0 → (∀ o, aeval p (a (some o)) = aeval p (a none) * t o) → aeval p H = 0) → aeval x H = 0 := fun H q =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (up (a none * H) fun p z => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => q p _ z n fun o => (mul_div_cancel₀ _ n).symm))))).resolve_left a0
  choose D H m c using w029846 ha
  have w085608 : aeval t (f i) ≠ 0 := fun q => mul_ne_zero (pow_ne_zero _ n) v ((c _ Ω p s u).symm.trans (w807418 _ _ (m _) ((c _ R x t ht).trans (by rw [q, mul_zero])) p z))
  have r : ∀ j, x j * aeval t (f i) = x i * aeval t (f j) := fun j => by
    have := up' (X j * H (f i) * a none ^ D (f j) - X i * H (f j) * a none ^ D (f i)) fun p t z n u => by
      simp only [map_sub, map_mul, map_pow, aeval_X, c _ Ω p t u]
      linear_combination aeval p (a none) ^ D (f i) * aeval p (a none) ^ D (f j) * (h p t z n u).2 j i
    simp only [map_sub, map_mul, map_pow, aeval_X, c _ R x t ht] at this
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (D (f i)) a0) (pow_ne_zero (D (f j)) a0)) (by linear_combination this)
  obtain ⟨l, w702372⟩ := Function.ne_iff.1 x0
  have i0 := left_ne_zero_of_mul ((r l).symm.trans_ne (mul_ne_zero w702372 w085608))
  refine ⟨t, top_le_iff.1 (top.ge.trans (adjoin_le_iff.2 ?_)), (mul_eq_zero.1 ((c χ R x t ht).symm.trans (up' _ fun p t z n u =>
    (c χ Ω p t u).trans (by rw [(h p t z n u).1, mul_zero])))).resolve_left (pow_ne_zero _ a0)⟩
  rintro _ ⟨j, j', rfl⟩
  have g : ∀ j, aeval t (f j) ∈ adjoin K (range t) := fun j => algebra_adjoin_le_adjoin K _ ((Algebra.adjoin_range_eq_range_aeval K t).ge ⟨_, rfl⟩)
  rw [← mul_div_mul_right _ _ w085608, r j, r j', mul_div_mul_left _ _ i0]
  exact div_mem (g j) (g j')
omit ha in
theorem w684590 (o : v119115) [IsAlgClosed Ω] {N c : ℕ} {J : Type} [Fintype J] {G : J → v288669 N K} (s : w802996 c G) (H : v288669 N K) :
    H ∈ v609327 (gen G) ↔ ∀ p, w300491 (w910061 (algebraMap K Ω) G) p → aeval p H = 0 := by
  have e : ∀ p, w662836 (gen G) (algebraMap K Ω) p ↔ w300491 (w910061 (algebraMap K Ω) G) p := fun p => ((o.gen N K J G).1 Ω _ p).1.trans
    (and_congr_right' (forall_congr' fun j => by rw [← eval_map]; rfl))
  exact ⟨fun m p q => (((o.sat N K _).2.2.2.1 Ω _ p).1.2 ((e p).2 q)).2 H m, fun h => o.radical N c K J G s H Ω _ fun p q => h p ((e p).1 q)⟩
omit ha in
theorem v952775 {q s r p A : ℕ} {B x : ℝ} {h : Fin p → ℝ} (l : p + r ≤ s) (b : 1 ≤ B) (u : ∀ a, h a ≤ B) (v : x ≤ q * (r + ∑ a, h a)) : x ≤ (A + q * s : ℕ) * B := by
  have w : ∑ a, h a ≤ p * B := by simpa using Finset.sum_le_card_nsmul Finset.univ h B fun a _ => u a
  have l' : (p + r : ℝ) ≤ s := by exact_mod_cast l
  have : (r + ∑ a, h a : ℝ) ≤ s * B := by nlinarith [r.cast_nonneg (α := ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this q.cast_nonneg, A.cast_nonneg (α := ℝ)]
omit ha in
theorem v879687 (c : w087046) {q : ℕ → ℕ} (h : Computable q) : Computable fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s := by
  have a : Computable fun s : ℕ => s + 2 := ((c id fun _ => 2).2 Computable.id (Computable.const 2)).1
  have b := ((c _ _).2 (Computable.const 2) ((c _ _).2 a ((c _ _).2 a a).2.2.1).2.1).2.1
  exact ((c _ _).2 ((c _ _).2 a ((c _ _).2 a b).2.2.1).2.1 ((c _ id).2 (h.comp Computable.succ) Computable.id).2.1).1
end w675311.C.w186441
