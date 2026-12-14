module

public import P.M62703

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

namespace w921410

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {g : ℕ}

private lemma w257158 (a b : Fin g → Ω) (e : Fin g → ℕ) (s : Finset (Fin g)) :
    (∏ i ∈ s, (C (a i) + C (b i) * X) ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, (C (a i) + C (b i) * X) ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, b i ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have h1 : (C (a j) + C (b j) * X).natDegree ≤ 1 := by compute_degree
    have hp : ((C (a j) + C (b j) * X) ^ e j).natDegree ≤ e j := by
      simpa using natDegree_pow_le_of_le (e j) h1
    refine ⟨natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    have := coeff_pow_of_natDegree_le (m := e j) h1
    rw [mul_one] at this
    rw [this]
    simp

private lemma w940532 {H : MvPolynomial (Fin g) k} {n : ℕ} (hH : H.IsHomogeneous n)
    (a b : Fin g → Ω) :
    (MvPolynomial.aeval (fun i => C (a i) + C (b i) * X) H : Polynomial Ω).natDegree ≤ n ∧
      (MvPolynomial.aeval (fun i => C (a i) + C (b i) * X) H : Polynomial Ω).coeff n = MvPolynomial.aeval b H := by
  have hd : ∀ d ∈ H.support, ∑ i, d i = n := fun d hd => by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hH (MvPolynomial.mem_support_iff.mp hd)
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.algebraMap_apply]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun d hd' => (natDegree_C_mul_le _ _).trans ?_
    exact (w257158 a b (fun i => d i) Finset.univ).1.trans (hd d hd').le
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun d hd' => ?_
    rw [coeff_C_mul, ← hd d hd', (w257158 a b (fun i => d i) Finset.univ).2]

private lemma w081113 (H : MvPolynomial (Fin g) k) (a b : Fin g → Ω) (t : Ω) :
    (MvPolynomial.aeval (fun i => C (a i) + C (b i) * X) H : Polynomial Ω).eval t =
      MvPolynomial.aeval (fun i => a i + b i * t) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma w288198 (v : Fin g → k) (H : MvPolynomial (Fin g) k) (y : Fin g → Ω) :
    (w630355 v H).map ((MvPolynomial.aeval y : MvPolynomial (Fin g) k →ₐ[k] Ω) : MvPolynomial (Fin g) k →+* Ω) =
      MvPolynomial.aeval (fun i => C (y i) + C (algebraMap k Ω (v i)) * X) H := by
  unfold w630355
  induction H using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, hp, map_mul]; simp

private lemma w887251 [IsAlgClosed Ω] {f h : Polynomial Ω} {n : ℕ} (hf : f.natDegree ≤ n)
    (w044520 : f.coeff n ≠ 0) (hh : h.natDegree ≤ n) :
    resultant f h n n = 0 ↔ ∃ t ∈ f.roots, h.eval t = 0 := by
  have w795580 : f.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hf w044520
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at w044520
  have hres := resultant_eq_prod_eval f h n hh (IsAlgClosed.splits f)
  rw [w795580] at hres
  rw [hres, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp [leadingCoeff_ne_zero.mpr w029106]

private lemma w289098 {W : Submodule k (Fin g → k)} {v : Fin g → k} {y : Fin g → Ω}
    (hy : y ∈ w658306 Ω (W ⊔ Submodule.span k {v})) :
    ∃ w ∈ w658306 Ω W, ∃ s : Ω, y = w + s • fun i => algebraMap k Ω (v i) := by
  have hle : w658306 Ω (W ⊔ Submodule.span k {v}) ≤
      w658306 Ω W ⊔ Submodule.span Ω {fun i => algebraMap k Ω (v i)} := by
    rw [w658306, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine Submodule.mem_sup.mpr ⟨fun i => algebraMap k Ω (a i), Submodule.subset_span ⟨a, ha, rfl⟩,
      algebraMap k Ω c • fun i => algebraMap k Ω (v i),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    simp [Algebra.smul_def]
  obtain ⟨w, hw, b, hb, e⟩ := Submodule.mem_sup.mp (hle hy)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨w, hw, s, e.symm⟩

private lemma w965177 {W W' : Submodule k (Fin g → k)} (h : W ≤ W') : w658306 Ω W ≤ w658306 Ω W' :=
  Submodule.span_mono (Set.image_mono h)

private lemma w009585 {W : Submodule k (Fin g → k)} {w : Fin g → k} (h : w ∈ W) :
    (fun i => algebraMap k Ω (w i)) ∈ w658306 Ω W :=
  Submodule.subset_span ⟨w, h, rfl⟩

end w921410

open w921410 in
theorem w532788 : w921410 := by
  intro k Ω _ _ _ _ _ g n l H W v i₁ hH w512847 w573381 y
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hv' : MvPolynomial.aeval (fun i => algebraMap k Ω (v i)) (H i₁) ≠ 0 := by
    rw [show (fun i => algebraMap k Ω (v i)) = algebraMap k Ω ∘ v from rfl, MvPolynomial.aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).mpr w573381
  have hG : ∀ κ : Fin (n * l),
      (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hH j).C_mul _
  have w270392 : ∀ (κ : Fin (n * l)) (z : Fin g → Ω),
      MvPolynomial.aeval z (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j) =
        ∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : Ω) ^ ((j : ℕ) + 1) * MvPolynomial.aeval z (H j) := by
    intro κ z
    simp [map_sum, Algebra.smul_def]
  obtain ⟨hf1, hf2⟩ := w940532 (hH i₁) y (fun i => algebraMap k Ω (v i))
  set f : Polynomial Ω := MvPolynomial.aeval (fun i => C (y i) + C (algebraMap k Ω (v i)) * X) (H i₁) with w388461
  have w044520 : f.coeff n ≠ 0 := by rw [hf2]; exact hv'
  have w029106 : f ≠ 0 := by
    rintro h
    rw [h, coeff_zero] at w044520
    exact w044520 rfl
  have key : ∀ G : MvPolynomial (Fin g) k, G.IsHomogeneous n →
      (MvPolynomial.aeval y (w056944 n v (H i₁) G) = 0 ↔
        ∃ t ∈ f.roots, MvPolynomial.aeval (fun i => y i + algebraMap k Ω (v i) * t) G = 0) := by
    intro G w875819
    have e : MvPolynomial.aeval y (w056944 n v (H i₁) G) =
        resultant f (MvPolynomial.aeval (fun i => C (y i) + C (algebraMap k Ω (v i)) * X) G) n n := by
      rw [w388461, ← w288198, ← w288198, resultant_map_map]
      rfl
    rw [e, w887251 hf1 w044520 (w940532 w875819 _ _).1]
    simp only [w081113]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h0 : MvPolynomial.aeval (fun _ => (0 : Ω)) (H i₁) = 0 := (w512847 0).2 (Submodule.zero_mem _) i₁
    obtain ⟨h1, h2⟩ := w940532 (hH i₁) (fun _ => (0 : Ω)) (fun i => algebraMap k Ω (v i))
    have := congrArg (eval 0) (eq_C_of_natDegree_le_zero h1)
    rw [eval_C, h2, w081113] at this
    simp only [mul_zero, add_zero] at this
    exact hv' (this.symm.trans h0)
  have hl : 0 < l := i₁.pos
  constructor
  · intro h0
    have hκ : ∀ κ : Fin (n * l), ∃ t ∈ f.roots, MvPolynomial.aeval (fun i => y i + algebraMap k Ω (v i) * t)
        (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j) = 0 :=
      fun κ => (key _ (hG κ)).1 (h0 κ)
    choose T w906218 hT using hκ
    classical
    have w931758 : f.roots.toFinset.card ≤ n :=
      (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hf1)
    obtain ⟨T₀, -, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := Finset.univ) (t := f.roots.toFinset) (f := T) (n := l)
      (fun κ _ => Multiset.mem_toFinset.mpr (w906218 κ))
      ⟨_, Multiset.mem_toFinset.mpr (w906218 ⟨0, Nat.mul_pos hn hl⟩)⟩
      (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right l w931758)
    set S := Finset.univ.filter fun κ => T κ = T₀
    set c : Fin l → Ω := fun j => MvPolynomial.aeval (fun i => y i + algebraMap k Ω (v i) * T₀) (H j)
    have hp : (∑ j : Fin l, C (c j) * X ^ ((j : ℕ) + 1) : Polynomial Ω) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (insert 0 (S.image fun κ : Fin (n * l) => (((κ : ℕ) + 1 : ℕ) : Ω)))
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_image] at hx
        rcases hx with rfl | ⟨κ, w739943, rfl⟩
        · rw [eval_finsetSum]
          simp
        · have w957993 := hT κ
          rw [(Finset.mem_filter.mp w739943).2, w270392] at w957993
          rw [eval_finsetSum, ← w957993]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
      · have w795580 : (∑ j : Fin l, C (c j) * X ^ ((j : ℕ) + 1) : Polynomial Ω).natDegree ≤ l :=
          natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans j.isLt
        have hnot : (0 : Ω) ∉ S.image fun κ : Fin (n * l) => (((κ : ℕ) + 1 : ℕ) : Ω) := by
          rw [Finset.mem_image]
          rintro ⟨κ, -, hκ⟩
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hκ
        have hinj : Function.Injective fun κ : Fin (n * l) => (((κ : ℕ) + 1 : ℕ) : Ω) := by
          intro a b hab
          exact Fin.ext (Nat.succ_injective (Nat.cast_injective hab))
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj]
        omega
    have w579418 : ∀ j, c j = 0 := by
      intro j
      have := congrArg (fun q => q.coeff ((j : ℕ) + 1)) hp
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, eq_comm] using this
    have hmem := (w512847 _).1 w579418
    have hy : y = (fun i => y i + algebraMap k Ω (v i) * T₀) - T₀ • fun i => algebraMap k Ω (v i) := by
      funext i
      simp [mul_comm]
    rw [hy]
    exact Submodule.sub_mem _ (w965177 le_sup_left hmem)
      (Submodule.smul_mem _ _ (w009585 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))))
  · intro hy κ
    obtain ⟨w, hw, s, w336925⟩ := w289098 hy
    have hz : (fun i => y i + algebraMap k Ω (v i) * -s) = w := by
      funext i
      rw [w336925]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hwz := (w512847 w).2 hw
    unfold w373309
    rw [key _ (hG κ)]
    refine ⟨-s, ?_, ?_⟩
    · rw [mem_roots w029106, IsRoot.def, w388461, w081113, hz]
      exact hwz i₁
    · rw [hz, w270392]
      simp [hwz]

end w439130.w843312
