import P.M91589

noncomputable section

open Set

namespace w439130.w705092.v746865

open w439130.V.w052580
open w772194 (w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def w993968 (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def v812463 (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma w651129 {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ w993968 k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma w924413 {E F : ℕ} {u v : K} (hu : u ∈ w993968 k x E)
    (w573381 : v ∈ w993968 k x F) : u * v ∈ w993968 k x (E + F) := by
  have h := Submodule.mul_mem_mul hu w573381
  rw [w993968, w993968, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma w735827 (i : Fin m) (E : ℕ) : x i ^ E ∈ w993968 k x E := by
  simpa using w651129 (k := k) (x := x) (fun _ : Fin E => i)

private lemma w542294 : (1 : K) ∈ w993968 k x 0 := by
  simpa using w651129 (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma w081851 {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ w993968 k x e) (hle : e ≤ E) : x i ^ E * t ∈ w993968 k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := w924413 (w735827 (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma w050271 (Y : v827334 k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.w667821 b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ w993968 k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ w993968 k Y.x e from
    this.imp fun e he E hE => w081851 he hE
  rw [v827334.w667821] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact w735827 i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r w542294
  | add u v _ _ hu w573381 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', w681963⟩ := w573381
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (w081851 he (Nat.le_add_right _ _))
      (w081851 w681963 (Nat.le_add_left _ _))
  | mul u v _ _ hu w573381 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', w681963⟩ := w573381
    refine ⟨e + e', ?_⟩
    convert w924413 he w681963 using 1
    ring

private lemma w603308 (Y : v827334 k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (w573381 : v ∈ w993968 k Y.x E) : v / Y.x c ^ E ∈ Y.w667821 c := by
  induction w573381 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu w573381 => rw [add_div]; exact add_mem hu w573381
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma w187924 (A : Subalgebra k K) (s : K) : A ≤ v108557 A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma w389097 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ v108557 A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma w842337 (Y : v827334 k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (w795580 : ∀ j, Y.x (b j) ^ E * t j ∈ w993968 k Y.x E) (j : J) (w271128 : t j ≠ 0) :
    Algebra.adjoin k (range fun i => v812463 Y.x (E + 1) b t i / v812463 Y.x (E + 1) b t (Sum.inr j)) =
      v108557 (Y.w667821 (b j)) (t j) := by
  set σ := v812463 Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ w993968 k Y.x (E + 1), v / σ ∈ v108557 (Y.w667821 (b j)) (t j) := by
      intro v w573381
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (w187924 _ _ (w603308 Y (b j) w573381)) (w389097 _ _)
    rcases i with f | j'
    · exact key _ (w651129 _)
    · exact key _ (w081851 (w795580 j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => v812463 Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ w993968 k Y.x (E + 1), v / σ ∈ R := by
      intro v w573381
      induction w573381 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu w573381 => rw [add_div]; exact add_mem hu w573381
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have w003287 : Y.w667821 (b j) ≤ R := by
      rw [v827334.w667821, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ w924413 (w735827 (k := k) i 1) (w795580 j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), w271128]
        ring
      rwa [e] at h
    rw [v108557, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), w271128]
      have h := key _ (w735827 (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact w003287 hu

private lemma w223856 (O : ValuationSubring K) {u v : K} (w573381 : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ w573381]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma w294087 (Y : v827334 k K) (F : ∀ b, Finset (Y.w667821 b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.w667821 b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ v108557 (Y.w667821 b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have w003287 : Y.w667821 c ≤ O' := by
    rw [v827334.w667821, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.w667821 c →+* O :=
      { toFun := fun u => ⟨u, w003287 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.w667821 c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, w573381⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : v108557 (Y.w667821 c) t ≤ O' := by
    rw [v108557, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, w573381, inv_one]
    · exact w003287 hv'
  exact hle hu

private lemma w812367 {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem w669090 : w339065 := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.w667821 b | (s : K) ≠ 0 ∧ P (v108557 (Y.w667821 b) s)} = ⊤ := by
    intro b
    by_contra w713276
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ w713276
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F w174419 w776516 using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg w795580 using fun b (t : Y.w667821 b) => w050271 Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have w549245 : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := v812463 Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have w713276 : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (w174419 j.1 j.2.2).1
  have w502249 : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = v108557 (Y.w667821 j.1) j.2.1 :=
    fun j => w842337 Y _ _ (fun j => w795580 _ _ _ (w549245 _ _ j.2.2)) j (w713276 j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (w713276 j)
  obtain ⟨M', τ, hτ⟩ := w812367 (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have w925897 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, v812463, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.w501751]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, v812463, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := w294087 Y F w776516 O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, w925897]
    refine w223856 O (hσ _) (hsub _ ?_)
    rw [← w502249 ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, w925897]
    refine ⟨hσ _, ?_⟩
    have hr : w546738 k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [w546738]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, w502249]
    exact (w174419 _ ((Fintype.equivFin J).symm j).2.2).2

end w439130.w705092.v746865
