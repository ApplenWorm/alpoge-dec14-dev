module
public import P.M80421
public import P.M31816
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private def w917078 (g M N : ℕ) : Submodule ℂ (w034115 g) :=
  Submodule.span ℂ {F | F ∈ w666587 g M ∧ ∃ e < N, w912376 e F}

private theorem w800542 {M A B : ℕ} (h : A ≤ B) : w917078 g M A ≤ w917078 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem w112281 {M N e : ℕ} {F : w034115 g} (hF : F ∈ w666587 g M)
    (hd : w912376 e F) (he : e < N) : F ∈ w917078 g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem w109344 (g M : ℕ) : w917078 g M 0 = ⊥ := by
  rw [w917078, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem w715457 (g M N : ℕ) : w917078 g M (N + 1) = w917078 g M N ⊔ w104117 g M N := by
  rw [w917078, w917078, w104117, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem w212024 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (w917078 g M N) ∧ Module.finrank ℂ (w917078 g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [w109344]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨w539228, hle'⟩ := hC N
    rw [w715457]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (w917078 g M N) + Module.finrank ℂ (w104117 g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem w193302 {M A B : ℕ} {F G : w034115 g} (hF : F ∈ w917078 g M A)
    (hG : G ∈ w917078 g M B) : F * G ∈ w917078 g M (A + B) := by
  have h : w917078 g M A * w917078 g M B ≤ w917078 g M (A + B) := by
    rw [w917078, w917078, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', w681963, hd'⟩, rfl⟩
    exact w112281 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem w200162 (g M : ℕ) : (1 : w034115 g) ∈ w917078 g M 1 :=
  w112281 (one_mem _) (by simpa using w817499 (g := g) 1) Nat.zero_lt_one

private theorem w541379 {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → w034115 g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ w917078 g M (A i)) : ∏ i ∈ s, F i ∈ w917078 g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w200162 g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact w193302 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w871681 {M D : ℕ} {F : w034115 g} (hF : F ∈ w917078 g M D) (a : ℕ) :
    F ^ a ∈ w917078 g M (D * a + 1) := by
  induction a with
  | zero => simpa using w200162 g M
  | succ a ih =>
    rw [pow_succ]
    have h := w193302 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem w602874 {M : ℕ} {F : w034115 g} (hF : F ∈ w666587 g M) :
    ∃ D, F ∈ w917078 g M D := by
  obtain ⟨D, G, hG, rfl⟩ := w047631 g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => w112281 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem w837627 {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {w794249 M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (w794249 M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [w794249]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem w546874 {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → w034115 g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {w794249 M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {w794249 M}
  have := w837627 hM
  let φ : K →+* w034115 g := (algebraMap ℂ (w034115 g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* w034115 g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] w034115 g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem w570091 {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → w034115 g) (hxR : ∀ i, x i ∈ w666587 g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => w602874 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → w034115 g := fun f => ∏ i, x i ^ (f i : ℕ)
  have w910205 : ∀ f, v f ∈ w666587 g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
  have w974297 : ∀ f, v f ∈ w917078 g M N := by
    intro f
    have w793388 : ∀ i, x i ∈ w917078 g M D' := fun i =>
      w800542 (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := w541379 Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => w871681 (w793388 i) _)
    refine w800542 ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 := 
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hK := w546874 hM k hx
  have w660189 := w502087 (g := g) hM _ v w910205 hK
  obtain ⟨hfin, hle⟩ := w212024 hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, w974297 f⟩ : w917078 g M N)) :=
    LinearIndependent.of_comp (w917078 g M N).subtype w660189
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have w631487 : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

theorem w914698 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    w555918 g M := by
  obtain ⟨C, hC⟩ := w158116 hL
  unfold w555918 Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (w574215 g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : w666587 g M) : w034115 g)) :=
    (s.2.comp e e.injective).map' (f := (w666587 g M).val) Subtype.val_injective
  exact w570091 hL.v585129 hC _ (fun i => (e i : w666587 g M).2) hx

theorem w756713 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    w555918 g M := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w914698 (w140021 M hM w646646 h4)⟩

end w439130.w611278
