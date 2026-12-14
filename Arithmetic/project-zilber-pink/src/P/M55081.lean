module
public import P.M16479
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

private theorem w772336 {M : ℕ} {F : w034115 g} (hF : F ∈ w544918 g M) :
    ∃ D, F ∈ w917078 g M D := by
  rw [w544918] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact w602874 hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (w200162 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (w800542 (Nat.le_add_right A B) hA) (w800542 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, w193302 hA hB⟩

private theorem w546874 {m : ℕ} (k : ℕ) {x : Fin m → w034115 g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem w570091 {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → w034115 g) (hxR : ∀ i, x i ∈ w544918 g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => w772336 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → w034115 g := fun f => ∏ i, x i ^ (f i : ℕ)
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
  have w660189 := w546874 k hx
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

private theorem w841679.w001952 {M : ℕ} (N : w841679 g M) (i : w594081 g) :
    N.v489398 i ∈ w544918 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (w343485 M a)) _

theorem w841679.w579621 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (N : w841679 g M) (F : w034115 g), F ∈ w544918 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := w158116 hL
  by_contra w261015
  have hind : AlgebraicIndependent ℂ (fun o : Option (w594081 g) => o.elim F N.v489398) :=
    AlgebraicIndependent.option_iff.2 ⟨N.w188392, w261015⟩
  have hcard : Fintype.card (Option (w594081 g)) = Fintype.card (w574215 g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine w570091 hC (fun i => (e i).elim F N.v489398) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.w001952 j

theorem w841679.w894207 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : w841679 g M) (F : w034115 g), F ∈ w544918 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w841679.w579621 (w140021 M hM w646646 h4)⟩

end w439130.w611278
