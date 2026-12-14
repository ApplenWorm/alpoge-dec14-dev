module
public import P.M45519
public import P.M13118
public import P.M69208
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w701293 {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    w854558 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (w721313 _).v121055 (w191211 c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem w713358 {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem v059528 {G : ℕ → ℕ} (hG : v074912.v834387 G) (hG' : w767388 G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, w854558 m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, w854558 (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra w592256
    have w627888 : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using w627888⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((w721313 _).v121055 (w721313 _)).mono (hG'.w188650 m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem w326537 (S : w192698) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have w603313 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, w341762⟩ := w671996.v682046 (K := gen u) w603313
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := w671996.w924966 (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    w671996.w787316 D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, w573381⟩ := w671996.w141057 D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [w573381]
    have h := hD ⟨u t', hF t'⟩
    rw [w341762] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [w573381]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem w268920 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem w705692 (S : w192698) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (w063846 : T₀ → Derivation S.E Ω₁ Ω₁) (w378312 : ∀ t t' : T₀, w063846 t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * w063846 t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := w671996.w715105 ((D - ∑ t : T₀, D (u t) • w063846 t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, w268920, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, w268920, sub_eq_zero]
    simp [w378312]

private theorem w484147 (S : w192698) {g : ℕ} {θ : S.k} (hc : ∀ a b l, v686540 g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (w695476 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (w055364 : κ)
    (w515204 : u w055364 = algebraMap S.k Ω₁ θ) {p : ℕ} (w074603 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, v992012 (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (w074603 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq w221290 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl w055364) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (w074603 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, v992012 (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (w074603 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := v992012.v078602 Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (w721313 _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (w721313 _).mul this
    have := v992012.v078602 Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← w221290 a o l, w607049.w294349 θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, w515204])]
    rfl

theorem w002130 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, w854558 m y (u j)) (w055364 : κ) (w515204 : u w055364 = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (w074603 : Fin p → Fin S.ω.g → κ)
    (w096054 : ∀ b a, u (w074603 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (w300491 : Fin n → S.G.v294081 Ω₁) (w238639 : Fin n → Fin (S.r + 1) → κ)
    (w462405 : ∀ i, (w300491 i).v753664 fun l => u (w238639 i l)) (ho : ∀ i, S.ω.w402805 o fun l => u (w238639 i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (w297300 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a)) ∧
      (∀ t t', e t (w297300 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a), v = ∑ t, v (w297300 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, v992012 (G^[20] m) A ∧ v992012 (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, w890316, w531083, -, w362630, -, -, w188932, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, w240261⟩ := v059528 w531083 hG u hy hcard hsize
  choose w063846 w378312 w261159 using w326537 S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : w198150 := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.w911943 D (w300491 ib.1) a
  have w023342 : ∀ D ib, vec D ib = ∑ a, u (w074603 ib.2 a) *
      ∑ l, aeval (fun l => u (w238639 ib.1 l)) (S.ω.c a o l) * D (u (w238639 ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w444178.w839857.w716056 S (w462405 ib.1) (ho ib.1) D a, Algebra.smul_def, w096054]
    rfl
  have w895817 : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (w063846 t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, w023342]
    simp only [Pi.smul_apply, smul_eq_mul, w023342]
    calc ∑ a, u (w074603 ib.2 a) * ∑ l, aeval (fun l => u (w238639 ib.1 l)) (S.ω.c a o l) * D (u (w238639 ib.1 l))
        = ∑ a, u (w074603 ib.2 a) * ∑ l, aeval (fun l => u (w238639 ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * w063846 t (u (w238639 ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [w705692 S u halg w063846 w378312 D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w477261 : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (w063846 t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨w063846 t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [w895817 D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have w450802 : ∀ j, w854558 (G (G m)) B.y (u j) := fun j => (w240261 j).mono (hG.v269580 _).le
  have w929962 : ∀ (t : T₀) j, w854558 (G (G m)) B.y (w063846 t (u j)) := by
    intro t j
    refine w188932 B (G m) ((w063846 t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.w016201 1 m), hT₀.trans (hG.w016201 1 m),
      fun s => ?_⟩ (w240261 j)
    have h2 : 2 ≤ G m := (hG.w188650 m).trans' (by omega)
    change w854558 (G m) B.y (w063846 t (u s))
    rw [w378312]
    split_ifs
    · exact (by simpa using w701293 B.y 1 (by norm_num) : w854558 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using w701293 B.y 0 (by norm_num) : w854558 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (w063846 t) ib ∈ gen u ∧ w854558 (G^[3] m) B.y (vec (w063846 t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := w484147 S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u w055364 w515204 w074603 o
      (w238639 ib.1) ib.2
    have hx : vec (w063846 t) ib = aeval (Sum.elim u fun j => w063846 t (u j)) P := (w023342 (w063846 t) ib).trans (hPe fun j => w063846 t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ w713358 _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact w261159 t _ (hmem j)
    · have hPb : v992012 (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.v269580 _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (w890316 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => w063846 t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, w002415 _, by simp, by simp⟩
      rcases i with j | j
      · exact w450802 j
      · exact w929962 t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (w063846 t) (e' k)
  obtain ⟨q, e, σ, he, hδ, w217862⟩ := w671996.w131125 (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, w162504⟩ := w444178.w970359 hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.w016201 3 m)) (fun t k => hW t (e' k)) e σ he hδ w217862
  let w418122 : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let w049370 : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have w292027 : (Submodule.span Ω₁ (Set.range W)).map w418122 = Submodule.span Ω₁ (Set.range vec) := by
    rw [w477261, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [w418122, W, LinearMap.funLeft_apply]
  have w907530 : (Submodule.span Ω₁ (Set.range vec)).map w049370 = Submodule.span Ω₁ (Set.range W) := by
    rw [w477261, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => w418122 (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v w573381 => ?_, fun s ib => ?_⟩
  · rw [← w292027]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [w418122, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : w049370 v ∈ Submodule.span Ω₁ (Set.range W) := w907530 ▸ Submodule.mem_map_of_mem w573381
    funext ib
    have := congrFun (w217862 _ hv') (e'.symm ib)
    simpa [w049370, w418122, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := w162504 s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := w362630 B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.w016201 _ m), (Nat.le_of_add_right_le hcard).trans (hG.w016201 _ m),
        fun j => (w240261 j).mono (hG.w324033 (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.w324033 (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end w387988.w430892.w642734
