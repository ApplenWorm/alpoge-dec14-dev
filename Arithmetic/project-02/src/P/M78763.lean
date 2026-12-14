module
public import P.M55377
public import P.M35996
public import P.M74021
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v126221
open w351061 NumberField MvPolynomial w439130.V.w618655
open Fintype (card)

namespace w195886

theorem w936188 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    (D : Derivation R A A) (v : σ → A) (P : MvPolynomial σ R) :
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ R)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := R) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

theorem w232889 {R ι σ : Type} [CommRing R] [Algebra R ℚ] [Fintype ι] [Fintype σ]
    (φ : σ → MvPolynomial ι ℚ) (P : MvPolynomial σ R) (x v : ι → ℚ) :
    ∑ l, v l * aeval x (pderiv l (aeval φ P)) =
      ∑ o, aeval x (aeval φ (pderiv o P)) * ∑ l, v l * aeval x (pderiv l (φ o)) := by
  have h : ∀ l, pderiv l (aeval φ P) = ∑ o, aeval φ (pderiv o P) * pderiv l (φ o) := fun l =>
    w936188 ((pderiv l : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).restrictScalars R) φ P
  simp_rw [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun l _ => by ring

theorem w932281 {ι : Type} [Fintype ι] [DecidableEq ι] (x v : ι → ℚ) (i : ι) :
    ∑ l, v l * aeval x (pderiv l (X i : MvPolynomial ι ℚ)) = v i := by
  rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne (Ne.symm h)]; simp) (by simp)]
  simp

theorem w559362 {σ F : Type} [Field F] [CharZero F] {p : MvPolynomial σ F}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff σ p).mpr fun m hm i => ?_)
  by_contra hi
  have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h i, h0, h1] at this
  have hpos : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero (mem_support_iff.mp hm) hpos this.symm

theorem w861601 {σ F : Type} [Field F] {i : σ} {p : MvPolynomial σ F} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem w034472 {ι F : Type} [Field F] [CharZero F] (p : ι → F) :
    ∀ (n : ℕ) (H : MvPolynomial ι F), H.totalDegree ≤ n → H ≠ 0 → eval p H = 0 →
      ∃ ℓ : List ι, ℓ.length ≤ n ∧ eval p (ℓ.foldr (fun i P => pderiv i P) H) = 0 ∧
        ∃ j, eval p (pderiv j (ℓ.foldr (fun i P => pderiv i P) H)) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hd hH hp
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hc, eval_C] at hp
    exact absurd (by rw [hc, hp, map_zero]) hH
  | succ n ih =>
    intro H hd hH hp
    by_cases hj : ∃ j, eval p (pderiv j H) ≠ 0
    · exact ⟨[], by simp, by simpa using hp, by simpa using hj⟩
    push Not at hj
    obtain ⟨j, hj'⟩ : ∃ j, pderiv j H ≠ 0 := by
      by_contra hc
      push Not at hc
      have hC := w559362 hc
      rw [hC, eval_C] at hp
      exact hH (by rw [hC, hp, map_zero])
    obtain ⟨ℓ, hl, h0, k, hk⟩ := ih (pderiv j H) (by have := w861601 hj'; omega) hj' (hj j)
    refine ⟨ℓ ++ [j], by simp; omega, ?_, k, ?_⟩
    · simpa [List.foldr_append] using h0
    · simpa [List.foldr_append] using hk

variable {K F : Type} [Field K] [Field F]

theorem v013988 (z : v294081 K F) (a : z.A) : z.val a = z.φ a := by
  simp [v294081.val]

theorem w958761 (z : v294081 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  let w' : σ → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w P = ((aeval w' P : z.A) : K) :=
    (MvPolynomial.comp_aeval_apply w' (z.A.subtype.toIntAlgHom) P).symm
  refine ⟨h1 ▸ (aeval w' P).2, ?_⟩
  rw [h1, v013988]
  have h2 := MvPolynomial.comp_aeval_apply w' (z.φ.toIntAlgHom) P
  simp only [RingHom.toIntAlgHom_apply] at h2
  have h3 : (fun i => z.φ (w' i)) = z.val ∘ w := funext fun i => (v013988 z (w' i)).symm
  rw [h2, h3]

theorem w629212 (z : v294081 K F) {σ : Type} [Fintype σ] (a b : σ → K) (ha : ∀ o, a o ∈ z.A)
    (hb : ∀ o, b o ∈ z.A) : z.val (∑ o, a o * b o) = ∑ o, z.val (a o) * z.val (b o) := by
  have : ∑ o, a o * b o = ((∑ o, (⟨a o, ha o⟩ : z.A) * ⟨b o, hb o⟩ : z.A) : K) := by simp
  rw [this, v013988, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_mul, ← v013988, ← v013988]

theorem v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [show (1 : K) = ((1 : z.A) : K) from rfl, v013988, map_one]

theorem v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [show (0 : K) = ((0 : z.A) : K) from rfl, v013988, map_zero]

theorem w722807 (z : v294081 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [h1, v013988, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
  exact (v013988 z _).symm


theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w158926 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem w638273 {σ τ F : Type} [Field F] [NumberField F] {e : ℕ} {R : ℝ} (f : σ → τ)
    (hf : Function.Injective f) (v : τ → F) (h : w739731 e R (v ∘ f)) : w739731 e R v := by
  classical
  obtain ⟨H, hH, hd, hc, w000881⟩ := h
  have hR : 0 ≤ R := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hH)
    exact (w552000 _).trans (hc α)
  refine ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    (totalDegree_rename_le f H).trans hd, fun m => ?_, by rw [eval_rename]; exact w000881⟩
  by_cases hm : ∃ α, Finsupp.mapDomain f α = m
  · obtain ⟨α, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hc α
  · push Not at hm
    rw [coeff_rename_eq_zero f H m fun α hα => absurd hα (hm α), w158926]
    exact hR

theorem w968506 {τ A : Type} [CommRing A] {y : τ → A} {x : A} {a b : ℕ} (hx : w854558 a y x)
    (hab : a ≤ b) : w854558 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w450958.w586498 hab hb, he⟩

theorem w828935 {τ A : Type} [CommRing A] (y : τ → A) (n : ℤ) (hn : n.natAbs ≤ 2) :
    w854558 2 y (n : A) := by
  refine ⟨X none - C n, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => n + 1) h
    simp at this
  · rw [sub_eq_add_neg]
    exact w450958.w996726 (w450958.w721313 none)
      (w450958.w480969 (w450958.w191211 (by simpa using hn)))

theorem w385598 {τ A : Type} [CommRing A] (y : τ → A) (i : τ) : w854558 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact w450958.w996726 (w450958.w721313 none)
      (w450958.w480969 (w450958.w721313 (some i)))

theorem w677499 (w241891 : w850248.w248227) (w838849 : w564828.v786994.w306177)
    (X : v386368) {b : ℕ} (t : Fin b → X.K) (ht : AlgebraicIndependent X.κ t) :
    LinearIndependent X.K (fun k l => X.D l (t k)) := by
  classical
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
  obtain ⟨D', hD'⟩ := w241891 X.K X.κ S Subtype.val hB
  have w354342 := w838849 X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hinj := ht.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hl : ∀ l, ∑ k', a k' * X.D l (t k') = 0 := fun l => by
    simpa using congrFun ha l
  set E := D' ⟨t k, hS ⟨k, rfl⟩⟩
  have hE : ∀ k', E (t k') = ∑ j, E (X.T j) * X.D j (t k') := fun k' => by
    conv_lhs => rw [w354342 E fun x hx => hD'.1 _ x hx]
    simp
  have hδ : ∀ k', E (t k') = if k = k' then 1 else 0 := fun k' => by
    have := hD'.2 ⟨t k, hS ⟨k, rfl⟩⟩ ⟨t k', hS ⟨k', rfl⟩⟩
    simp only at this
    rw [this]
    congr 1
    exact propext ⟨fun h => hinj (Subtype.ext_iff.1 h), fun h => by rw [h]⟩
  calc a k = ∑ k', a k' * E (t k') := by simp [hδ]
    _ = ∑ j, E (X.T j) * ∑ k', a k' * X.D j (t k') := by
        simp_rw [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hl]

theorem w552734 {K : Type} [Field K] {s b : ℕ} (c : Fin b → Fin s → K) (hc : LinearIndependent K c) :
    ∃ e : Fin b → Fin s, (Matrix.of fun a k => c k (e a)).det ≠ 0 := by
  classical
  let N : Matrix (Fin s) (Fin b) K := Matrix.of fun l k => c k l
  have hrank : N.transpose.rank = b := by
    have hT : N.transpose.row = c := by ext k l; rfl
    rw [Matrix.rank_eq_finrank_span_row, hT, finrank_span_eq_card hc]
    simp
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have htop : Submodule.span K (Set.range N.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' K N.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [w477261, htop])
  have hcard : Fintype.card κ = b := by
    rw [← Module.finrank_eq_card_basis B]
    simp
  let e' : Fin b ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e', fun h0 => ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i k => c k ((a ∘ e') i)).row :=
    (hli.comp e' e'.injective)
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit).1 hrows) |>.ne_zero h0

theorem w263015 {s b : ℕ} (V : Fin s → Fin b → ℚ) (e : Fin b → Fin s)
    (he : (Matrix.of fun a k => V (e a) k).det ≠ 0) (h : Fin b → ℚ) (hh : h ≠ 0) :
    ∃ l, ∑ k, h k * V l k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hh
  refine Matrix.eq_zero_of_mulVec_eq_zero he (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hc (e a)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem w922060 {σ ι : Type} (φ : σ → MvPolynomial ι ℚ) (x : ι → ℚ) (Q : MvPolynomial σ ℤ) :
    aeval x (aeval φ Q) = aeval (fun o => aeval x (φ o)) Q :=
  MvPolynomial.comp_aeval_apply φ ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ) Q

theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {v : σ → F}
    (h : w739731 e R v) (he : e ≤ e') (hR : R ≤ R') : w739731 e' R' v := by
  obtain ⟨H, hH, hd, hc, w000881⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, w000881⟩

end w195886

open w195886 in
theorem w589957 : w195886 := by
  intro w241891 w838849 G G' hL w712974 w497603 w553300 X g b t r J w743911 hti hsize hrel
  classical
  have hG : w767388 G := hL.1
  obtain ⟨w406222, w795275, w214884, w319278⟩ := w743911
  obtain ⟨_, w890316, _, _, _, _, w875132, w065240, _⟩ := w712974
  set L := G^[3] g with w842274
  have w977443 : g ≤ L := hG.w016201 3 g
  have w932139 : G L ≤ G' g := hL.le (i := 4) (Function.iterate_succ_apply' G 3 g).symm.le (by norm_num)
  have w513829 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans w214884.1
  have w464540 : (G L : ℝ) ≤ G' g := by exact_mod_cast w932139
  have w824120 : X.w131981 L (G L) J := by
    refine ⟨⟨w406222.indep, w406222.base, w406222.top, w406222.card_le.trans w977443,
      ⟨fun j => w968506 (w406222.size.1 j) w977443, fun l => w968506 (w406222.size.2.1 l) w977443,
        fun i => w968506 (w406222.size.2.2 i) w977443⟩⟩,
      ⟨fun l => (w795275.1 l).trans ?_, fun i => (w795275.2 i).trans ?_⟩,
      ⟨w464540.trans w214884.1, fun k => (mul_le_mul_of_nonneg_right w464540 (w552000 _)).trans (w214884.2 k)⟩,
      fun f hf => w319278 f (w968506 hf w932139)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w977443) w513829
  have hmem : ∀ f, w854558 L X.y f → f ∈ X.z.A := fun f hf => w824120.2.2.2 f (w968506 hf (hG.v269580 L).le)
  have w713276 : ∀ f, w854558 L X.y f → f ≠ 0 → X.z.val f ≠ 0 := fun f hf h0 => ((w497603 X L J).2 w824120 f hf).1 h0
  let E : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, w406222.indep⟩
  have hcard := w406222.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have w048693 : g + 2 ≤ G g := hG.w188650 g
  have w595899 : 2 * G g ≤ G^[2] g := by
    have := hG.v707039 (i := 1) (b := g) (x := G g) (y := G g) le_rfl le_rfl
    rw [two_mul]; exact this
  have w058356 : ∀ l a, X.D l (X.c (X.j a)) = 0 := fun l a => X.vertical l _ (by
    rw [w406222.base]; exact IntermediateField.subset_adjoin _ _ ⟨X.j a, rfl⟩)
  have w977455 : ∀ l, E.w889322 (g + 2) (fun i => X.D l (E.y i)) := fun l => by
    refine ⟨by simp [E]; omega, by simp [E]; omega, fun i => ?_⟩
    rcases i with a | i
    · change w854558 (g + 2) X.y (X.D l (X.c (X.j a)))
      rw [w058356]
      exact w968506 (by simpa using w828935 X.y 0 (by norm_num)) (by omega)
    · change w854558 (g + 2) X.y (X.D l (X.T i))
      rw [X.dual]
      split_ifs
      · exact w968506 (by simpa using w828935 X.y 1 (by norm_num)) (by omega)
      · exact w968506 (by simpa using w828935 X.y 0 (by norm_num)) (by omega)
  have w378312 : ∀ l k, w854558 (G (g + 2)) X.y (X.D l (t k)) := fun l k =>
    w065240 E (g + 2) (X.D l) (t k) (w977455 l) (w968506 (hsize k) (by omega))
  have w966199 : ∀ l k, w854558 L X.y (X.D l (t k)) := fun l k =>
    w968506 (w378312 l k) (hG.up (hG.v073861 (i := 1) w048693) (by norm_num))
  have hli := w677499 w241891 w838849 X.tov386368 t hti
  have hbs : b ≤ X.s := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e, he⟩ := w552734 _ hli
  let w737117 : Fin X.s → Fin b → ℚ := fun l k => X.z.val (X.D l (t k))
  have hV : (Matrix.of fun a k => w737117 (e a) k).det ≠ 0 := by
    have w240261 : w854558 (G (G (g + 2))) X.y (Matrix.of fun a k => X.D (e a) (t k)).det :=
      (w890316 E (G (g + 2)) (Fin b)).2 _ (by simp; have := hG.v269580 (g + 2); omega) fun a k => w378312 _ _
    have := w713276 _ (w968506 w240261 (hG.v073861 (i := 2) (hG.v073861 (i := 1) w048693))) he
    rw [w722807 X.z (Matrix.of fun a k => X.D (e a) (t k)) fun a k => hmem _ (w966199 _ _)] at this
    simpa [w737117] using this
  let x : Fin b ⊕ Fin X.s → ℚ := Sum.elim (fun k => X.z.val (t k)) (fun i => X.z.val (X.T i))
  let w591434 : Finset (Fin b ⊕ Fin X.s) := Finset.univ.map Function.Embedding.inl
  let eT : Fin b → w591434 := fun k => ⟨Sum.inl k, by simp [w591434]⟩
  have w251178 : Function.Bijective eT := by
    refine ⟨fun k k' h => by simpa [eT] using h, fun u => ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 u.2
    exact ⟨k, Subtype.ext hk⟩
  have hTcard : w591434.card ≤ g := by simp [w591434]; omega
  obtain ⟨H₀, w004413, w795580, w639332, w000881⟩ := w638273 eT w251178.1 (fun u : w591434 => x u) hrel
  obtain ⟨ℓ, hℓ, h0, w271445, hj0⟩ := w034472 (fun u : w591434 => x u) g H₀ w795580 w004413 w000881
  set Q := ℓ.foldr (fun i P => pderiv i P) H₀ with hQ
  have w619250 : (fun k => eval (fun u : w591434 => x u) (pderiv (eT k) Q)) ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := w251178.2 w271445
    exact hj0 (by rw [← hk]; exact congrFun hz k)
  obtain ⟨l, hl⟩ := w263015 w737117 e hV _ w619250
  choose P hPb hP0 hP1 using fun k => w875132 E g (t k) (hsize k)
  let w641847 : Fin b → Option (Fin X.m ⊕ Fin X.s) → X.K := fun k o => o.elim (t k) X.y
  have hyA : ∀ k o, w641847 k o ∈ X.z.A := fun k o => by
    rcases o with _ | a | i
    · exact hmem _ (w968506 (hsize k) w977443)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  have hyS : ∀ k o, w854558 (2 * G g) X.y (w641847 k o) := fun k o => by
    rcases o with _ | i
    · exact w968506 (hsize k) (by omega)
    · exact w968506 (w385598 X.y i) (by omega)
  have w001722 : ∀ k o, w854558 L X.y (aeval (w641847 k) (pderiv o (P k))) := fun k o => by
    have hb1 : v992012 (2 * G g) (1 : MvPolynomial (Option (Fin X.m ⊕ Fin X.s)) ℤ) := by
      rw [← C_1]; exact w450958.w191211 (by simpa using Nat.one_le_two_pow)
    have := (w890316 E (2 * G g) (Option (Fin X.m ⊕ Fin X.s))).1 (w641847 k) (aeval (w641847 k) (pderiv o (P k))) (hyS k)
      ⟨pderiv o (P k), 1, w450958.w954167 (hPb k) o, hb1, by simp, by simp⟩
    exact w968506 this (hG.v073861 (i := 2) w595899)
  let π := Fin X.m ⊕ H₀.support
  let p : π → ℚ := Sum.elim (fun a => X.z.val (X.c (X.j a))) (fun m => H₀.coeff m.1)
  let f : Fin b → Option (Fin X.m ⊕ Fin X.s) → π ⊕ (Fin b ⊕ Fin X.s) := fun k o =>
    o.elim (Sum.inr (Sum.inl k)) (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inr i)))
  let ρ : Fin b ⊕ Fin X.s → MvPolynomial (π ⊕ (Fin b ⊕ Fin X.s)) ℤ := Sum.elim (fun k => rename (f k) (P k))
    (fun i => if i = l then w439130.v262029.w374723.Core.w878939.w518971 (Fin X.m) H₀ ℓ else 0)
  let T' : Finset (Fin b ⊕ Fin X.s) := (Finset.univ.erase l).map Function.Embedding.inr
  have hT' : ∀ i, i ≠ l → Sum.inr i ∈ T' := fun i hi =>
    Finset.mem_map.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  have w398299 : ∀ k, subst p (ρ (Sum.inl k)) =
      aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (P k) :=
    fun k => by simp only [ρ, subst, Sum.elim_inl, aeval_rename]; rfl
  have hxk : ∀ k, (fun o => aeval x (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) =
      X.z.val ∘ w641847 k := fun k => by
    funext o
    rcases o with _ | a | i <;> simp [f, p, x, w641847, w289150.y]
  have w442948 : subst p (ρ (Sum.inr l)) = rename Subtype.val Q := by
    simp only [ρ, Sum.elim_inr, ite_true]
    exact w439130.v262029.w374723.Core.w878939.w131295 H₀ ℓ _
  have w418994 : ∀ k, aeval (w641847 k) (P k) = 0 := hP0
  have w934190 : ∀ k, aeval (w641847 k) (pderiv none (P k)) ≠ 0 := hP1
  have w542762 : w991101 T' (fun i => subst p (ρ i)) x := by
    refine ⟨fun i hi => ?_, fun v w961853 w573381 => ?_⟩
    · rcases i with k | i
      · dsimp only
        rw [w398299 k, w922060, hxk k, ← (w958761 X.z _ (hyA k) _).2, w418994 k, v767216]
      · have w425870 : i = l := by
          by_contra h
          exact hi (hT' i h)
        dsimp only
        rw [w425870, w442948, aeval_rename]
        exact h0
    · have w182117 : ∀ k, v (Sum.inl k) = v (Sum.inr l) * w737117 l k := fun k => by
        have h1 := w573381 (Sum.inl k) (by simp [T'])
        dsimp only at h1
        rw [w398299 k, w232889] at h1
        have hA : ∀ o, aeval x (aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (pderiv o (P k))) = X.z.val (aeval (w641847 k) (pderiv o (P k))) :=
          fun o => by rw [w922060, hxk k, (w958761 X.z _ (hyA k) _).2]
        have hW : ∀ o, ∑ u, v u * aeval x (pderiv u (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) = o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) :=
          fun o => by
            rcases o with _ | a | i
            · exact w932281 x v (Sum.inl k)
            · show ∑ u, v u * aeval x (pderiv u (C (p (Sum.inl a)))) = 0
              simp
            · exact w932281 x v (Sum.inr i)
        simp_rw [hA, hW] at h1
        have hD := w936188 ((X.D l).restrictScalars ℤ) (w641847 k) (P k)
        rw [w418994 k, map_zero] at hD
        have w203463 : ∀ o, ((X.D l).restrictScalars ℤ) (w641847 k o) ∈ X.z.A := fun o => by
          rcases o with _ | a | i
          · exact hmem _ (w966199 l k)
          · show X.D l (X.c (X.j a)) ∈ X.z.A
            rw [w058356]; exact zero_mem _
          · show X.D l (X.T i) ∈ X.z.A
            rw [X.dual]; split_ifs
            · exact one_mem _
            · exact zero_mem _
        have hU := congrArg X.z.val hD
        rw [v767216, w629212 X.z _ _ (fun o => (w958761 X.z _ (hyA k) _).1) w203463] at hU
        have hUo : ∀ o, X.z.val (((X.D l).restrictScalars ℤ) (w641847 k o)) =
            o.elim (w737117 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0) := fun o => by
          rcases o with _ | a | i
          · rfl
          · show X.z.val (X.D l (X.c (X.j a))) = 0
            rw [w058356, v767216]
          · show X.z.val (X.D l (X.T i)) = if l = i then 1 else 0
            rw [X.dual]; split_ifs
            · exact v511997 X.z
            · exact v767216 X.z
        simp_rw [hUo] at hU
        set c := v (Sum.inr l)
        have w895817 : ∑ o, X.z.val (aeval (w641847 k) (pderiv o (P k))) *
            (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * o.elim (w737117 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) = 0 := by
          have : ∀ o, X.z.val (aeval (w641847 k) (pderiv o (P k))) *
              (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
                c * o.elim (w737117 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) =
              X.z.val (aeval (w641847 k) (pderiv o (P k))) *
                o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * (X.z.val (aeval (w641847 k) (pderiv o (P k))) *
                o.elim (w737117 l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) := fun o => by ring
          rw [Finset.sum_congr rfl fun o _ => this o, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hU]
          ring
        rw [Fintype.sum_option, Fintype.sum_sum_type] at w895817
        have hz2 : ∀ i, X.z.val (aeval (w641847 k) (pderiv (some (Sum.inr i)) (P k))) *
            (v (Sum.inr i) - c * (if l = i then 1 else 0)) = 0 := fun i => by
          by_cases hi : l = i
          · rw [ite_eq_left_iff.2 (fun h => absurd hi h) , ← hi]; ring
          · rw [ite_eq_right_iff.2 (fun h => absurd h hi), w961853 _ (hT' i (Ne.symm hi))]; ring
        simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero,
          Finset.sum_const_zero, hz2, add_zero] at w895817
        have hAn := w713276 _ (w001722 k none) (w934190 k)
        rw [(w958761 X.z _ (hyA k) _).2] at hAn
        rw [(w958761 X.z _ (hyA k) _).2] at w895817
        have := (mul_eq_zero.1 w895817).resolve_left hAn
        linarith
      have h2 := w573381 (Sum.inr l) (by simp [T'])
      dsimp only at h2
      have w994600 : ∀ R : MvPolynomial w591434 ℚ, rename Subtype.val R =
          aeval (fun u : w591434 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) R := fun R => by
        rw [← aeval_X_left_apply (rename Subtype.val R), aeval_rename]; rfl
      rw [w442948, w994600, w232889] at h2
      simp_rw [w932281] at h2
      have hB : ∀ u' : w591434, aeval x (aeval (fun u : w591434 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ))
          (pderiv u' Q)) = eval (fun u : w591434 => x u) (pderiv u' Q) := fun u' => by
        rw [← w994600, aeval_rename]
        rfl
      simp_rw [hB] at h2
      rw [← Fintype.sum_bijective eT w251178 (fun k => eval (fun u : w591434 => x u) (pderiv (eT k) Q) * v (Sum.inl k))
        (fun u' : w591434 => eval (fun u : w591434 => x u) (pderiv u' Q) * v u'.1) (fun k => rfl)] at h2
      simp_rw [w182117] at h2
      have h3 : v (Sum.inr l) * ∑ k, eval (fun u : w591434 => x u) (pderiv (eT k) Q) * w737117 l k = 0 := by
        rw [Finset.mul_sum, ← h2]
        exact Finset.sum_congr rfl fun k _ => by ring
      have w013595 : v (Sum.inr l) = 0 := (mul_eq_zero.1 h3).resolve_right hl
      funext u
      rcases u with k | i
      · rw [w182117, w013595, zero_mul]; rfl
      · by_cases hi : i = l
        · rw [hi, w013595]; rfl
        · exact w961853 _ (hT' i hi)
  have w285215 : G g ≤ L := hG.up (i := 1) (j := 3) (b := g) (x := G g) le_rfl (by norm_num)
  have hgg : g + g ≤ G g := hG.v707039 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
  have hL2 : b + X.s ≤ L := by omega
  have hN : (g + 1) ^ g ≤ G^[2] g :=
    hG.v049081 (i := 1) (le_trans (Nat.le_succ _) w048693 : g + 1 ≤ G g) (hG.w016201 1 g)
  have hNN : (g + 1) ^ g * (g + 1) ^ g ≤ L := hG.v904578 (i := 2) hN hN
  have hbound : ∀ i, v992012 L (ρ i) := by
    intro i
    rcases i with k | i
    · exact w450958.w586498 w285215 (w450958.w903527 (hPb k) (f k))
    · show v992012 L (if i = l then _ else 0)
      split_ifs
      · obtain ⟨h1, h2⟩ := w439130.v262029.w374723.Core.w878939.w144915 (γ := Fin X.m) ℓ w795580 hTcard hℓ
        exact ⟨h1.trans (by omega), h2.trans (hNN.trans Nat.lt_two_pow_self.le)⟩
      · exact w450958.w231464 L
  have w884454 := w553300 L ℚ π (Fin b ⊕ Fin X.s) p T' ρ x (by simp; omega) hbound w542762 (Sum.inr l)
  let φ : Option T' → Fin X.s := fun o => o.elim l fun u => u.1.elim (fun _ => l) id
  have w179849 : ∀ u : T', ∃ i, i ≠ l ∧ u.1 = Sum.inr i := fun u => by
    obtain ⟨i, hi, hu⟩ := Finset.mem_map.1 u.2
    exact ⟨i, (Finset.mem_erase.1 hi).1, hu.symm⟩
  have hφ : Function.Injective φ := by
    intro o o' h
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · obtain ⟨i', hi', hu'⟩ := w179849 u'
      simp only [φ, Option.elim, hu', Sum.elim_inr, id] at h
      exact absurd h.symm hi'
    · obtain ⟨i, hi, hu⟩ := w179849 u
      simp only [φ, Option.elim, hu, Sum.elim_inr, id] at h
      exact absurd h hi
    · obtain ⟨i, hi, hu⟩ := w179849 u
      obtain ⟨i', hi', hu'⟩ := w179849 u'
      simp only [φ, Option.elim, hu, hu', Sum.elim_inr, id] at h
      exact congrArg some (Subtype.ext (by rw [hu, hu', h]))
  have hcomp : (X.z.val ∘ X.T) ∘ φ = fun o : Option T' => o.elim (x (Sum.inr l)) fun u => x u := by
    funext o
    rcases o with _ | u
    · rfl
    · obtain ⟨i, hi, hu⟩ := w179849 u
      simp [φ, hu, x]
  have w471838 := w638273 φ hφ (X.z.val ∘ X.T) (by rw [hcomp]; exact w884454)
  refine w652693 w471838 w932139 ?_
  set S := ∑ k, ht (X.z.val (X.c k)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => w552000 _
  have hr0 : 0 ≤ r := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 w004413)
    exact (w552000 _).trans (w639332 α)
  have w703883 : ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) ≤ g * S := by
    calc _ ≤ ∑ _a : Fin X.m, S := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun k => ht (X.z.val (X.c k))) (fun k _ => w552000 _)
            (Finset.mem_univ (X.j a))
      _ = X.m * S := by simp
      _ ≤ g * S := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : X.m ≤ g)) hS0
  have w182475 : ∑ m : H₀.support, ht (H₀.coeff m.1) ≤ ((g + 1) ^ g : ℕ) * r := by
    calc _ ≤ ∑ _m : H₀.support, r := Finset.sum_le_sum fun m _ => w639332 m.1
      _ = H₀.support.card * r := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast w439130.v262029.w374723.Core.w878939.w797177 w795580 hTcard) hr0
  have w488179 : ∑ k, ht (p k) =
      ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) + ∑ m : H₀.support, ht (H₀.coeff m.1) :=
    Fintype.sum_sum_type _
  set N := (g + 1) ^ g with w902749
  have hC : G L * (1 + g + N) ≤ G' g := by
    have h4 : G L ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).symm.le
    have w782627 : 1 + g ≤ G^[2] g := hG.up (i := 1) (j := 2) (b := g) (x := 1 + g) (by show 1 + g ≤ G g; omega) (by norm_num)
    have h3 : 1 + g + N ≤ G^[4] g := hG.up (hG.v707039 (i := 2) w782627 hN) (by norm_num)
    exact hL.le (hG.v904578 (i := 4) h4 h3) (by norm_num)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (G L : ℝ) * (1 + ∑ k, ht (p k)) ≤ G L * ((1 + g + N) * (1 + r + S)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [w488179]
        nlinarith [mul_nonneg hg0 hr0, mul_nonneg w595136 hS0, mul_nonneg hg0 hS0, mul_nonneg w595136 hr0]
    _ = ((G L * (1 + g + N) : ℕ) : ℝ) * (1 + r + S) := by push_cast; ring
    _ ≤ G' g * (1 + r + S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end w439130.V.w214750.v126221
