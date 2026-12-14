module
public import P.M00728
public import P.M97080
public import P.M36849
public import P.M44237
public import P.M35996
public import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.v651840
open w439130.V.w564828.w501200.v477383
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, w586498 hb hg, he⟩

private theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : w913216 g w x)
    (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, w586498 ha hg, w586498 hb hg, h0, he⟩

private theorem w288831 {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : w536890 e (fun i => f (t i)) ↔ w536890 e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem w840283 {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    w854558 g (fun i => f (y i)) (f x) ↔ w854558 g y x := by
  unfold w854558
  rw [← w288831 f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem w917493 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (w752179 : ∀ i, u i ∈ κ) (w573381 : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, w752179 i⟩, rfl⟩) w573381
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def w101960 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : v294081 K ℚ) : v294081 A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem w189536 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : v294081 K ℚ) (x : A) :
    (w101960 A z).val x = z.val x := by
  classical
  unfold v294081.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (w101960 A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (w101960 A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem w981919 (w473136 : w416564) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | w440787 (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := w473136
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have w181343 : {q : Nat.Primes | w440787 (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [w181343]
  exact h.preimage e.symm.injective.injOn

private theorem w666759 {X : w289150} {g g' : ℕ} (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

private theorem w652693 {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : w739731 e r t) (he : e ≤ e')
    (hr : r ≤ r') : w739731 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem w893622 {G : ℕ → ℕ} (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((w174552 G hG).2.2.2.1 i j b b hij le_rfl)

private theorem w308609 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((w174552 G hG).2.2.2.2.1 i b x y hx hy).1

private theorem w488814 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((w174552 G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem w136103 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((w174552 G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem w534579 {G G' : ℕ → ℕ} (w696391 : w625587) (hV : w439130.V.w214750.w189488 G) (hL : Lift G G')
    {X : w289150} {g : ℕ} {J : ℝ} (hd : X.w262278 G' g J) {k w011638 : ℕ} (hk : k ≤ 95) (hg : g ≤ w011638)
    (w939040 : w011638 ≤ G^[k] g) : X.w131981 w011638 (G w011638) J := by
  have hG := hL.1
  have w482950 := w174552 G hG
  have hd' : X.w262278 G (G w011638) J := by
    refine w696391 G G' X g (G w011638) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (w482950.1 w011638).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 w939040
    · intro b _
      exact (w482950.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, w472424, hgen⟩ := (hV X (G w011638) J).1 hd'
  obtain ⟨hsize, w070983, -⟩ := hd
  have w513829 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w472424.1
  refine ⟨w666759 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, w472424, hgen⟩
  · exact (w070983.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w513829)
  · exact (w070983.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w513829)

private theorem w373691 (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem w829886 {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (w632629 : 0 ≤ J)
    (w271105 : 3 * p * p * a ≤ M) (w264717 : 3 * p * a ≤ g₂) (w672416 : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (w931902 : 0 < M) (w354958 : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left w632629 ((div_le_one w672416).2 w264717)
  have w823203 : a * S * p * 3 ≤ J := by
    have w456038 : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have w475049 : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ w632629) (by positivity)
    have w303567 : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this w931902
  rw [le_div_iff₀ hp]
  nlinarith

theorem w709463 : w560557 := by
  intro w696391 hDE w054985 w717890 G G' hL hS hV hC w586463 w325820 X b g t D J τ w845670 hind w911093 hD hτ
  classical
  have hG : w767388 G := hL.1
  have w482950 := w174552 G hG
  obtain ⟨hsize, w070983, g', hg', w472424, w358325⟩ := id w845670
  have w632629 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) w472424.1
  have w159317 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold w693344
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | w055743
  · have h0 : ∀ w, w707301 X D (τ w) w = 0 := by
      intro w
      have h1 : w693344 D (τ w) = 1 := by
        unfold w693344
        exact Matrix.det_isEmpty
      cases w <;> simp [w707301, h1, w439130.v262029.w374723.w374404.v511997, w440787]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have w009678 : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let w465394 : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have w275217 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let w437723 : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have w275887 : AlgebraicIndependent ℚ w437723 :=
    w917493 X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => w275217 _) hind
  let w926895 : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin b, y := w437723, indep := w275887 }
  have w786803 : ∀ x : X.K, w854558 g X.y x → w465394.w889322 g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x w437723) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact w911093 i
  have w982931 : ∀ k, w854558 (G g) w437723 (X.c k) := by
    intro k
    apply hS.2.2.1 w465394 g (Option (Fin X.m ⊕ Fin b)) _ (w786803 _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have w264725 := w917493 X.κ hu (by rintro (_ | i) <;> exact w275217 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have w896373 := w264725.comp _ (w373691 X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at w896373
    have w512847 : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      w896373.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 w512847) H he)
  have w858620 : ∀ k, w854558 (G g) w437723 (t k) := by
    intro k
    apply hS.2.2.1 w465394 g (Option (Fin X.m ⊕ Fin b)) _ (w786803 _ (w911093 k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have w919611 : gen (Sum.elim X.c t) = w603589 X.κ t := by
    unfold gen w603589
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have w023342 : ∀ x : X.K, x ∈ w603589 X.κ t → w854558 g X.y x → w854558 (G (G g)) w437723 x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 w465394 g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, w911093 k]⟩ hx (w919611 ▸ hxA)
    exact (hS.2.1 w926895 (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [w982931 k, w858620 k]) hq
  let A := w603589 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, w441506 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := w546484 X.κ t
  have w105903 : AlgebraicIndependent κ' t' := w650690 X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (w105903.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', w363338, w637352⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    w054985 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨w363338, w637352⟩ hD
  have w463900 : ∀ u : Fin b → A, ((w693344 D' u : A) : X.K) = w693344 D fun k => (u k : X.K) := by
    intro u
    unfold w693344
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have w861131 : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have w428092 : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← w428092, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (w275217 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [w861131]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : v386368 :=
    { K := A, κ := κ'
      w775708 := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := w363338, dual := w637352 }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have w240261 : ∀ n (x : A), w854558 n y' x ↔ w854558 n w437723 (x : X.K) := by
    intro n x
    rw [← w840283 (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = w437723 := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have w831488 : g ≤ G g := (w482950.1 g).le
  have h2g : g + g ≤ G^[2] g := w893622 hG (w308609 hG (i := 0) le_rfl le_rfl) (by norm_num)
  have w633365 : G g ≤ G^[2] g := w893622 hG (i := 1) le_rfl (by norm_num)
  have w510683 : v686540 (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert w275887 using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (w861131 _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, w919611]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (w240261 _ _).2 (w968506 (w982931 k) w633365),
        fun l => (w240261 _ _).2 (w968506 (w858620 l) w633365), fun i => (w240261 _ _).2 (w968506 (w858620 i) w633365)⟩ }

  have hg3 : g ≤ G^[3] g := w893622 hG (i := 0) le_rfl (by norm_num)
  have w504046 : g ≤ G^[4] g := w893622 hG (i := 0) le_rfl (by norm_num)
  have w800085 : G g ≤ G^[3] g := w893622 hG (i := 1) le_rfl (by norm_num)
  have w266882 : ∀ x : A, w854558 (G^[3] g) w437723 (x : X.K) → w854558 (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 w926895 (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [w968506 (w982931 k) w800085, w968506 (w858620 k) w800085]⟩ hx
        (by rw [w919611]; exact x.2)
    exact (hS.2.1 w465394 (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [w968506 (hsize.size.1 k) w504046, w968506 (w911093 k) w504046]) hq
  let w809348 := Set.range τ
  have w704948 := hC w465394 g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have w351976 : w809348.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | w854558 g w465394.y f}) fun _ => w704948.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype w809348 := w351976.fintype
  have w382820 : card w809348 ≤ G^[2] g := by
    have : Finite {f | w854558 g w465394.y f} := w704948.1.to_subtype
    have h1 : Nat.card w809348 ≤ Nat.card (Fin b → {f | w854558 g w465394.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | w854558 g w465394.y f}) = {f | w854558 g w465394.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card w809348 = card w809348 := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card w809348 ≤ {f | w854558 g w465394.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left w704948.2 b
      _ ≤ G^[2] g := w136103 hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : w809348 → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have w998198 : ∀ β i, w854558 (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [w240261]
    show w854558 (G^[2] g) w437723 (β.1 i)
    rw [← hw]
    exact w023342 _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have w517201 : ∀ β, ((w693344 Y.D (ξ β) : A) : X.K) = w693344 D β.1 := fun β => w463900 (ξ β)
  have w713555 : ∀ β, w693344 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := w517201 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := w325820 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' w510683 w055743 w809348 ξ w382820
    w998198 w713555
  let z' := w101960 A X.z
  have w317972 : ∀ x : A, z'.val x = X.z.val x := w189536 A X.z
  have hR1 : X.w131981 (G^[5] g) (G (G^[5] g)) J :=
    w534579 w696391 hV hL w845670 (k := 5) (by norm_num) (w893622 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have w870891 : X.w131981 (G^[7] g) (G (G^[7] g)) J :=
    w534579 w696391 hV hL w845670 (k := 7) (by norm_num) (w893622 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have w750287 : ∀ f ∈ 𝒢, w854558 (G^[5] g) X.y (f : X.K) := fun f hf => w266882 f ((w240261 _ _).1 (h𝒢.2 f hf))
  have w721156 : ∀ x : ℚ, 0 ≤ ht x := fun x => ((w872210.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with w819829
  have w394474 : G (G^[7] g) ≤ G^[8] g' := w482950.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := w893622 hG (i := 1) (w482950.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := w893622 hG (i := 3) (le_trans (by norm_num) (w482950.2.2.2.2.2.1 g')) (by norm_num)
  have w427030 : 3 * (g' + 1) ≤ G^[9] g' := w488814 hG h3 h1
  have w789047 : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := w488814 hG w427030 (w893622 hG h1 (by norm_num))
  have w234689 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    w488814 hG w789047 (w893622 hG w394474 (by norm_num))
  have w453659 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    w308609 hG w234689 (show G^[6] g ≤ G^[11] g' from w482950.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have w303042 : g2 ≤ G^[13] g' := w308609 hG w453659 (w893622 hG (le_trans (by omega) h1) (by norm_num))
  have w232503 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 w303042).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((w482950.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (w893622 hG w234689 (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have w093538 : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from w482950.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have w932876 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from w893622 hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from w893622 hG (i := 1) (w482950.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have w672416 : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel w672416.ne']
  have w886103 : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have w051176 : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (w968506 (w750287 f hf) (w482950.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 w232503).trans w472424.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [w317972]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast w232503) (w721156 _)).trans (w472424.2 j)
  have w727434 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [w317972]
    exact ((hV X _ J).2 hR1 _ (w750287 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) w932876 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) w886103
    hr z' J w051176 hdisc hconst w727434

  have w917346 : ¬ w739731 (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have w881007 : w739731 (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => w317972 (t' i)
      rw [this] at hrel
      exact hrel
    have w489992 := w586463 X (G^[7] g) b t (1 / (g2 : ℝ) * J) J w870891 hind
      (fun k => w968506 (w911093 k) (w893622 hG (i := 0) le_rfl (by norm_num))) w881007
    apply w358325
    right
    refine w652693 w489992 w093538 ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => w721156 _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have w271105 : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have w264717 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [w819829]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact w472424.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have w931902 : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((w482950.1 g').trans_le
        (((w482950.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have w354958 : (G' g' : ℝ) ≤ J := w472424.1
    exact w829886 ha hp1 w632629 w271105 w264717 w672416 hSM hγ w931902 w354958
  let w957165 : w809348 → ℚ := fun β => z'.val (w693344 Y.D (ξ β))
  let u : w809348 → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → w809348 := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [w317972]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (w968506 ((hτ w).2 k).2
      (w893622 hG (i := 0) le_rfl (by norm_num)))).1 (w159317 w k)
  have w173450 : ∀ w, w957165 (cidx w) = X.z.val (w693344 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [w317972, w517201]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => w317972 _
  have w220495 : ∀ w, w707301 X D (τ w) w = Real.log (w440787 w (w957165 (cidx w))) -
      w.elim 0 fun q => if ∃ k, w440787 w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [w707301, w173450, hu]
  obtain ⟨a, b', hsum⟩ := w439690 w717890 w809348 (Fin b) w957165 u hu0 cidx
  refine ⟨?_, ?_⟩
  · let w459039 : w809348 → Set Nat.Primes := fun β => {q | w957165 β ≠ 0 ∧ w440787 (some q) (w957165 β) ≠ 1}
    have w203289 : ∀ β, (w459039 β).Finite := by
      intro β
      by_cases h : w957165 β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (w981919 w717890 h).subset fun q hq => hq.2
    have hF : (⋃ β, (w459039 β ∪ ⋃ k, {q : Nat.Primes | w440787 (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (w203289 β).union (Set.finite_iUnion fun k => w981919 w717890 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, w440787 (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [w220495]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : w957165 (cidx (some q)) = 0
      · rw [h0]
        simp [w440787]
      · have h3 : w440787 (some q) (w957165 (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr w220495]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply w917346
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, w440787 w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end w439130.V.w214750.w772755
