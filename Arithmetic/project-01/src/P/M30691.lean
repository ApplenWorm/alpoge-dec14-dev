module
public import P.M38405

noncomputable section

namespace w439130.w611278.Dual

open NumberField w681870
open scoped NNReal ENNReal

namespace w799186

private lemma w794810 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma w963643 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section w738162
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma w271209 (φ : F) (x : Fin g → F) : v489398 L (-φ) x = -v489398 L φ x := neg_smul _ _

private lemma w097526 (c φ : F) (x : Fin g → F) : v489398 L (c * φ) x = c • v489398 L φ x := mul_smul _ _ _

end w738162

private lemma w769447 (w630093 : w340221) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : v489398 L φ x = ∑ j, v489398 L (c j) (f j)) :
    v489398 L' (ψ φ) (ψ ∘ x) = ∑ j, v489398 L' (ψ (c j)) (ψ ∘ f j) := by
  have := (w630093 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, w271209, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, w271209, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma w007555 (w630093 : w340221) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : v489398 L φ x = v489398 L φ' x') : v489398 L' (ψ φ) (ψ ∘ x) = v489398 L' (ψ φ') (ψ ∘ x') := by
  have := w769447 w630093 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma w052047 (w630093 : w340221) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, v359387 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : v489398 L' (ψ φ) (ψ ∘ x) = v489398 L' (ψ φ') (ψ ∘ x')) : v489398 L φ x = v489398 L φ' x' := by
  have := (w630093 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, w271209, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, w271209] at this
  exact add_neg_eq_zero.1 this

private lemma w130537 {L : Type} [Field L] [NumberField L] (a : L →+* w687479) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L w687479 := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L w687479 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma w152410 (w768197 : w135282) {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : v359387 w687479 x) (hφ : φ ≠ 0) : v489398 w687479 φ x ≠ 0 := by
  have h1 : v489398 w687479 1 x ≠ 0 := ((w768197 w687479 F g x).2.1).1 hx.1
  have e : v489398 w687479 φ x = φ • v489398 w687479 1 x := by
    rw [← w097526, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma w621302 {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra w687479 E]
    {a : L →+* w687479} {ψ : K →+* E} (h : w475692 a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap w687479 E (a k) :=
  RingHom.congr_fun h.1 k

private lemma w445039 (w862524 : w541035) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* w687479) (m : w219925 L K g)
    (h : ∀ σ : w687479 →+* ℂ, 0 < m.w484065 (σ.comp a) ∧ m.w484065 (σ.comp a) < ⊤) : m.v703907 := by
  intro s
  obtain ⟨σ, rfl⟩ := (w862524 L a).2.2.1 s
  exact h σ

private lemma w144128 (w748681 : w282408) (hAB : w202453) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra w687479 E] {a : L →+* w687479} {ψ : K →+* E} (hψ : w475692 a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : v359387 w687479 x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : w219925 L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ v359387 L x' ∧
      m.v489398 = v489398 L φ' x' ∧ ∀ σ : w687479 →+* ℂ, m.w484065 (σ.comp a) = w144350 σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : v359387 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, w734129⟩ := ((w748681 L K g).2 φ' x' hxL hφ').1
  have w721131 : (fun j => (m.coord j : K)) = x' := funext w734129
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [w219925.v489398, v489398, hc, w734129]
  · rw [hB.2 hxL hφ' σ, ← ((w748681 L K g).1 m).2 (σ.comp a), hc, w721131]

private lemma w714736 (w748681 : w282408) (hAB : w202453) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra w687479 E] {a : L →+* w687479} {ψ : K →+* E} (hψ : w475692 a ψ) {g : ℕ}
    (m : w219925 L K g) (hm : m.v703907) : v024771 (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : v359387 L (fun j => (m.coord j : K)) := ((w748681 L K g).1 m).1
  have w713276 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 w713276, fun σ => ?_⟩
  rw [hB.2 hb w713276 σ, ((w748681 L K g).1 m).2]
  exact hm _

private lemma w793094 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma w372253 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma w228405 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma w030947 (w630093 : w340221) (w491196 : w813155) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : w137641 τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hcone : w099430 L i τ M F ρ) {E : Type} [Field E]
    [Algebra w687479 E] {a : L →+* w687479} {ψ : w508860 hM ρ →+* E} (w005232 : w475692 a ψ)
    (m : w219925 L (w508860 hM ρ) g)
    (w477261 : ∀ b, ∃ (n : ℕ) (A : Fin n → w508860 hM ρ) (I : Fin n → Fin g → w935068 g M),
      (∀ j, A j ∈ w837537 hM ρ b) ∧
        m.w876779 L (w508860 hM ρ) = ∑ j, A j • w325040 hM ρ b (I j)) :
    w041200 (ψ (m.coeff : w508860 hM ρ)) (ψ ∘ fun j => (m.coord j : w508860 hM ρ)) := by
  classical
  choose n A I hA w365541 using w477261
  have hO : ∀ b (d : 𝓞 L), algebraMap L (w508860 hM ρ) (algebraMap (𝓞 L) L d) ∈
      w353274 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ w353274 hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine w372253 _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := w793094 hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, w866059⟩ := w963643 (fun p : Σ b, Fin (n b) => w353274 hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (w944897 hM ρ c / w944897 hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (w794810 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := w491196 g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : w353274 hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => w228405 _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (w866059 ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (w944897 hM ρ (I b j k) / w944897 hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : v489398 L (algebraMap L (w508860 hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : w508860 hM ρ)) (fun j => (m.coord j : w508860 hM ρ)) =
        ∑ j, v489398 L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => w944897 hM ρ (I b j k) / w944897 hM ρ b := by
      have e : v489398 L (m.coeff : w508860 hM ρ) (fun j => (m.coord j : w508860 hM ρ)) =
          m.w876779 L (w508860 hM ρ) := by
        rfl
      rw [w097526, e, w365541 b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w097526]; rfl
    have e₁ := w769447 w630093 a ψ w005232.1 _ _ _ _ e₀
    rw [map_mul, w621302 w005232] at e₁
    exact e₁

end w799186

open w799186 in
public theorem w707781 : w770197 := by
  intro w768197 w630093 w748681 hAB w862524 w762939 w253493 w333706 hSA hCS w491196
  unfold w812175 at w253493
  unfold w788153 at w333706
  unfold w732170 at hSA
  unfold w917187 at hCS
  choose M₁ hM₁ w253493 using w253493
  choose M₂ hM₂ w333706 using w333706
  choose M₃ w188905 hSA using hSA
  choose M₄ w117832 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (w188905 g)) (w117832 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : w137641 τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have w451989 : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, w652736, hy₀, w856923, w926782, w580509, w496738, -, -⟩ :=
    w762939 g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := w253493 g M hM d₁ τ hS L₀ _ y₀ hy₀ w856923 w926782 F₀ ρ₀ w580509
  obtain ⟨φ₀, x₀, w093338, w154368⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), v024771 φ₀ x₀ ∧ w041200 φ₀ x₀ :=
    ⟨_, _, w714736 w748681 hAB w496738 m₀ hm₀,
      w030947 w630093 w491196 hM hS w580509 w496738 m₀ (hCS g M hM w451989 τ hS L₀ _ y₀ hy₀ F₀ ρ₀ w580509 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, w093338, w154368, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, w899510, w142301, w046261, hS₁, -⟩ :=
      w762939 g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, w960052⟩ :=
      w144128 w748681 hAB w046261 hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨w960981, x₀', m', w386502, w235412, -, hm', w234025⟩ :=
      w144128 w748681 hAB w046261 w093338.1 w093338.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.v703907 := w445039 w862524 a₁ m fun σ => by rw [w960052]; exact hreg.2.2 σ
    have r' : m'.v703907 := w445039 w862524 a₁ m' fun σ => by rw [w234025]; exact w093338.2.2 σ
    obtain ⟨k, -, hk⟩ := w333706 g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ w899510 F₁ ρ₁ w142301 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← w097526] at hk
    have := w007555 w630093 a₁ ψ₁ w046261.1 hk
    rwa [hφ', hx', map_mul, w235412, w621302 w046261, w386502] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply w152410 w768197 hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have w269974 : ∀ σ : w687479 →+* ℂ, w144350 σ (algebraMap w687479 E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ₀ x₀ :=
      fun σ => ((w748681 w687479 E g).2 _ _ w093338.1 w093338.2.1).2 σ c hc
    have hc0 : algebraMap w687479 E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) w093338.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, w899510, w142301, w046261, hS₁, -⟩ :=
      w762939 g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap w687479 E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', w393885, hm, w960052⟩ :=
      w144128 w748681 hAB w046261 hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, w235412, -, hm', w234025⟩ :=
      w144128 w748681 hAB w046261 w093338.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.v703907 := w445039 w862524 a₁ m' fun σ' => by
      rw [w234025, w269974]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (w093338.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (w093338.2.2 σ').2⟩
    have w789555 : m.w379608 m' := by
      show m.v489398 = m'.v489398
      rw [hm, hm']
      refine w052047 w630093 a₁ ψ₁ w046261.1 (w130537 a₁) ⟨x', w393885⟩ ?_
      rw [hφ', hx', hu, w235412]
      exact he
    have w075085 := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ w899510 F₁ ρ₁ w142301 m m' r' w789555 (σ.comp a₁)
    rw [← w269974 σ, ← w960052, ← w234025, w075085]

end w439130.w611278.Dual
