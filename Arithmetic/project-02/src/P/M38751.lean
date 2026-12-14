module
public import P.M89751
public import P.M30291
public import P.M90978
public import P.M77689

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.w534333
open w439130.w056610.w637777 w439130.v875870.w604267.w713173

namespace w448993

theorem w639267 {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : v992012 g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w721313 {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : v992012 g (X i : MvPolynomial σ ℤ) :=
  w639267 (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem w002415 {σ : Type} {g : ℕ} : v992012 g (1 : MvPolynomial σ ℤ) :=
  w639267 (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem w811306 {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : v992012 g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine w639267 (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem w733419 (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    w850248.w965591 d w = v511422 d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [w850248.w965591, v511422]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem w659454 (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    w850248.w965591 (fun j => c j • d j) w = (∏ j, c j) * w850248.w965591 d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [w850248.w965591]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem w589635 (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', v511422 d u' = v511422 D' u' * v511422 d ξ) (w : Fin n → M) :
    w850248.w965591 d w =
      w850248.w965591 (fun j => ξ j • D' j) w * w850248.w965591 d ξ := by
  rw [w659454, w733419, w733419, w733419,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(v511422 D' w * v511422 d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem w863152 {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.w107538 j a)) (u : Fin P.n → P.K) :
    w850248.w965591 D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.w965591 u) := by
  simp only [w850248.w965591, Pair.w965591]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem w291260 {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w378308 {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem w150949 {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem w669759 {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem w140035 {a : ℕ} {G : ℕ → ℕ} (hG : w733139 a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : w790775 a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : w854558 g (P.x ∘ T) x) :
    w854558 (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, w854558 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.w496484 E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, w854558 (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact w968506 (hG.w016201 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have w795580 : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.w609506 g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.v707039 g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, w721313 none h1, w811306 _ some e w795580, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end w448993

open w448993 in
theorem w948672 : w777336.w448993 := by
  classical
  intro lift w543663 pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨w982678, w432260, he, ht, hb, ⟨i₀, hi₀⟩, w157548⟩ := hL
  have hG := hS.1
  let E₀ : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.w496484 E₀
  have hg1 : g ≤ G g := hG.w016201 1 g
  have hg2 : G g ≤ G (G g) := hG.w016201 1 (G g)
  have hτ : ∀ c, w854558 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, w854558 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', w854558 (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (w968506 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have w521748 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set w940399 := b i * P.w965591 (P.x ∘ T) ^ e with w119781
  have w854722 : w854558 (G (G g)) (P.x ∘ T) w940399 := by
    rw [w119781, w635253 w432260]
    exact w140035 hG hT he (hb i)
  have w735763 : P.w965591 (P.x ∘ T) ≠ 0 := by
    rw [w635253 w432260]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have w787889 : w940399 ≠ 0 := mul_ne_zero w521748 (pow_ne_zero _ w735763)
  obtain ⟨O', w494166⟩ := w329409.w461013.w909166 O
  have w703352 := w329409.w461013.w828921 w982678
  choose D hD using fun j => lift P.K (P.w107538 j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, w494166]
    exact hO.1 q
  have w637352 : w513250 D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, w432260 j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, w631905, w718016, w298347, w465604, w603813⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' w703352 hT.2.1
  obtain ⟨w207681, p, hp, w573381⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' w703352.1 w637352 w631905
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace w573381 : O'.valuation (w850248.w965591 D ξ) ≤ O'.valuation (φ (P.w965591 u)) :=
    w573381.trans_eq (congrArg _ ((congrArg (w850248.w965591 D)
      (funext fun l => w291260 φ (P.x ∘ T) (p l))).trans (w863152 D hD u)))
  have w083319 : v511422 D ξ ≠ 0 := fun h => w207681 (by rw [w733419, h, zero_mul])
  obtain ⟨w021095, D', hD', hchain⟩ := (w543663 _ P.n D ξ).2 w083319
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have w461777 : ∀ w, w850248.w965591 D w = w850248.w965591 E w * w850248.w965591 D ξ :=
    w589635 D D' ξ w021095.ne_zero hchain
  have w044080 : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => w603813 (E j) (w044080 j)
  have w343938 : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → w854558 m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => w465604 _ ((w329409.w461013.w851692
      (L := AlgebraicClosure P.K) _ _ _).2 (w968506 hm hx)) hmem
  have w242104 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → w854558 m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((w329409.w461013.w851692
      (L := AlgebraicClosure P.K) _ _ _).2 (w968506 hm hx))
  set Lt := w850248.w965591 E y with w788170
  have w886010 : IsIntegral R Lt := by
    rw [w788170]
    unfold w850248.w965591
    exact w193688 R _ fun k j => w242104 j (P.x (T k)) (G g) hg2 (hτ k)
  have w911215 : w850248.w965591 D y = φ (P.w965591 (P.x ∘ T)) :=
    w863152 D hD (P.x ∘ T)
  set w597948 := w850248.w965591 D ξ
  have w316684 : φ (b i) ≠ 0 := (map_ne_zero φ).2 w521748
  have w186671 : φ w940399 ≠ 0 := (map_ne_zero φ).2 w787889
  set ρ := (φ (b i) * w597948 ^ e)⁻¹ with hρ
  have w139878 : φ w940399 * ρ = Lt ^ e := by
    rw [hρ, w119781, map_mul, map_pow, ← w911215, w461777 y]
    exact w378308 _ _ _ e w316684 w207681
  have w222874 : ρ ∈ O' := by
    by_cases hψ : w940399⁻¹ ∈ O
    · have h : ρ = φ w940399⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← w139878, ← mul_assoc, inv_mul_cancel₀ w186671, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((w494166 _).2 hψ)
        (O'.pow_mem (w329409.v313830.w916673 O' R w298347 w886010) e)
    have w500053 : w940399 ∈ O := by simpa using (O.mem_or_inv_mem w940399⁻¹).resolve_left hψ
    have w921091 : φ w940399 ∈ R := w343938 w940399 _ le_rfl w854722 ((w494166 _).2 w500053)
    by_cases hint : IsIntegral R ρ
    · exact w329409.v313830.w916673 O' R w298347 hint
    exfalso
    have w042637 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      w404041 w703352 R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (w343938 _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (w343938 _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, w164358, w992249, w092348, w371426⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ w940399) ρ hT.1 (v685085 P) inferInstance w042637 w718016 (fun j => (hRE j).1) w921091 w186671
      (fun j => w242104 j w940399 _ le_rfl w854722) (by rw [w139878]; exact w886010.pow e) hint
    have hcont : w032380 (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact w992249 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact w992249 _ (w343938 _ g (hg1.trans hg2) (ht j) ((w494166 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := w157548 _ w164358 hcont
    set a' := b i' * P.w965591 u' ^ e with ha'
    have w916769 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have w979951 : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ w916769, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have w502249 : φ (b i' / b i) ∈ O₁ := by
      refine w992249 _ (w343938 _ _ le_rfl (hquot i i') ((w494166 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have w424689 : w850248.w965591 E (fun l => φ (u' l)) ∈ O₁ := by
      unfold w850248.w965591
      exact w835024 O₁ _ fun k j => w371426 j (u' k)
    have h1 : φ (P.w965591 u') = w850248.w965591 E (fun l => φ (u' l)) * w597948 := by
      rw [← w461777]
      exact (w863152 D hD u').symm
    have w329337 : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul w916769)
    have w123343 : w850248.w965591 E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.w965591 u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul w916769)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * w850248.w965591 E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact w150949 _ _ _ _ e w329337 w123343
    exact w092348 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ w502249 (O₁.pow_mem w424689 e)) w979951)
  have w415837 : P.w965591 u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at w573381
    exact w207681 w573381
  have w240261 : ∀ l, w854558 (G' g) (P.x ∘ T) (u l) := by
    intro l
    set w114542 := G (G (G g))
    have h4 : w114542 * w114542 + w114542 ≤ G^[4] g := by
      have h := hG.w522362 (x := w114542) (y := w114542) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have w239805 : G g ≤ w114542 * w114542 + w114542 := le_trans (hG.w016201 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (w114542 * w114542 + w114542) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => w968506 w239805 (hτ c))
      ⟨p l, 1, hp l, w002415, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact w968506 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨w240261, w415837⟩, ?_⟩
  have w713276 : b i * P.w965591 u ^ e ≠ 0 := mul_ne_zero w521748 (pow_ne_zero _ w415837)
  have w759996 : w597948 / φ (P.w965591 u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ w573381 zero_le
  rw [Valuation.one_le_val_iff _ w713276, O.valuation_le_one_iff, ← w494166, map_inv₀, map_mul, map_pow,
    w669759 _ _ w597948 e w207681]
  exact O'.mul_mem _ _ w222874 (O'.pow_mem w759996 e)

end w439130.w777336
