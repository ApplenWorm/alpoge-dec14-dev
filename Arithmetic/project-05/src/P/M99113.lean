module

public import P.M96912
public import P.M35996
public import P.M88644
public import P.M98637
public import P.M61191

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w805659
open w351061 NumberField Height MvPolynomial Module

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simp [v992012, Nat.one_le_two_pow]

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, w586498 hb hg, hx⟩

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := w951798 σ σ g g' P Q
  exact h hP hQ

private theorem w524220 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g 0 0
  exact (h s f hf).2

private theorem w670129 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : v992012 g R) : w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g g 0 0
  exact h R hR

private theorem w760550 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w847821 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem w597597 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, v294081.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [v294081.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [v294081.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [v294081.val, dite_eq_left (z.A.mul_mem ha hb), v294081.val, dite_eq_left ha, v294081.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem v422543 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [v294081.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem w838940 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem w742335 {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem w029522 : w101074 := by
  intro G G' hG hL w462405 hR g P T f w982678 hind hq
  classical
  have w048693 := hG.1
  obtain ⟨w571516, w890316, w531083, -, -, -, -, -, w912555, -⟩ := hL
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, w854558 g E.y (P.x l) := w982678.2.2.1
  have w691115 : ∀ i, w854558 (G^[1] g) E.y (ρ i) := fun i =>
    (w890316 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb w055743 hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with w603913
  have hqf : ∀ i, q * f i = aeval P.x (p i) := w742335 P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T w982678.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := w048693.w016201 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := w048693.w188650 g; have := w982678.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := w048693.w188650 g; have := w982678.1; simp; omega
  have w143865 : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have w657840 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    w048693.v707039 (w048693.v707039 w143865 hM1) ((by omega : 1 ≤ P.M + 1).trans (w048693.up hM1 (by norm_num)))
  have hpb : ∀ i, v992012 (G^[3] g) (p i) := fun i => by
    refine w586498 (w248387 (ha i) (w524220 _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact w143865
    exact w048693.v707039 (w048693.up hg1 (by norm_num)) (w048693.v904578 hc hg1)
  have w578199 : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ v992012 (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine w531083 E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le w143865
    · simpa using hn1
    · rintro (_ | i)
      exacts [w968506 (hxs l) hg1, w691115 i]
    · intro hi
      refine w439130.V.w159965.w084953 P.w107538 (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R w221876 hRb w593010 using w578199
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using w221876 l)
  have hcs : ∀ l, w854558 (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : w854558 (G^[3] g) E.y (aeval ρ (c l)) :=
      (w890316 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => w968506 (w691115 i) (w048693.w324033 (by norm_num) le_rfl))
        ⟨c l, 1, (w670129 (hRb l)).2 _, w002415 _, by simp, by simp⟩
    exact (w571516 E _ _ _ h1 h1).2.2.2.1
  have w526039 : w854558 (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : w854558 (G^[4] g) E.y (aeval P.x (p 0)) :=
      (w890316 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => w968506 (hxs l) (w048693.w016201 3 g))
        ⟨p 0, 1, hpb 0, w002415 _, by simp, by simp⟩
    exact (w571516 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have w614938 : Field.w133511 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (w048693.up w657840 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact w526039
      · exact w968506 (w691115 i) (w048693.w324033 (by norm_num) le_rfl)
      · exact w968506 (hcs l) (w048693.w324033 (by norm_num) le_rfl)
  obtain ⟨h, w513270, hhx, w167635⟩ := w462405 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (w048693.up w143865 (by norm_num)),
      (Fintype.card_fin _).trans_le (w048693.up hM1 (by norm_num)),
      fun l => w968506 (hxs l) (w048693.w016201 5 g)⟩ P.w501751 w614938
  obtain ⟨H, w152520, w954584, w387121⟩ := w912555 E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => w968506 (hxs l) (w048693.w016201 6 g)) w513270 hhx
  refine ⟨p, q, fun i => ⟨w586498 (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, w152520, w586498 w954584 (hG.le (i := 7) le_rfl (by norm_num)), w387121 F y hy hhy⟩
  right
  obtain ⟨z, w893298, hzx⟩ := w167635 F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have w107972 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(w597597 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have w574023 : ∀ i, ρ i ∈ z.A := fun i =>
    w893298 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have w970366 : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    w893298 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set w978985 : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have w079759 : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight w978985 := fun i => by
    have w029106 : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => w055743 j) w029106) w029106
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have w723629 := (w597597 z P.x hxA (p 0)).1
    have hu0 : w978985 0 ≠ 0 := by
      rw [show w978985 0 = aeval y (p 0) from rfl, ← w107972]
      exact v422543 z hp0 w723629 (w893298 _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = w978985 i.succ / w978985 0 := by
      rw [eq_div_iff hu0, show w978985 i.succ = aeval y (p i.succ) from rfl,
        show w978985 0 = aeval y (p 0) from rfl, ← w107972, ← w107972, ← hrel, v939105 z w723629 (w574023 i),
        mul_comm]
    rw [e]
    exact w838940 w978985 i.succ 0
  have w432456 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have w338755 : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, w574023 i]
    have w844770 := (w597597 z _ w338755 (R l)).2
    rw [w593010 l, v767216] at w844770
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, w760550] at w844770
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (w670129 (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ w844770.symm
    have w573381 := w597597 z ρ w574023 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← w573381.2]
    exact v422543 z (w847821 hind (hc0 l)) w573381.1 (w970366 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w262360 : 0 ≤ logHeight w978985 := logHeight_nonneg _
  set w534748 : ℝ := (G (G^[2] g) : ℝ) with w234689
  have w234689 : 0 ≤ w534748 := Nat.cast_nonneg _
  have w721131 : ∀ l, logHeight₁ (y l) ≤ w534748 * (finrank ℚ F + P.n * logHeight w978985) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight w978985 / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (w079759 i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (w534748 * (1 + P.n * (logHeight w978985 / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((w432456 l).trans
            (mul_le_mul_of_nonneg_left (by linarith) w234689)) hd.le
      _ = w534748 * (finrank ℚ F + P.n * logHeight w978985) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      w048693.v904578 (w048693.up hM1 (by norm_num : 1 ≤ 3)) (w048693.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      w048693.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (w048693.v904578 h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := w439130.V.w159965.w243799 y
    _ ≤ ∑ _l : Fin (P.M + 1), w534748 * (finrank ℚ F + P.n * logHeight w978985) :=
      Finset.sum_le_sum fun l _ => w721131 l
    _ = (P.M + 1) * w534748 * (finrank ℚ F + P.n * logHeight w978985) := by simp; ring
    _ ≤ (P.M + 1) * w534748 * ((P.n + 1) * (finrank ℚ F + logHeight w978985)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight w978985) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight w978985) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end w439130.V.w618655.w805659
