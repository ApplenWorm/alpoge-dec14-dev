module
public import P.M47913
public import P.M57949
public import P.M15328

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w939290

open MvPolynomial Matrix w439130.V.w618655 NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def w976284 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => w824052 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem w295146 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (w985147 x v) (w976284 𝓗 a₀ col I) =
      w368697 (fun e (q : τ × 𝓗.E) => 𝓗.v137121 x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (w985147 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => w824052 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [w976284, h, w368697]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, w796005]

theorem w441188 {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (w985147 x v) (w078823 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (w428683 (fun j q => aeval (w985147 x v) (w811814 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.v412643 x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (w985147 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (w428683 (w811814 𝓗 a₀ E₀) col σ)
      (fun i => w393044 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [w078823, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, w762380]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, w393044,
      w303889.v412643, RingHom.coe_coe, aeval_rename]
    rfl

theorem w574030 {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : w303889.v864413 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := w439130.V.v878938.v249888.w936188 D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem w361425 {G : ℕ → ℕ} (hG : w767388 G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.v707039 (i := 1) (hs.trans (hG.w016201 1 s)) (hG.v904578 (i := 0) hτ hs)

theorem w913862 {G : ℕ → ℕ} (hG : w767388 G) {s : ℕ} (hS : 𝓗.v686540 s) (hk : k ≤ g) :
    card (v262029 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := v728609 hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.v904578 (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.v049081 (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.v904578 (i := 1) (hG.v049081 (i := 0) hE hg) (hΦ.trans (hG.w016201 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.v269580 s; rw [Function.iterate_one]; omega) (by norm_num)
  have w911673 : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.v707039 (hG.up h2 (by norm_num)) (hG.v707039 h3 h4)
  exact hG.v707039 (hG.up h1 (by norm_num)) w911673

theorem w640952 (hSK : w310776) (w181020 : w250572) : w939290 := by
  intro w825365 G G' hL hT w189426 s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T w107538 x v E₀ col hS w080602 hbs w057630 hF w319278 w489251 hD w716797
    w990074
  intro π
  have hG : w767388 G := hL.1
  obtain ⟨w395131, w890316, -, -, -, -, w875132, w065240, w912555, -⟩ := hT.1.1
  obtain ⟨hθs, w887682, hΦs, w845739, hgs, w903877⟩ := v728609 hS
  have w925897 : card E.τ ≤ s := w319278.w002935.1
  set W₀ : Base 𝒞 E.τ → E.K := w985147 w fun t l => w107538 t (w l) with w783065
  set X₀ : Base 𝒞 E.τ → F := w985147 x v with w640087
  have hspec : w440010 W₀ X₀ := w319278.w312409
  have w559697 : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun w319278.free t
  set P := aeval w (𝓗.D E₀) with w799076
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (w811814 𝓗 a₀ E₀ j q) with w948971
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.v412643 w E₀ e j with w517777
  obtain ⟨-, hL2, -, w229907⟩ := w080602 E.K w w489251
  have hA : ∀ j q, A j q = 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) (E₀ j) q.2 :=
    fun j q => w796005 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have w286148 : ∀ e (q : E.τ × 𝓗.E), 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, w517777]
    exact (w229907 _ (w574030 w w489251.1 (w107538 q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [w517777, w303889.v412643, w799076]
    · exact hL2 E₀ i j h
  have w723337 : w954254 (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (w286148 e q).symm
    rw [h]
    exact w990074
  obtain ⟨hk, σ, hμ, w441061, w759487⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag w723337
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.w324033 hn le_rfl).trans (hL.2 s)
  have w824796 : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have w585416 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, v992012 (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => w875132 E s (w (.inl c)) (w319278.w002935.2.2 (.inl c))
  choose w719490 w384712 w035439 w558496 using w585416
  obtain ⟨α, hα⟩ := w489251.2
  obtain ⟨f, hf⟩ := w716797
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (w170175 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (w170175 𝓗 a₀ E₀ col σ) = (w207319 A col σ).det := w409099 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have w759481 : ∀ i q, ∑ j, aeval W₀ (w428683 (w811814 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (w811814 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (w428683 (w811814 𝓗 a₀ E₀) col σ i j) = w428683 A col σ i j :=
      fun j => w762380 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact w441061 i q
  set w₁ := w290977 𝓗 a₀ E₀ col σ T w719490 α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [w760308, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [w760308]
    · simp only [w760308]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact w559697 t
      rw [hF]
      exact w558496 c
    · simp only [w760308]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, w854558 (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact w968506 (w319278.w002935.2.2 l) (hG.w016201 2 s)
    · have w197245 : E.w889322 (G s) fun i => w107538 t (E.y i) := by
        refine ⟨w925897.trans (hG.w016201 1 s), w925897.trans (hG.w016201 1 s), fun i => ?_⟩
        have h := (w395131 E s _ _ (w319278.w002935.2.2 l) (w319278.w002935.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show w854558 (G s) E.y (w107538 t (E.y i))
        rw [w319278.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact w065240 E (G s) (w107538 t) (w l) w197245 (w968506 (w319278.w002935.2.2 l) (hG.w016201 1 s))
  have w144120 : ∀ l, w854558 (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact w968506 (hbase l) (hG.w324033 (by norm_num) le_rfl)
    · have h := (w890316 E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => w968506 (hbase l) (hG.w324033 (by norm_num) le_rfl))
        ⟨w388306 𝓗 a₀ E₀ col σ j, w760308 𝓗 a₀ E₀ col σ T w719490 α f j, w159122 hG hS a₀ E₀ col σ hk j,
          w294983 hG hS a₀ E₀ col σ T w719490 α f hk w384712 j, hden j, by
            simp only [hw₁, w290977, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set w229600 : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with w789912
  have w083031 : W₀ ∘ w229600 = E.y := funext w559697
  set w724196 := w170175 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, w760308 𝓗 a₀ E₀ col σ T w719490 α f j
    with w203958
  have w659220 : v992012 (G^[11] s) w724196 := by
    have h1 : v992012 (G^[4] s + s + (Finset.univ : Finset (v262029 𝓗 k)).card * G^[9] s) w724196 :=
      w248387 (w248387 (w704405 hG hS a₀ E₀ col σ hk) (w903527 (hS.w382262.2.1 E₀) _))
        (w524220 Finset.univ _ fun j _ => w294983 hG hS a₀ E₀ col σ T w719490 α f hk w384712 j)
    refine w586498 h1 ?_
    rw [Finset.card_univ]
    have hc := w913862 𝓗 hG hS hk
    have h2 : card (v262029 𝓗 k) * G^[9] s ≤ G^[10] s := hG.v904578 (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.v707039 (i := 4) le_rfl (hG.w016201 4 s)) (by norm_num)
    exact hG.v707039 h3 h2
  have w767044 : aeval W₀ w724196 ≠ 0 := by
    rw [w203958, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, w152520, w252779, w387121⟩ := w912555 E (G^[11] s) (Base 𝒞 E.τ) W₀ w229600 w724196 w083031
    (fun l => w968506 (hbase l) (hG.w324033 (by norm_num) le_rfl)) w659220 w767044
  by_cases hx : aeval X₀ w724196 = 0
  · left
    refine ⟨H, w152520, w586498 w252779 ?_, w387121 F X₀ hspec hx⟩
    rw [w824796]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (w170175 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) ≠ 0 := by
    have h := hx
    rw [w203958, map_mul, map_mul, map_prod] at h
    exact h
  have w313846 : aeval X₀ (w170175 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have w612095 : ∀ j, aeval X₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := w612095 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ v262029 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (w388306 𝓗 a₀ E₀ col σ j) / aeval X₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) with w634853
  have w477194 : w440010 w₁ x' :=
    w181020 (Base 𝒞 E.τ) (v262029 𝓗 k) E.K F W₀ X₀ (w388306 𝓗 a₀ E₀ col σ) (w760308 𝓗 a₀ E₀ col σ T w719490 α f) hspec hden w612095
  have w314286 : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • w207319 A col σ := by
    ext a b
    simp [hdiag, w207319]
  have hN₀ : (Matrix.of fun a b => Sum.elim (w428683 A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (w207319 A col σ).det ^ (g - k) * P ^ k := by
    have h := w759487 (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [w314286, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have w521050 : ∀ I, aeval W₀ (w078823 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (w428683 A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => w441188 𝓗 a₀ E₀ col σ w (fun t l => w107538 t (w l)) I
  have w755951 : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have w296000 : aeval W₀ (w170175 𝓗 a₀ E₀ col σ) = (w207319 A col σ).det :=
    w409099 𝓗 a₀ E₀ col σ W₀
  let Λ := w223371 𝓗 E w w107538 a₀ E₀ col σ T w719490 α f w489251 w319278.one w559697 w319278.dual hD hμ' w759481 hunit
    fun c => ⟨w035439 c, w558496 c⟩
  have w962639 := w825365 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ v262029 𝓗 k) E.K E.τ w₁ Λ w080602 w057630
  have w516215 : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ v262029 𝓗 k) := rfl
  have w549287 : ∀ j, w₁ (.inr j) = aeval W₀ (w388306 𝓗 a₀ E₀ col σ j) / aeval W₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [w516215] at h0
    dsimp only at h0
    rw [w549287] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * w078823 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (w170175 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, w755951, w296000, w521050] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have w713276 : (w207319 A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self w713276, mul_one] at h0
    exact hD h0
  have w573381 : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have w003476 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.w849280
    omega
  have w977455 : E.w889322 (G^[11] s) w₁ := by
    refine ⟨w925897.trans (hG.w016201 11 s), ?_, fun l => w968506 (w144120 l) (hG.w324033 (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have w911673 : card (Base 𝒞 E.τ) + card (v262029 𝓗 k) ≤ G^[6] s :=
      hG.v707039 (hG.up (w361425 hG w003476 w925897) (by norm_num : 2 ≤ 5)) (w913862 𝓗 hG hS hk)
    exact hG.up w911673 (by norm_num : 6 ≤ 11)
  have w811800 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.v049081 (i := 0) w845739 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.v904578 (i := 1) (hG.v049081 (i := 0) w845739 hgs) (hΦs.trans (hG.w016201 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.v904578 (i := 1) (hr.trans (hG.w016201 1 s)) (by have := hG.v269580 s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.v904578 (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.w016201 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.v707039 h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.v707039 s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have w624511 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.v707039 s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have w886459 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.v707039 w624511 (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up w886459 (by norm_num : 6 ≤ 11)
  have w685069 := w189426 E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ v262029 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T w977455 w811800 (funext w559697) ⟨a₀, w319278.one⟩ hu w573381
    (w181351 w962639 (hG.w016201 11 s)) F x' (hF.trans (hG.w016201 11 s)) w477194
  rcases w685069 with hex | hineq
  · left
    refine w211533 hex ?_
    rw [w824796]
    exact hG' 12 (by norm_num)
  right
  have w516147 : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have w111155 : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have w769764 : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have w960908 : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (w170175 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have w263212 : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * w170175 𝓗 a₀ E₀ col σ ^ (g - k) *
        w976284 𝓗 a₀ col I - w170175 𝓗 a₀ E₀ col σ * w078823 𝓗 a₀ E₀ col σ I) = 0 := by
      have w694113 : aeval W₀ (w976284 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (w976284 𝓗 a₀ col I) = w368697 (fun e (q : E.τ × 𝓗.E) =>
            𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) e q.2) col I :=
          w295146 𝓗 a₀ col w (fun t l => w107538 t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.v137121 w a₀ (fun l => w107538 (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.v137121 w a₀ (fun l => w107538 (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact w286148 (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, w755951, w296000, w694113, w521050, ← w759487 I, sub_eq_zero]
      have w248363 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((w207319 A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * w248363
    have hrel := hspec _ w263212
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, w769764] at hrel
    have w315615 : aeval X₀ (w976284 𝓗 a₀ col I) = π I := w295146 𝓗 a₀ col x v I
    rw [w315615] at hrel
    have hN' : aeval X₀ (w078823 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (w170175 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (w170175 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff w313846, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * w078823 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (w170175 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, w769764, hN']
    field_simp <;> ring
  have w977939 : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (w170175 𝓗 a₀ E₀ col σ)) • π := funext fun I => w960908 I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx w313846)]
  have w154330 : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [w111155, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [w154330, w977939, w516147] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have w157548 : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.w016201 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [w824796]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, w157548, hC]

end w439130.w611278.w960669.w939290

namespace w439130.w611278.w960669

public theorem w824233 : w939290 :=
  w939290.w640952 w939290.w192500 w939290.w988770

end w439130.w611278.w960669
