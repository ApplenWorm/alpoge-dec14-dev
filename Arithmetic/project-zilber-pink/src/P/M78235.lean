import P.M11647
import P.M19245
import P.M63596

set_option autoImplicit false
noncomputable section
namespace w299695.U.w825979
open w810138 MvPolynomial

variable {κ : Type} {K : Subfield ℂ}

theorem v563462 {F : Type} [Field F] [Algebra F ℂ] {P : MvPolynomial κ F} {n : ℕ} (h : P.IsHomogeneous n) (s : ℂ)
    (x : κ → ℂ) : aeval (s • x) P = s ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hm]
  ring

theorem hom (P : MvPolynomial κ K) (c : κ) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous P.totalDegree ∧
    (∀ m, Q.coeff m ∈ K) ∧ ∀ x : κ → ℂ, x c ≠ 0 → (eval x Q = 0 ↔ aeval (fun i => x i / x c) P = 0) := by
  refine ⟨map K.subtype (∑ k ∈ Finset.range (P.totalDegree + 1), X c ^ (P.totalDegree - k) * homogeneousComponent k P),
    (IsHomogeneous.sum _ _ _ fun k hk => ?_).map _, fun m => by rw [coeff_map]; exact Subtype.prop _, fun x hx => ?_⟩
  · convert (isHomogeneous_X_pow c _).mul (homogeneousComponent_isHomogeneous k P)
    exact (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)).symm
  · rw [← mul_eq_zero_iff_left (b := aeval _ P) (pow_ne_zero P.totalDegree hx)]
    refine Eq.congr_left ?_
    nth_rw 5 [← sum_homogeneousComponent P]
    rw [eval_map, show eval₂ K.subtype x = aeval x from rfl, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, aeval_X, ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hk), mul_assoc,
      ← v563462 (homogeneousComponent_isHomogeneous k P)]
    congr 3
    exact funext fun i => (mul_div_cancel₀ _ hx).symm

theorem lift {P : MvPolynomial κ ℂ} (h : ∀ m, P.coeff m ∈ K) :
    ∃ Q : MvPolynomial κ K, Q.totalDegree = P.totalDegree ∧ ∀ x, aeval x Q = eval x P := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (map K.subtype) := mem_range_map_iff_coeffs_subset.2 fun z hz =>
    let ⟨m, _, e⟩ := mem_coeffs_iff.1 hz; ⟨⟨_, h m⟩, e.symm⟩
  exact ⟨Q, by rw [totalDegree, totalDegree, support_map_of_injective _ K.subtype.injective],
    fun x => (eval_map _ _ _).symm⟩

theorem v998217 {S : Set ℂ} {x : κ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial κ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun m hm => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (SetLike.le_def.1 (pow_le_pow_right' (Submodule.one_le.2
    (Submodule.subset_span (Set.mem_insert _ _))) ((le_totalDegree hm).trans h)) ?_)
  rw [Finsupp.sum]
  induction m.support using Finset.cons_induction with
  | empty => exact Submodule.one_le.1 (pow_zero _).ge
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_insert_of_mem _ (hx i))) _) ih

theorem ev {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (y : Fin v → ℂ) (z : ℂ) :
    (finSuccEquiv K v P).eval₂ (aeval y : _ →ₐ[K] ℂ) z = aeval (Fin.cons z y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]

theorem v957260 {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (k : ℕ) :
    ((finSuccEquiv K v P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K v P).coeff k = 0
  exacts [by simp [h], le_of_add_le_left (totalDegree_coeff_finSuccEquiv_add_le P k h)]

theorem w754557 {v n : ℕ} {P : MvPolynomial (Fin (v + 1)) ℂ} (h0 : P ≠ 0) (h : P.IsHomogeneous n)
    (hK : ∀ m, P.coeff m ∈ K) : ∃ Q : MvPolynomial (Fin v) K, Q ≠ 0 ∧ Q.totalDegree ≤ n ∧
      ∀ y, aeval y Q = eval (Fin.cons 1 y) P := by
  obtain ⟨Q, w087246, w105579⟩ := lift hK
  have e : ∀ y, aeval y ((finSuccEquiv K v Q).eval 1) = eval (Fin.cons 1 y) P := fun y => by
    rw [← w105579, ← ev, Polynomial.eval₂_at_one]; rfl
  refine ⟨_, fun z => h0 ((mul_eq_zero.1 (MvPolynomial.funext fun x => ?_)).resolve_left (X_ne_zero 0)), ?_, e⟩
  · rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro hx
    have := v563462 h (x 0) (Fin.cons 1 fun i => x i.succ / x 0)
    rw [aeval_eq_eval, aeval_eq_eval, ← e, z, map_zero, mul_zero] at this
    convert this using 3
    funext i
    cases i using Fin.cases <;> simp [mul_div_cancel₀ _ hx]
  · rw [Polynomial.eval_eq_sum_range]
    exact totalDegree_finsetSum_le fun k _ => by
      rw [one_pow, mul_one]; exact (v957260 Q k).trans (w087246.trans_le h.totalDegree_le)

theorem v376620 (x : w409063) (w550863 : w526792) (w456816 : w784697) (w783067 : w814888) (nm : w902830) : w141199 := by
  classical
  rintro w779923 int - g M M' e R V V' l l' d hR w747348 w583709 w462446 hV hV' rfl w641150 hD ⟨Θ, ⟨⟨D, w810668, hΘ⟩, -⟩, ⟨τ₁, t1, t2⟩, hP⟩
  obtain ⟨w674330, w399631⟩ := int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d
  choose ι hι using w674330
  obtain ⟨a1, -, -, a2, -⟩ := x.w524808 g M _ l.1
  have sV : V' ⊆ w499241 g := let ⟨_, _, e⟩ := hV'.1; e ▸ fun _ h => h.1
  have par : ∀ W ⊆ V', ∀ τ ∈ w059429 (w006465 g M) W, ∃ τ' ∈ W, w478944 (w814753 M τ') (w814753 M τ) := by
    rintro W hW _ ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨τ, hτ, (a1 γ).1 hγ τ (sV (hW hτ))⟩
  have sub : V' ⊆ w059429 (w006465 g M) V' := fun τ h => ⟨1, one_mem _, τ, h, by
    rw [(x.w586532 g).1, show v886128 (1 : w467740 g).1 = 1 by simp [v886128], ((x.w586532 g).2.2.1 τ).1]⟩
  obtain ⟨c0, c1⟩ := Function.ne_iff.1 (a2 τ₁ (sV t1))
  obtain ⟨v, w573381⟩ : ∃ v, v = w293545 M (w059429 (w006465 g M) V') := ⟨_, rfl⟩
  have m := x.w505413 g M _ l.1
  have w456038 := x.w294458 _ _ (((F.w282834 _ _ _ _ _ m).2 c0).1 _ hV ⟨τ₁, sub t1, c1⟩).1
  rw [← (x.w602140 _ _ _ _ _ m).2 _ c0 hV ⟨τ₁, sub t1, c1⟩] at w456038
  obtain ⟨j, hj⟩ := (w456038.1 v).1 w573381.le
  have w151872 : ∀ N, Fintype.card (w529675 g N) = N ^ (2 * g) := fun N => by simp [two_mul]
  have w623347 : Fintype.card (w529675 g M) ≤ R := (w151872 M).trans_le ((Nat.pow_le_pow_left (Nat.le_of_dvd l'.1.1 d) _).trans w583709)
  have w355749 : v ≤ R := (w573381.trans_le w456038.2.1).trans w623347
  rw [← w573381] at hD
  choose e' P p1 p2 w042049 w182631 using fun c => hD (Fin.cons c0 (Fin.cons c j))
  obtain ⟨K, hK, K1, K2, w513889⟩ : ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ w882505 M' ∈ K ∧ (∀ m, Θ.coeff m ∈ K) ∧
      ∀ c m, (P c).coeff m ∈ K :=
    ⟨.closure (insert (w882505 M') (Set.range Θ.coeff ∪ ⋃ c, Set.range (P c).coeff)),
      Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le
        (Cardinal.le_aleph0_iff_set_countable.2 (((Set.countable_range _).union
          (Set.countable_iUnion fun _ => Set.countable_range _)).insert _)) le_rfl)),
      Subfield.subset_closure (.inl rfl), fun m => Subfield.subset_closure (.inr (.inl ⟨m, rfl⟩)),
      fun c m => Subfield.subset_closure (.inr (.inr (Set.mem_iUnion.2 ⟨c, m, rfl⟩)))⟩
  obtain ⟨q, w087246, w105579⟩ := (x.w508321 _ _ _ _ _ (x.w505413 g M' _ l'.1)).1 V' K hV' hK
  have q0 : w814753 M q c0 ≠ 0 := fun h => c1 (by
    simpa [hι] using (w105579 t1).2 _ ⟨1, map K.subtype (X (ι c0)), (isHomogeneous_X _ _).map _,
      fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ (by simpa [hι] using h))
  have gen : ∀ Q : MvPolynomial (w529675 g M') K, aeval (v455516 M' (ι c0) q) Q = 0 →
      ∀ τ ∈ V', w814753 M τ c0 ≠ 0 → aeval (v455516 M' (ι c0) τ) Q = 0 := fun Q h τ hτ h0 =>
    let ⟨Q', h1, h2, h3⟩ := hom Q (ι c0)
    (h3 _ (hι c0 τ ▸ h0)).1 ((w105579 hτ).2 _ ⟨_, Q', h1, h2, rfl⟩ ((h3 _ (hι c0 q ▸ q0)).2 h))
  have rr : ∀ τ, v455516 M' (ι c0) τ ∘ ι ∘ j = v455516 M c0 τ ∘ j := fun τ => funext fun i => by simp [v455516, hι]
  have w398963 : ∀ N (c : w529675 g N) τ, v455516 N c τ = (w814753 N τ c)⁻¹ • w814753 N τ := fun _ _ _ =>
    funext fun _ => div_eq_inv_mul _ _
  have ind : ∀ Q : MvPolynomial (Fin v) K, aeval (v455516 M c0 q ∘ j) Q = 0 → Q = 0 := fun Q h =>
    map_injective _ K.subtype.injective ((hj _ (by
      rintro _ ⟨τ, ⟨h1, h2⟩, rfl⟩
      obtain ⟨τ', h3, s, s0, h4⟩ := par _ le_rfl τ h1
      have := gen (rename (ι ∘ j) Q) (by rwa [aeval_rename, rr]) τ' h3 fun z => h2 (by simp [h4, z])
      rw [aeval_rename, rr] at this
      rw [aeval_rename, show F.v343061 (w814753 M) c0 τ = v455516 M c0 τ' from funext fun c => by
        simp [F.v343061, v455516, h4, mul_div_mul_left _ _ s0]]
      exact (eval_map _ _ _).trans this)).trans (map_zero _).symm)
  have g1 := ((w779923 K _ 1 v e).2 ((w779923 K ∅ 1 v e).1 (Finset.univ.image (v455516 M c0 q ∘ j))
    (Finset.card_image_le.trans (by simp)))).2.1 (Finset.univ.image (v455516 M c0 q)) (by
      simp only [Finset.forall_mem_image]
      intro c _
      obtain ⟨n, n1, w570428⟩ := (w042049 c).1
      obtain ⟨Q, h1, h2, h3⟩ := w754557 (p2 c) w570428 (w513889 c)
      replace h2 := h2.trans (n1.trans (Nat.cast_le.1 (p1 c)))
      refine ⟨(finSuccEquiv K v Q).map (aeval (v455516 M c0 q ∘ j) : _ →ₐ[K] ℂ), (Polynomial.map_ne_zero_iff
        ((injective_iff_map_eq_zero _).2 ind)).2 (by simpa using h1), Polynomial.natDegree_map_le.trans
        ((natDegree_finSuccEquiv Q).trans_le ((degreeOf_le_totalDegree _ _).trans h2)), ?_, fun k => ?_⟩
      · have := v563462 w570428 (w814753 M q c0)⁻¹ (w814753 M q ∘ Fin.cons c0 (Fin.cons c j))
        rw [aeval_eq_eval, aeval_eq_eval, w182631 c q (sub w087246), mul_zero] at this
        rw [Polynomial.eval_map, ev, h3, ← this]
        congr 2
        funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [w398963, q0]
      · rw [Polynomial.coeff_map]
        exact v998217 (by simp) ((v957260 Q k).trans h2))
  have g2 := ((w779923 K _ _ v 3).2 g1).2.2.1 (Finset.univ.image (v455516 M' (ι c0) q)) (by
    simp only [Finset.forall_mem_image]
    intro c _
    obtain ⟨k, a, b, h⟩ := w399631 c
    have : v455516 M' (ι c0) q c ^ 4 = ∑ m, (⟨_, K1⟩ ^ k m / 2 ^ g : K) •
        (v455516 M c0 q (b m) ^ 3 * v455516 M' (ι c0) q (a m)) := by
      rw [v455516, div_pow, eq_div_of_mul_eq (pow_ne_zero g two_ne_zero) ((mul_comm _ _).trans (h q (sV w087246))),
        Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, map_div₀, map_pow, map_pow, map_ofNat, v455516, v455516, hι c0]
      change _ = w882505 M' ^ _ / _ * _
      ring
    rw [this]
    exact sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _
      (Submodule.subset_span (by simp)) _) (Submodule.subset_span (by simp))))
  obtain ⟨T, T1, w074002⟩ := lift K2
  have w561525 : ∀ τ, aeval (v455516 M' (ι c0) τ) T = (w814753 M τ c0)⁻¹ ^ D * eval (w814753 M' τ) Θ := fun τ => by
    rw [w074002, w398963, ← hι]; exact v563462 hΘ _ _
  obtain ⟨Q, w828684, w413276, w565278⟩ := ((w779923 K _ _ v R).2 g2).2.2.2
    (Fin.cons (aeval (v455516 M' (ι c0) q) T) (v455516 M c0 q ∘ j)) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact v998217 (by simp) (T1.trans_le (hΘ.totalDegree_le.trans w810668))
      · rw [Fin.cons_succ, ← aeval_X (R := K) (v455516 M c0 q ∘ j) i]
        exact v998217 (by simp) ((totalDegree_X _).trans_le (le_trans (by norm_num) hR))
  obtain ⟨G, w979360, G2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (finSuccEquiv K v Q)
    (by simpa using w828684) 0
  rw [map_zero, sub_zero] at w979360 G2
  have w792351 := (v957260 Q (0 + (finSuccEquiv K v Q).rootMultiplicity 0)).trans w413276
  nth_rw 1 [w979360] at w792351
  rw [Polynomial.coeff_X_pow_mul] at w792351
  rw [← ev, w979360, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at w565278
  have w172155 : ∀ τ, aeval (v455516 M' (ι c0) τ) (G.eval₂ (rename (ι ∘ j) : _ →ₐ[K] _) T) =
      G.eval₂ (aeval (v455516 M c0 τ ∘ j) : _ →ₐ[K] ℂ) (aeval (v455516 M' (ι c0) τ) T) := fun τ =>
    (Polynomial.hom_eval₂ G _ (aeval (v455516 M' (ι c0) τ) : _ →ₐ[K] ℂ).toRingHom T).trans
      (congrArg (G.eval₂ · _) (RingHom.ext fun p => (aeval_rename _ _ p).trans (by rw [rr]; rfl)))
  have w557516 := gen _ ((w172155 q).trans ((mul_eq_zero.1 w565278).resolve_left (pow_ne_zero _ fun h => mul_ne_zero
    (pow_ne_zero D (inv_ne_zero c1)) t2 ((w561525 τ₁).symm.trans (gen T h τ₁ t1 c1)))))
  obtain ⟨H, H1, -, H2⟩ := hom (rename j (G.coeff 0)) c0
  replace H1 := H1.mul (isHomogeneous_X ℂ c0)
  refine ⟨_, ⟨⟨_, (Nat.succ_le_succ ((totalDegree_rename_le _ _).trans w792351)).trans (w938564 hR ?_), H1⟩,
    fun _ => trivial⟩, ⟨q, sub w087246, ?_⟩, fun W hW w247127 w187560 τ hτ => ?_⟩
  · have : (Finset.univ.image (v455516 M c0 q)).card ≤ R := Finset.card_image_le.trans w623347
    have : (Finset.univ.image (v455516 M' (ι c0) q)).card ≤ R := Finset.card_image_le.trans ((w151872 M').trans_le w583709)
    have := le_refl R
    rw [Nat.succ_eq_add_one]
    repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775
  · rw [map_mul, eval_X]
    exact mul_ne_zero (fun h => G2 (Polynomial.X_dvd_iff.2 (ind _ ((aeval_rename _ _ _).symm.trans
      ((H2 _ q0).1 h))))) q0
  obtain ⟨W', u1, w780697, rfl, -, w991243⟩ := w231670.w870516 x w550863 w456816 w783067 nm int l l' d hW (.inl hV'.1) w247127
  obtain ⟨τ', h3, s, -, h4⟩ := par _ w780697 τ hτ
  refine (h4 ▸ v563462 H1 s (w814753 M τ')).trans (mul_eq_zero_of_right _ ?_)
  rw [map_mul, aeval_X, mul_eq_zero, or_iff_not_imp_right]
  refine fun h0 => (H2 _ h0).2 ((aeval_rename _ _ _).trans ?_)
  have := w557516 τ' (w780697 h3) h0
  rwa [w172155, w561525, hP W' u1 w780697 (w991243.trans_lt (w187560.trans_eq w641150.symm)) τ' h3, mul_zero, Polynomial.eval₂_at_zero] at this

end w299695.U.w825979
