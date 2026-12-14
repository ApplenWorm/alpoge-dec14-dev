import P.M34215
import P.M72279
set_option autoImplicit false

namespace w858682.w652122
open MvPolynomial IntermediateField w955610 w955610.w496948 E291425 w740347 w740347.w761908 w456828
attribute [local irreducible] w456828.w731930

theorem w225675 (w768951 : w852311) (cut : w602770) : w876214 := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra w687479 L) (x : Fin (M + 1) → L),
      w001567 w687479 x = D.I ∧ Top w687479 x := by
    obtain ⟨L, _, _, x, hx, -⟩ := w278811 D.I D.prime
    exact ⟨_, _, _, _, w628611.trans hx, w432227⟩
  obtain ⟨e, he, Δ, w024994, hΔ, cn⟩ := w768951 M κ δ D k G ok
  replace cn : ∀ a ∈ B w687479 x 1, ∃ A : w387038 M w687479, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((v013735.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (w560616 1 0 ((Le.v570375 (w718892 0)).add (Le.v570375 (w718892 0)))) hG
  have w570428 : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (w560616 3 20 ((Le.v570375 (w161764 he)).add
    (((Le.v570375 (w161764 he)).add Le.v952775).mul ((Le.v570375 (w718892 20)).add Le.v952775)))) hG
  have n0 := w570428 0 G'.zero_le
  have hh : Hom (w001567 w687479 x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, w001567 w687479 x ≤ w001567 w687479 p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : w687479 ≃+* w687479) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => w041353.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => w024994 (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : w387038 M w687479), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ w820043 x p → c ≠ 0 := fun b d n A w277002 hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim w024994 fun m =>
      mul_ne_zero (pow_ne_zero d d0) w277002 (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ w820043 x p := mul_mem (pow_mem (w601054 w284150 Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact w731348 (hY p hp) (w601054 w284150 A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B w687479 x 1, ∃ c, (b, c) ∈ w820043 x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨w024994, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : w480226 M, w001567 w687479 x ≤ w001567 w687479 v → v987712 D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg w687479 (w387038 M w687479 ⧸ w001567 w687479 x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have w613781 := v798554 hh x0 D.w169362 nd
  obtain ⟨φ, hφ⟩ := h.w836074 (y := v987712 D.F x) (w770325 (fun i => IsIntegral.of_pow (by omega) (w553843 (w613781 i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := w641148 (B w687479 x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B w687479 x 1) → (∀ j, φ (u j) ∈ Submodule.span w687479 (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => w042754 (Submodule.subset_span ⟨i, rfl⟩)) fun i => w678725.2 ⟨_, D.w169362 i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite w687479 (B w687479 x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := v761929 V (fun p hp b hb => val p hp b (v1 hb)) fun b hb w277002 =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A w277002 a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, w784294⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have w220070 : ∀ j, w j ∈ V := fun j => w784294 ▸ (β j).2
  have hw : ∀ j, w j ∈ B w687479 x 1 := fun j => v1 (w220070 j)
  have sp : V ≤ Submodule.span w687479 (Set.range w) := by
    rw [w784294, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent w687479 w := w784294 ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => w678725.1 (pow_le_pow_left' sp δ (v2 ⟨w j, w220070 j, rfl⟩))
  replace eg : ∀ j, φ (w j) = v987712 g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have w674330 : ∀ i, IsIntegral (Algebra.adjoin w687479 (Set.range w)) (x i) := fun i => w245212 (Algebra.span_le_adjoin w687479 _ (sp (xV i)))
  have step : ∀ (v : w480226 M) z, w001567 w687479 (Sum.elim x w) ≤ w001567 w687479 (Sum.elim v z) →
      w001567 w687479 (Sum.elim x w) ≤ w001567 w687479 (Sum.elim (v987712 D.F v) (v987712 g z)) := fun v z w573381 => by
    convert w462897 w573381 φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, v987712, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, v987712, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : w480226 M) z (c : w687479), c ≠ 0 → w001567 w687479 (Sum.elim x w) ≤ w001567 w687479 (Sum.elim v z) →
      w001567 w687479 (Sum.elim x w) ≤ w001567 w687479 (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc w573381 => by
    obtain ⟨s, s1⟩ := h.v563462 hh hc
    have s2 := fun j => h.w218523 hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert w462897 w573381 s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := v288850 fun j => w553843 (hw j)
  have hψ : ∀ τ : w687479 ≃+* w687479, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : w687479, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ w001567 w687479 w := fun τ => by
    obtain ⟨ψ, w747348⟩ := h.lift ((aeval x : w387038 M w687479 →ₐ[w687479] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := w670872 ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (w670872 ok (by omega) τ (hx.le a))⟩
    replace w747348 : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := w747348
    have w462446 : ∀ c, ψ (algebraMap w687479 L c) = algebraMap w687479 L (τ.toRingHom c) := fun c => by simpa using w747348 (C c)
    have w810668 : ∀ i, ψ (x i) = x i := fun i => by simpa using w747348 (X i)
    obtain ⟨u, hu⟩ := v224228 h hh hl φ _ ψ w462446 w810668 (fun i O hO => by rw [hφ]; exact w115512 O hO x (D.w169362 i))
      (by rw [funext hφ]; exact w613781) fun i i' => by
        have c2 := hx.ge (den ok ((((D.w169362 i).map τ.toRingHom).mul (D.w169362 i')).sub (((D.w169362 i').map τ.toRingHom).mul (D.w169362 i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.w006465 p (D.v034485 G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have w485701 := fx _ hc τ i
            have w531433 := fx _ hc τ i'
            simp only [map_sub, map_mul, ← w144029 τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), v987712, Pi.smul_apply,
              smul_eq_mul] at w485701 w531433 ⊢
            linear_combination aeval p (D.F i') * w485701 - aeval p (D.F i) * w531433)
        rw [w780236, map_sub, map_mul, map_mul, ← w747348, ← w747348, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := w432120 ψ (fun c => ⟨_, w462446 c⟩) x0 (hw j)
      rwa [funext w810668] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (w678725.2 ⟨_, (hg j).map _, (w144029 _ ψ w462446 (fun _ => rfl) _).symm⟩)
    have w583709 : ∀ j, ψ (w j) = w j := fun j => by
      subst w784294
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (w731348 (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (w201548 _ ψ w747348 (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, w747348, w583709, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [w583709, eg] at this
    rw [w780236, map_sub, map_smul, ← w144029 _ ψ w462446 w583709, sub_eq_zero]
    exact this
  have hw' := w483185 h hh hl (r := 0) hw
  have mp : ∀ P ∈ w001567 w687479 w, bind₁ g P ∈ w001567 w687479 w := fun P hP => by
    rw [w780236, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      w780236.1 hP, map_zero]
  have w258507 : ∀ z : w480226 N, w001567 w687479 w ≤ w001567 w687479 z → v987712 g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := w185338 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [w674330 i, w245212 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := w780236.1 (u1 (x := rename Sum.inl P) (w780236.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (sp (xV i))
        have := w780236.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (w780236.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : w687479)).infinite_compl.image (smul_left_injective w687479 a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have w074350 : N + 1 ≤ T 23 k := by
    have := v728609 (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft w687479 _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (w560616 3 20 ((Le.v570375 (w718892 20)).pow ((Le.v570375 he).add Le.v952775)))
  refine ⟨N, ⟨two, D.pos, w001567 w687479 w, RingHom.ker_isPrime _, hw', (le_antisymm (w781881 fun j => w553843 (hw j)) (w781881 w674330)).trans dim,
    g, hg, mp, w258507⟩, ⟨w560616 1 23 ((Le.v570375 (Nat.le_of_succ_le w074350)).add (Le.v570375 (w718892 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' w247127 w187560 a ha => ?_⟩
  · obtain ⟨I, f⟩ := w331580 (R := T 23 k) (w718892 23) (fun _ m => m.2.trans (w433651 _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (w560616 1 20 ((Le.v570375 he).add Le.v952775))) ((Fintype.card_fin _).trans_le (w718892 23)) ((Fintype.card_fin _).trans_le w074350)
    have u1 := w835049 hw' (fun _ _ h _ => h) (aeval x Δ)
    have w780697 := w835049 (w483185 h hh hl (w := fun j => aeval x (A j)) fun j O hO => w115512 O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at w780697
    exact u1.trans (cut w687479 L _ _ _ _ _ f w687479 z fun P m d => hz P (w780697 m) (d.trans (w161764 (w938509 (w938509 le_rfl)))))
  · have a0 : v987712 g z ≠ 0 := fun h => hz.1 (w258507 z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, w835049 hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => w041353.2 fun τ => ?_, w812906.v665726⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := w780236.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← w144029 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => w041353.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X w687479 0)
    obtain ⟨τ, _, c, -, fb⟩ := w624930.v892529 (w001567 w687479 (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := w858682.G.w800715 (w483185 h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (v879065.w530251 O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring w687479).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (w570428 d ld)
      (by rw [aeval_bind₁, ← funext eA, v526583 hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have w560602 := a2 _ (w601054 a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at w560602
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, w560602.2⟩, w334399 (hY p hp.1) a1, fun j => w041353.2 fun τ => ?_, (hp.1.2.2.2.mono ((w718892 60).trans hG)).map step
      (fun v z m => (v514832.w569644 (Sum.elim v z) Sum.inr).trans (hC _ m)) (w334399 (hY p hp.1) (by rintro (i | j); exacts [w284150 i, a1 j]))⟩, w560602.1⟩
    obtain ⟨ψ, w747348, w583709, -⟩ := hψ τ
    exact w731348 (hY p hp.1) (w583709 j ▸ w201548 _ ψ w747348 (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [w780236] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (v013735.2 ty).w836074 (y := w) hy.symm
    have w253539 : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := v013735.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := w432120 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) w253539 (s := b) (j := 1) fun O h => (w247127 b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact w503114 hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, w187560 ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun w687479).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end w858682.w652122
