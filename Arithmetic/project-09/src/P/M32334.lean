module
public import P.M65741
public import P.M35996
public import P.M64585

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open w351061 w439130.V.w618655 w439130.V.v651840 w439130.V.v651840.v661921 w439130.V.w564828 w850248 w088180.v249888
open w439130.V.w564828.w501200.v349236 (w027745 w175385 w371258)
open w439130.V.w564828.w501200.w249883 (w562978 w555971)

theorem w643298 : w911939 := by
  intro dual ext lift w814347 G G' hL hS hC hE hV X g b J ξ D t hR w240475 w559697 hξ ht ht' w
  classical
  obtain ⟨hAdd, w890316, -, -, -, -, -, w188932, -⟩ := hS
  have hG : w767388 G := hL.1
  obtain ⟨w240261, -, -, hgen⟩ := hR
  let E₀ : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := w240261.indep }
  have hcard := w240261.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have w529691 : IsTranscendenceBasis X.κ ξ :=
    (w555971 X.κ w240475).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have w571671 : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have w378092 : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.w324033 h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → w854558 (G^[k] g) X.y x → w854558 (G^[k'] g) X.y x :=
    fun h hx => w968506 (w378092 h) hx
  have w279884 : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → w854558 (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (w968506 (hL.le le_rfl hk) hx)
  have w579418 : ∀ {k : ℕ}, 1 ≤ k → w854558 (G^[k] g) X.y 0 := fun hk =>
    w568469 ((show 1 ≤ G^[1] g from (hG.w188650 g).trans' (by omega)).trans (w378092 hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, w854558 (G^[k] g) X.y x → w854558 (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [w571671] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, w854558 (G^[k] g) X.y x → w854558 (G^[k] g) X.y x' →
      w854558 (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [w571671] at h
  have w157548 : ∀ {k : ℕ} {x x' : X.K}, w854558 (G^[k] g) X.y x → w854558 (G^[k] g) X.y x' →
      w854558 (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have w215061 : ∀ j i, w854558 (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [w240261.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change w854558 _ _ (D j (X.c (X.j k)))
      rw [w240475.1 j _ hc]
      exact w579418 le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (w559697.2.2 j i)
  have w252782 : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → w854558 (G^[k] g) X.y x →
      w854558 (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := w188932 E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.w016201 k g), hyg.trans (hG.w016201 k g),
      fun i => hmono hk (w215061 j i)⟩ hx
    rwa [w571671] at h
  have w083319 : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, w854558 (G^[1] g) X.y (u k)) →
      w854558 (G^[5] g) X.y (w693344 (D ∘ B) u) := by
    intro u B hu
    have w023342 : ∀ a i, w854558 (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      w157548 (w252782 (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (w890316 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.w016201 4 g))) fun a i => w023342 a i
    rwa [w571671] at h
  obtain ⟨w136883, w622310⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.w016201 1 g))
  have w704948 : {f : X.K | f ∈ w603589 X.κ t ∧ f ≠ 0 ∧ w854558 (G^[1] g) X.y f}.Finite :=
    w136883.subset fun f hf => hf.2.2
  let w555031 : Finset X.K := w704948.toFinset
  have w707629 : ∀ f, f ∈ w555031 ↔ f ∈ w603589 X.κ t ∧ f ≠ 0 ∧ w854558 (G^[1] g) X.y f := fun f =>
    w704948.mem_toFinset
  have w608161 : Fintype.card w555031 ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ w704948, ← w571671]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) w136883).trans w622310
  have w846707 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, w693344 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨w053045, w904032, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨w193564, w850485⟩ := dual X.K X.κ w053045 Subtype.val hBs
    have w378312 : ∀ k l, w193564 ⟨t k, w904032 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := w850485.2 ⟨t k, w904032 ⟨k, rfl⟩⟩ ⟨t l, w904032 ⟨l, rfl⟩⟩
      by_cases w794563 : k = l
      · subst w794563
        simpa using h
      · have w713276 : (⟨t k, w904032 ⟨k, rfl⟩⟩ : w053045) ≠ ⟨t l, w904032 ⟨l, rfl⟩⟩ :=
          fun e => w794563 (ht.injective (congrArg Subtype.val e))
        simpa [w794563, w713276] using h
    have h := w801863 X.κ ext w529691 w240475 (L := X.K) (fun k => w193564 ⟨t k, w904032 ⟨k, rfl⟩⟩)
      (fun k => w850485.1 _) t
    have hdiag : (Matrix.of fun a i => w193564 ⟨t a, w904032 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, w378312, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (w846707 i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have w098198 : ∀ k, t k ∈ w555031 := fun k => (w707629 _).2 ⟨(le_sup_right : _ ≤ w603589 X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), w846707 k, hmono (Nat.zero_le 1) (ht' k)⟩
  have w219721 : ∀ u : Fin b → X.K, (∀ k, u k ∈ w555031) →
      w693344 (D ∘ B₀) u ∈ X.z.A ∧ (w693344 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := w083319 u B₀ fun k => ((w707629 _).1 (hu k)).2.2
    ⟨w279884 (by norm_num) h, w279884 (by norm_num) (hinv h)⟩
  let w957165 : (Fin b → w555031) → ℚ := fun σ => X.z.val (w693344 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : w957165 ≠ 0 := by
    intro h
    exact v422543 X.z (w219721 t w098198).1 (w219721 t w098198).2 hB₀ (congrFun h fun k => ⟨t k, w098198 k⟩)
  obtain ⟨σ, w732630, hσ⟩ := w814347 ℚ w555031 (w027745 w) b (fun f => X.z.val (f : X.K)) w957165 hj
  let w786875 : Fin b → X.K := fun k => (σ k : X.K)
  have w798861 : ∀ k, w786875 k ∈ w555031 := fun k => (σ k).2
  have w551961 : ∀ k, w786875 k ≠ 0 := fun k => ((w707629 _).1 (w798861 k)).2.1
  have w500772 : ∀ a (f : w555031), (fun k => (Function.update σ a f k : X.K)) = Function.update w786875 a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [w786875]
    · simp [w786875, Function.update_of_ne hk]
  have w953108 : ∀ a (f : w555031) k, Function.update w786875 a (f : X.K) k ∈ w555031 := by
    intro a f k
    rw [← w500772]
    exact (Function.update σ a f k).2
  have w146167 : w693344 (D ∘ B₀) w786875 ≠ 0 := fun h => w732630 (by
    change X.z.val (w693344 (D ∘ B₀) w786875) = 0
    rw [h, v767216])
  let r : Fin b → w555031 → X.K := fun a f => w693344 (D ∘ B₀) (Function.update w786875 a (f : X.K)) / w693344 (D ∘ B₀) w786875
  have w925727 : ∀ a f, w854558 (G^[7] g) X.y (r a f) := fun a f =>
    w157548 (w083319 _ B₀ fun k => ((w707629 _).1 (w953108 a f k)).2.2) (w083319 w786875 B₀ fun k => ((w707629 _).1 (w798861 k)).2.2)
  have w801573 : ∀ a f, w027745 w (X.z.val (r a f)) =
      w027745 w (w957165 (Function.update σ a f)) / w027745 w (w957165 σ) := by
    intro a f
    rw [v834441 X.z (w219721 _ (w953108 a f)).1 (w219721 w786875 w798861).1 (w219721 w786875 w798861).2, map_div₀]
    simp only [w957165, w500772]
    rfl
  have w627612 : 0 < w027745 w (w957165 σ) := (w027745 w).pos w732630
  have w858070 : ∀ a f, w027745 w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [w801573, div_le_one w627612]
    exact (hσ a f).1
  have w581739 : ∀ a (f : w555031), w027745 w (X.z.val (f : X.K)) = 1 → w027745 w (X.z.val (w786875 a)) ≠ 1 →
      w027745 w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [w801573, div_lt_one w627612]
    exact (hσ a f).2 h1 h2
  let w056814 : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (w786875 i) / w786875 i
  let w516666 : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, w056814⁻¹ a c • D (B₀ c)
  have w730030 : ∀ a y, w516666 a y / y = w693344 (D ∘ B₀) (Function.update w786875 a y) / w693344 (D ∘ B₀) w786875 := by
    intro a y
    have h1 : w516666 a y / y = Matrix.mulVec w056814⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [w516666, w562978, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [w693344]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [w056814]
    · simp [hi, w056814]
  have w034317 : ∀ a, ∀ x ∈ X.κ, w516666 a x = 0 := by
    intro a x hx
    simp only [w516666, w562978]
    exact Finset.sum_eq_zero fun c _ => by rw [w240475.1 _ x hx, mul_zero]
  have w201123 : ∀ a i, w516666 a (w786875 i) = if a = i then w786875 i else 0 := by
    intro a i
    have h := w730030 a (w786875 i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self w146167] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (w551961 a)).1 h
    · have hz : w693344 (D ∘ B₀) (Function.update w786875 a (w786875 i)) = 0 := by
        simp only [w693344]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (w551961 i)
  choose w806956 w866059 using fun a => lift X.K (w516666 a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have w649605 : gen c' = (w603589 X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [w603589, w240261.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have w861131 : ∀ y ∈ w603589 X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [w649605]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have w618438 : ∀ f ∈ gen c', ∃ f' ∈ w603589 X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [w649605] at hf
    exact (IntermediateField.mem_map _).1 hf
  let w446238 : w198150 :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := w240261.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed w446238.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have w316057 : ∀ {k : ℕ} {x : X.K}, w854558 k w446238.y (algebraMap X.K M x) ↔ w854558 k X.y x :=
    w840283 (algebraMap X.K M) (algebraMap X.K M).injective
  have w977455 : w446238.w889322 g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => w316057.2 (by
    cases o with
    | inl k => exact w240261.size.1 k
    | inr k => exact ht' k)⟩
  have w359813 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : w555031), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (w693344 (D ∘ B) w786875))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (w693344 (D ∘ B) w786875)) := by
    intro O hQ S hr
    have hbound : ∀ a, w014991 w446238 O (S a) (w806956 a) (gen c') (G g) := by
      intro a f hf w596599
      obtain ⟨f', hf', rfl⟩ := w618438 f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have w152198 : f' ∈ w555031 := (w707629 f').2 ⟨hf', h0, w316057.1 w596599⟩
        have heq : w806956 a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', w152198⟩) := by
          rw [w866059, ← map_div₀, w730030]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', w152198⟩).1
        · rw [heq]
          exact (hr a ⟨f', w152198⟩).2 hs hu
    choose D'' w763468 w700477 using fun a => hE w446238 O g (X.γ ⊕ Fin b) c' hQ w977455 (S a) (w806956 a) (hbound a)
    refine w552734 X.κ ext w529691 w240475 O w786875 w551961 S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [w763468 a _ (w861131 x ((le_sup_left : X.κ ≤ w603589 X.κ t) hx)), w866059, w034317 a x hx, map_zero]
    · rw [w763468 a _ (w861131 _ ((w707629 _).1 (w798861 i)).1), w866059, w201123]
      split_ifs <;> simp
    · exact w700477 a _ (Set.mem_univ _) (w316057.2 (hξ j))
  have w042995 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, w854558 (G^[7] g) X.y (a i)) → E₀.w889322 (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.w016201 7 g), hc, hs⟩
  have w568529 : Fintype.card (Fin b × w555031) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.v904578 (hbs.trans (hsg.trans (hG.w016201 2 g))) w608161
  have w132578 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.v049081 (i := 0) hsg (hbs.trans hsg)
  have w377624 : ∀ B : Fin b → Fin X.s, w854558 (G^[7] g) X.y (w693344 (D ∘ B) w786875) := fun B =>
    hmono (by norm_num) (w083319 w786875 B fun k => ((w707629 _).1 (w798861 k)).2.2)
  have w340209 : w845992 (G (G^[7] g)) E₀.y X.z := fun f hf => w279884 (k := 8) (by norm_num) (by rwa [w571671] at hf)
  obtain ⟨N, w729679, w128625, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × w555031) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => w693344 (D ∘ B) w786875) (w042995 _ (w568529.trans (w378092 (by norm_num))) fun p => w925727 p.1 p.2)
    (w042995 _ (w132578.trans (w378092 (by norm_num))) w377624)
    (fun O hQ hO => (w359813 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (w027745 w) w340209 fun p => w858070 p.1 p.2
  simp only [w175385] at hB₁
  have w732275 : (1 : ℝ) ≤ G' g := by
    have h := (hG.w877084 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have w865900 : 1 ≤ (G' g : ℝ) * w440787 w (X.z.val (w693344 (D ∘ B₁) w786875)) := by
    have w721173 : w542240 (w027745 w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ w542240 (w027745 w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.w188650 (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold w542240
      split_ifs <;> constructor <;> linarith
    have w728137 : (N : ℝ) * w542240 (w027745 w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.v904578 (i := 8) (w571671 7 ▸ w729679) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have w376869 : (G (G^[7] g) : ℝ) = G^[8] g := by rw [w571671]
      calc (N : ℝ) * w542240 (w027745 w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left w721173.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [w376869]
        _ ≤ G' g := h'
    have h1 := w332499 w128625 w
    have hj0 := w371258 w (X.z.val (w693344 (D ∘ B₁) w786875))
    calc (1 : ℝ) ≤ N * w440787 w N := h1
      _ ≤ N * (w542240 (w027745 w) (G (G^[7] g) : ℝ) * w440787 w (X.z.val (w693344 (D ∘ B₁) w786875))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * w542240 (w027745 w) (G (G^[7] g) : ℝ) * w440787 w (X.z.val (w693344 (D ∘ B₁) w786875)) := by ring
      _ ≤ G' g * w440787 w (X.z.val (w693344 (D ∘ B₁) w786875)) := mul_le_mul_of_nonneg_right w728137 hj0
  have w990451 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ w440787 w (X.z.val (w693344 (D ∘ B₁) w786875)) := by
    intro q hw hq
    subst hw
    have w854262 : N < q := lt_of_le_of_lt (by rw [w571671] at w729679; exact hL.le w729679 (by norm_num)) hq
    rw [show w542240 (w027745 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [w542240, w842054 q], one_mul,
      w872203 w128625 w854262] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, w440787 w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, w440787 w (X.z.val (w693344 (D ∘ B) w786875)) ≤ 1) →
      ∀ a₀, w440787 w (X.z.val (w786875 a₀)) ≠ 1 → False := by
    intro q hw hq w957550 w813916 a₀ ha₀
    have w892859 : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨w279884 (k := 0) (by norm_num) (hξ j), w279884 (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have w891393 : ∀ f : w555031, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((w707629 _).1 f.2).2.2
      ⟨w279884 (by norm_num) h, w279884 (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × w555031) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => w693344 (D ∘ B) w786875)
    let b₂ : (Fin b × w555031) ⊕ w555031 → X.K :=
      Sum.elim (fun p => if w440787 w (X.z.val (w786875 p.1)) ≠ 1 ∧ w440787 w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if w440787 w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < w440787 w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have w970366 : Fintype.card ((Fin b × w555031) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have w874173 : X.s ≤ G^[3] g := hsg.trans (hG.w016201 3 g)
      exact (hG.v707039 (w568529.trans (w378092 (by norm_num))) (hG.v707039 (hG.v707039 w874173 w874173)
        (w132578.trans (w378092 (by norm_num))))).trans (w378092 (by norm_num))
    have w536415 : Fintype.card ((Fin b × w555031) ⊕ w555031) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.v707039 w568529 (w608161.trans (w378092 (by norm_num)))).trans (w378092 (by norm_num))
    have hsA : ∀ i, w854558 (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact w925727 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact w377624 B
    have hsB : ∀ i, w854558 (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change w854558 _ _ (ite _ _ _)
        split_ifs
        · exact w925727 a f
        · exact w579418 (by norm_num)
      · have h := ((w707629 _).1 f.2).2.2
        change w854558 _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact w579418 (by norm_num)
    have w957405 : ∀ i, w027745 w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact w858070 a f
      · exact (w957550 j).le
      · change w440787 w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [v122144 X.z (w892859 j).1 (w892859 j).2, ← w175385, map_inv₀, w175385, w957550 j, inv_one]
      · exact w813916 B
    have w107972 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : w555031, O.valuation (algebraMap X.K M f) = 1 → w440787 w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra w713276
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne w713276 with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have w509855 : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (w529691.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (w529691.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (w359813 O hQ (fun a => w440787 w (X.z.val (w786875 a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ w509855
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, w982266, w798220, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (w042995 _ w970366 hsA) (w042995 _ w536415 hsB) w107972
      ℚ X.z (w027745 w) w340209 w957405
    subst hw
    have w854262 : N₂ < q := lt_of_le_of_lt (by rw [w571671] at w982266; exact hL.le w982266 (by norm_num)) hq
    rw [show w542240 (w027745 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [w542240, w842054 q], one_mul,
      w175385, w872203 w798220 w854262, w175385] at hk
    have w740289 : w440787 (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change w440787 _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact w581739 a f hc.2 hc.1
        · rw [v767216]
          simp [w440787]
      · change w440787 _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [v122144 X.z (w891393 f).1 (w891393 f).2, ← w175385, map_inv₀, w175385]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [v767216]
          simp [w440787]
    exact not_le.2 w740289 hk
  have w855932 : ∀ k, w786875 k ∈ w603589 X.κ t ∧ w854558 (G' g) X.y (w786875 k) := fun k =>
    ⟨((w707629 _).1 (w798861 k)).1, w968506 (hL.le le_rfl (by norm_num)) ((w707629 _).1 (w798861 k)).2.2⟩
  by_cases w869464 : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, w440787 w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < w440787 w (X.z.val (w693344 (D ∘ B) w786875))
  · obtain ⟨q, hw, hq, w957550, B, hB⟩ := w869464
    exact ⟨w786875, B, w855932, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨w786875, B₁, w855932, w865900, fun q hw hq => ⟨w990451 q hw hq, fun w957550 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq w957550 (fun B => not_lt.1 fun h => w869464 ⟨q, hw, hq, w957550, B, h⟩) a₀ ha₀

end w439130.V.w214750.v518328
