module
public import P.M46273
public import P.M62737
public import P.M16286
public import P.M44924
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w304008

namespace w304008

theorem w765690 {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem w592472 {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : w854558 n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, w152520, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    w765690 hi w152520 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem w913582 {β w336184 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : w336184 → Ω)
    (p : w336184 → E) (e : β → w336184) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (w592256 : ∀ h : MvPolynomial w336184 ℤ, v992012 N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : w854558 n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, w152520, w954584, w387121⟩ := ha
  set w495851 := optionEquivLeft ℤ β H
  refine ⟨w495851.map (MvPolynomial.map (Int.castRingHom E)), (w468602 H a y).trans w387121, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have w262404 : w495851.leadingCoeff ≠ 0 := fun h =>
    w152520 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w808703, -⟩ := w951798 β w336184 n N 0 0
  have hb : v992012 n w495851.leadingCoeff := (w808703 H w954584).2 _
  have w369194 : v992012 N w495851.leadingCoeff := (w951798 β w336184 n N w495851.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 β w336184 N N w495851.leadingCoeff w495851.leadingCoeff
  have w179694 : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := w592256 (rename e w495851.leadingCoeff) (w994600 w369194 e) (by
    rw [aeval_rename, w179694]; exact w765690 hind w262404)
  rwa [aeval_rename, hpe] at h1

theorem w714512 {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : w854558 n y₁ a) : w854558 n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, w152520, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => w152520 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), w994600 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem w058739 {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := w671996.v259204 (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end w304008

theorem w010112 : w304008 := by
  intro G G' hG w252203 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, w531083, -, w362630, -, w875132, -⟩, -⟩ := w252203
  obtain ⟨hlt, -, -, w571671, -⟩ := w174552 G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, w723505, w217862, w789912, w240261, w592256⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have w651144 : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := w571671 _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := w571671 _ _ _ _ (by omega) le_rfl
  have w271825 : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at w723505 w592256 w651144
  rw [hm] at w651144 w271825
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := w651144
  have hmm : ∀ k, m ≤ G^[k] m := fun k => w571671 0 k m m (Nat.zero_le k) le_rfl
  have w119071 : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have w465001 : 2 * G m ≤ N := le_trans (w119071 (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, w734758, w647234, w421112⟩ := v059528 (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have w806057 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have w357609 : AlgebraicIndependent E v' := w734758.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := w734758.comp Sum.inl Sum.inl_injective
  have w807791 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have w990578 : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have w582784 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : w198150 := { K := Ω, τ := T', y := fun t => W' t, indep := w789912.1.restrictScalars (algebraMap ℚ E).injective }
  have w760712 : ∀ j, w854558 m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine w531083 B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact w968506 (Nat.le_succ _) (w240261 _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact w647234 j
  have w319388 : ∀ i, w854558 m v' (W' i) := by
    rintro (j | i)
    · exact w714512 (w760712 j)
    · rw [← hm]
      refine w531083 B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact w968506 (Nat.le_succ _) (w240261 _)
        · show w854558 (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [w806057]; exact w968506 (Nat.le_succ _) (w240261 _)
      · rw [w734758.option_iff_transcendental, Transcendental, not_not]; exact w421112 i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    w913582 W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      w592256 (w760712 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    w913582 W' (Sum.elim c x) e v' _ w806057 (by rintro (s | s) <;> rfl) w734758 (hmN 0 (by omega)) w592256 (w319388 (.inr i))
  obtain ⟨K₀, _, _, w545084, w793155, hadj, w395255, w814490⟩ := w311253 W' c x U T w357609 w217862 hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) w545084 with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have w752705 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (w291260 (algebraMap F Ω) W f).symm
  have w547309 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((w752705 f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have w428092 : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), w428092]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with w826706
  have w920957 : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have w573381 : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact w734758)
  have w641443 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := w573381.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, w854558 m v (W i) := fun i =>
    w696035 (algebraMap F Ω) (algebraMap F Ω).injective (by rw [w920957]; exact w319388 i)
  have w776178 : ∀ j, w854558 m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    w696035 (algebraMap F Ω) (algebraMap F Ω).injective (w760712 j)
  choose D hD using fun t : T => w671996.v682046 (E := ℚ) (C := F) (K := F) w573381
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ w341762 using fun t : T => w671996.v682046 (E := E) (C := K₀) (K := K₀) w395255.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have w956897 : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine w671996.w715105 (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (w592472 w641443 (w776178 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : w440010 W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← w752705, hf, map_zero]
    have h2 := w793155 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, w904699, w201816⟩ := v950857 W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, v992012 N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    w592256 h hb (w547309 h hW) (w979937 c w545084 x w814490 h hw0)
  have w925840 : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := w904699 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), v992012 N p → v992012 N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq w190203 hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff w190203, mul_comm]; exact hqa
    obtain ⟨hmem, w107972⟩ := w904699 p q (hnz q hq w190203)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, w107972]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq w190203)
  let B' : w198150 := { K := F, τ := U ⊕ T, y := v, indep := w573381 }
  have w369194 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, v992012 (G^[k] m) h → v992012 N h := fun k hk h hb =>
    (w951798 _ Unit _ _ h h).1 (hmN k hk) hb
  have w119278 : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := w875132 B' m (W i) (hsize i)
    let w070244 : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have w994600 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename w070244 Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ w070244 = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have w918091 : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, v992012 N (rename w070244 (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := w951798 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, w090667, -⟩ :=
        w951798 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact w090667 ((w951798 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 w465001 (hpd hPb o)) w070244
    have w416683 := w058739 (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' w918091
    have hB0 : aeval W (rename w070244 (pderiv none P)) ≠ 0 := by rw [w994600]; exact w918091
    have w102958 : D t (W i) = aeval W (-rename w070244 (pderiv (some (.inr t)) P)) / aeval W (rename w070244 (pderiv none P)) := by
      rw [w416683, map_neg, w994600, w994600]
    obtain ⟨hmem, w107972⟩ := w904699 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [w102958]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← w994600]; exact hspec _ (by rw [w994600]; exact hP')
    have w783849 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← w994600]; exact hnz _ (hb2 none) hB0
    have hK0 := w058739 ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (w341762 t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 w783849
    rw [w102958, w107972]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, w994600, w994600]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, w545084, D, D₀, z, ?_⟩
  refine ⟨w271825, ?_, hgen, w573381, hsize, fun t => ⟨w956897 t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, w395255, w814490,
    fun j => (w925840 (.inl j)).2, fun l => (w925840 (.inr l)).2, fun t a ha => w201816 (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => w119278 t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := w723505
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← w752705, hf, map_zero]
    have h2 := w217862 _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact w592256 h (w369194 30 (by omega) h hb) (w547309 h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, w190203, hqa⟩ := w362630 B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans w271825 (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans w271825 (hmm 25)),
        fun l => w968506 (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have w334667 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [w334667] at hp hq
    exact hquot a p q (w369194 26 (by omega) p hp) (w369194 26 (by omega) q hq) w190203 hqa

end w387988.w430892
