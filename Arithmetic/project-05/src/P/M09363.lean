module

public import P.M17209

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open MvPolynomial NumberField Module w439130.V.w618655 w351061 w552718

private theorem w086877 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (w960514 : w892421) (hS : w924231)
    (hR : w613402) (w875129 : w330179) {G : ℕ → ℕ} (hG : w767388 G)
    (w712974 : v074912.v602443 G) (w208019 : w713249 G) (w833823 : w056610.w910345 G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, w854558 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, w913216 g w (f i)) (w619423 : w736076 k m (fun l => w (T l)) f)
    (w909316 : w502629 k K n) (w802162 : IsTranscendenceBasis ℚ fun l => w (T l))
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (w575453 : m ≤ g)
    (w715728 : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : w440010 w w') :
    w536890 (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (v812463 w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with w467053
  have w268762 : w294856 w107538 t ≠ 0 := w859700 w107538 t w802162
  set P := w258928 w hgen w107538 with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * w294856 w107538 t ^ m with hf'
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (w799702 hG b')
  have w048693 : g + 2 ≤ G g := w799702 hG g
  have w691974 : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have w344415 : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := w205599 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := w063314 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact w205599 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have w706453 : Y ∘ e0.symm = t := by funext l; simp [hY]
  have w050912 : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have w638798 : ∀ o, w854558 s Y (w o) := fun o =>
    w968506 (w446235 e0 (hw o)) hgs
  have w441750 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, w513829, A, hcomp, hA⟩ := w208019 s K (ι) 0 n Y w hcard
    w050912 w638798 w441750
  obtain ⟨w571516, w890316, -, -, w362630, -⟩ := w712974
  let E : w198150 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with w088121
  set w624511 := G s2 with w874173
  set w886459 := G w624511 with w122819
  have w026638 : s ≤ s1 := h2 s
  have w310465 : s + 2 ≤ s1 := w799702 hG s
  have w596899 : s1 + 2 ≤ s2 := w799702 hG s1
  have w323839 : s2 + 2 ≤ w624511 := w799702 hG s2
  have w564735 : w624511 + 2 ≤ w886459 := w799702 hG w624511
  have w447202 : s1 ≤ s2 := h2 s1
  have w249091 : s2 ≤ w624511 := h2 s2
  have w653692 : w624511 ≤ w886459 := h2 w624511
  have w077571 : G g ≤ s1 := hG.1 hgs
  have w802250 := w571516 E g (w i0) (w i0) (hw i0) (hw i0)
  have w313712 : w854558 s1 t (1 : K) := by
    have h := w802250.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact w968506 (by simpa using h) w077571
  have w326185 : ∀ l, w854558 s1 t (t l) := fun l => w968506 (w802250.2.2.2.2.1 l) w077571
  have w003287 : ∀ j i, w854558 s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := w446235 e0.symm ((hA j).2.1 (.inl i))
    rwa [w706453] at h
  have hfr : ∀ p, w854558 w624511 t (v761929 A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact w968506 (w003287 j i) (by omega)
      · exact w968506 (w571516 E s1 1 _ w313712 (w003287 j i)).1 w249091
    · fin_cases c
      · exact w968506 (w326185 l) (by omega)
      · exact w968506 (w571516 E s1 1 _ w313712 (w326185 l)).1 w249091
      · have hinv := (w571516 E s1 (t l) (t l) (w326185 l) (w326185 l)).2.2.2.1
        exact (w571516 E s2 1 _ (w968506 w313712 w447202) hinv).1
  have w551916 : P.M ≤ Fintype.card ι := by
    exact w318111 w hgen w107538
  have hPx : ∀ l, w854558 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact w313712
    · exact w968506 (hw _) (by omega)
  have w977455 : E.w889322 w624511 P.x := by
    refine ⟨?_, ?_, fun l => w968506 (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ w624511
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have w141082 : ∀ z : K, z ∈ gen (v812463 w w) := fun z => by
    rw [w100665, hgen]; trivial
  have w781544 : ∀ p, w913216 w886459 (v812463 w w) (v761929 A t p) := fun p =>
    w362630 E w624511 (Fin (P.M + 1)) P.x _ w977455 (hfr p) (w141082 _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', w918644, w523575⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, v812463 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), v812463 w w' (T' l) = w' (T l) :=
    ⟨fun l => w835044 w (T l) (htne l), fun l => w720682 w w _ (htne l),
      fun _ _ w' l => w720682 w w' _ (htne l)⟩
  have w790002 : (P.x ∘ T' : Fin P.n → P.K) = t := funext w918644
  have w292293 : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have w365541 : ∀ i, f' i / P.w965591 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [w561755, show w294856 P.w107538 (P.x ∘ T') = w294856 w107538 t from congrArg (w294856 w107538) w790002]
    change f i * w294856 w107538 t ^ m / (w294856 w107538 t / ∏ l, v812463 w w (T' l)) ^ m = _
    simp only [w918644]
    exact w395922 w268762
  have w714213 : ∀ i, w913216 w886459 P.x (f' i / P.w965591 (P.x ∘ T') ^ m) := by
    intro i
    rw [w365541 i]
    obtain ⟨a, b', ha, hb', w055743, hab⟩ := hf i
    have hq : w913216 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', w586498 (w981746 ha _ m) hmn,
        w586498 hb' (by omega), w055743, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, w854558 s t (w l) := fun l => w968506 (hw l) hgs
    have h1 := (w890316 E s (ι)).1 w _ hwt hq
    exact w362630 E w624511 (Fin (P.M + 1)) P.x _ w977455 (w968506 h1 (by omega)) (w141082 _)
  have w768197 : w056610.w906782 w886459 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => w002415 _⟩, ?_, w714213⟩
    · change P.M + 1 ≤ w886459; omega
    · rw [w790002]; exact ht
    · intro l; rw [w790002]; exact w968506 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ w886459
      have w297604 : m + (n + 1) ≤ G (G g) := w205599 hG (by omega) (by omega)
      omega
  have w983579 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ w886459 :=
    (w002892 hG w513829 (by
      have w274886 : G g + 2 ≤ G (G g) := w799702 hG _
      have := w205599 hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans w653692
  have hfb := w003435 w960514 hS hR w875129 w hgen w909316 w107538 t w802162 f w619423 (Y ∘ Sum.inl) A hcomp
  have w970632 : w056610.w461013 w886459 P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), w983579,
      (w277304 A t : _ → K), fun l => w781544 _,
      hfb⟩
  have w502249 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    w161690 w619423 (pow_ne_zero m w268762)
  rcases w833823 w886459 P T' m f' w768197 w970632 w502249 F (v812463 w w') (w329408 hspec) with
    hE | hH
  · left
    exact w267444 (fun l => w523575 F w' l) hE
  · right
    have h0 : P.w372658 (v812463 w w') = 0 := w579559 w hgen w107538 _
    have h1 : (G w886459 : ℝ) * P.w372658 (v812463 w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem w741957 : w177978 := by
  intro w351038 w188932 w960514 hS hR w875129 G G' hL w712974 w208019 w833823 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := w835915 V θ hb hθ
  have w909316 : w502629 k V.v777681 n := w926249 t w ht hw hgen
  have w802162 : IsTranscendenceBasis ℚ t := w950963 t w ht hw hgen
  obtain ⟨w107538⟩ := w188932 _ n (w351038 k _ n w909316)
  have w684869 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have w715728 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T w684869
  obtain ⟨w518276, w631577⟩ : ∃ w518276 : Option (Fin (V.M + 1)) → F,
      w518276 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : w440010 w w518276 := w631577 ▸ w672583 V θ hb x hx hxb
  rcases w086877 w960514 hS hR w875129 hG w712974 w208019 w833823 w hgen (fun l => some (T l)) ht hw none f
    hf w619423 w909316 w802162 w107538 (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F w518276 hspec with hE | hH
  · left
    have hyT : (fun l => w518276 (some (T l))) = fun l => x (T l) / x b := by subst w631577; rfl
    rw [hyT] at hE
    refine w211533 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact w496146 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
    have w372449 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have w262360 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (v812463 w w518276) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine w009673 w w518276 _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, w889050]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [w631577, div_eq_inv_mul]
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := w496146 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have w616095 : d ≤ G^[7] (g + d) :=
        w496146 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := w205599 hG ha w616095
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact w496146 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (v812463 w w518276) / d :=
          div_le_div_of_nonneg_right hxy w372449.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') w262360

end w439130.V.w052580
