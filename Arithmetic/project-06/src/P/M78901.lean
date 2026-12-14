module
public import P.M66931
public import P.M17209

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.V.w052580.w552718 w351061

namespace w634635

theorem w463427 {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (w735763 : w294856 w107538 τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, w294856 w107538 (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ w294856 w107538 u ≠ 0 ∧
      a / (w294856 w107538 u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have w000358 : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (w294856 w107538 (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have w911215 : w294856 w107538 y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact w735763 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have w573381 : O.valuation (w294856 w107538 y) ≠ 0 := (Valuation.ne_zero_iff _).2 w911215
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (w319041 O (w000358 p l)).resolve_left h
  have w149917 : w294856 w107538 u = w294856 w107538 y := by
    refine (congrArg (w294856 w107538) (funext fun l => ?_)).trans
      (w448878 w107538 y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have w728137 : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, w149917 ▸ w911215, ?_⟩
  rw [w149917, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem w728137 _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (w294856 w107538 y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (w294856 w107538 (z i e)) ≤ O.valuation (w294856 w107538 y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 w573381)).2 h1

theorem w709818 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (w960514 : w892421) (w634891 : v875870.w604267.w090592) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : w294856 w107538 t ≠ 0) (f : Fin (n + 1) → K)
    (hf : w736076 k m t f) (i : Fin (n + 1)) :
    w287141 (w258928 w hw w107538) m 0 (f i * w294856 w107538 t ^ m) := by
  intro O b hO _
  have w034648 : w556954 k n (show ValuationSubring K from O) := w634891 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O w034648
  obtain ⟨ev, -, w000881⟩ := w960514 k K n m w107538
  have ha : f i * w294856 w107538 t ^ m = ∑ a, c a * ∏ e, w294856 w107538 (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [w000881 fun _ => t] at h1
    simp only [w000881] at h1
    simpa [w294856, Finset.prod_const] using h1
  choose d hd using fun l => w677129 O (t l)
  obtain ⟨u, hu, w149917, hmem⟩ := w463427 w107538 O (fun l => w869073 (t l) (d l)) hd
    (w356022 w107538 t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [w561755 (w258928 w hw w107538) u]
    exact div_ne_zero w149917 (Finset.prod_ne_zero_iff.2 fun l _ => w328571 O (hu l))
  · rw [w561755 (w258928 w hw w107538) u, pow_zero, one_mul]
    exact hmem

theorem w301640 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (w960514 : w892421) (w634891 : v875870.w604267.w090592) {G : ℕ → ℕ} (hG : w767388 G)
    (w712974 : v074912.v602443 G) (w833823 : w534333.w910345 G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, w854558 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, w913216 g w (f i)) (w619423 : w736076 k m (fun l => w (T l)) f)
    (w802162 : IsTranscendenceBasis ℚ fun l => w (T l)) (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (w575453 : m ≤ g) (w715728 : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : w440010 w w') :
    w536890 (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (v812463 w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have w268762 : w294856 w107538 t ≠ 0 := w859700 w107538 t w802162
  set P := w258928 w hgen w107538
  set f' : Fin (P.n + 1) → P.K := fun i => f i * w294856 w107538 t ^ m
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
  obtain ⟨w571516, w890316, -, -, w362630, -⟩ := w712974
  let E : w198150 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with w088121
  have w026638 : s + 2 ≤ s1 := w799702 hG s
  have w447202 : s1 + 2 ≤ s2 := w799702 hG s1
  have w077571 : G g ≤ s1 := hG.1 hgs
  have w802250 := w571516 E g (w i0) (w i0) (hw i0) (hw i0)
  have w313712 : w854558 s1 t (1 : K) := by
    have h := w802250.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact w968506 (by simpa using h) w077571
  have w551916 : P.M ≤ Fintype.card ι := w318111 w hgen w107538
  have hPx : ∀ l, w854558 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact w313712
    · exact w968506 (hw _) (by omega)
  have w977455 : E.w889322 s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have w141082 : ∀ z : K, z ∈ gen (v812463 w w) := fun z => by
    rw [w100665, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', w918644, w523575⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, v812463 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), v812463 w w' (T' l) = w' (T l) :=
    ⟨fun l => w835044 w (T l) (htne l), fun l => w720682 w w _ (htne l),
      fun _ _ w' l => w720682 w w' _ (htne l)⟩
  have w790002 : (P.x ∘ T' : Fin P.n → P.K) = t := funext w918644
  have w365541 : ∀ i, f' i / P.w965591 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [w561755, show w294856 P.w107538 (P.x ∘ T') = w294856 w107538 t from
      congrArg (w294856 w107538) w790002]
    change f i * w294856 w107538 t ^ m / (w294856 w107538 t / ∏ l, v812463 w w (T' l)) ^ m = _
    simp only [w918644]
    exact w395922 w268762
  have w714213 : ∀ i, w913216 s2 P.x (f' i / P.w965591 (P.x ∘ T') ^ m) := by
    intro i
    rw [w365541 i]
    obtain ⟨a, b', ha, hb', w055743, hab⟩ := hf i
    have hq : w913216 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', w586498 (w981746 ha _ m) hmn,
        w586498 hb' (by omega), w055743, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, w854558 s t (w l) := fun l => w968506 (hw l) hgs
    have h1 := (w890316 E s ι).1 w _ hwt hq
    exact w362630 E s1 (Fin (P.M + 1)) P.x _ w977455 (w968506 h1 (by omega)) (w141082 _)
  have w768197 : w056610.w906782 s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => w002415 _⟩, ?_, w714213⟩
    · change P.M + 1 ≤ s2; omega
    · rw [w790002]; exact ht
    · intro l; rw [w790002]; exact w968506 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have w297604 : m + (n + 1) ≤ G (G g) := w205599 hG (by omega) (by omega)
      omega
  have w157548 : ∀ i, w534333.w287141 P m 0 (f' i) :=
    w709818 w960514 w634891 w hgen w107538 t htne w268762 f w619423
  have w502249 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    w161690 w619423 (pow_ne_zero m w268762)
  rcases w833823 s2 P T' m f' w768197 w157548 w502249 F (v812463 w w') (w329408 hspec) with hE | hH
  · left
    exact w267444 (fun l => w523575 F w' l) hE
  · right
    have h0 : P.w372658 (v812463 w w') = 0 := w579559 w hgen w107538 _
    have h1 : (G s2 : ℝ) * P.w372658 (v812463 w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end w634635

open w634635 in
theorem w029889 : w634635 := by
  intro w351038 w188932 w960514 w634891 G G' hL w712974 w833823 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 F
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
  rcases w301640 w960514 w634891 hG w712974 w833823 w hgen (fun l => some (T l)) ht hw none f hf w619423 w802162 w107538
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F w518276 hspec
    with hE | hH
  · left
    have hyT : (fun l => w518276 (some (T l))) = fun l => x (T l) / x b := by subst w631577; rfl
    rw [hyT] at hE
    refine w211533 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact w496146 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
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
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        w496146 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have w957859 : d ≤ G^[5] (g + d) :=
        w496146 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := w205599 hG ha w957859
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact w496146 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (v812463 w w518276) / d :=
          div_le_div_of_nonneg_right hxy w372449.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') w262360

end w439130.w534333
