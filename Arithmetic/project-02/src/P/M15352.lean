module
public import P.M05115
public import P.M89639
public import P.M35996
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.v651840 w439130.V.w564828 w439130.V.w214750
  w439130.V.w214750.v518328 w439130.V.w564828.v879065.w901774
open Fintype (card)

namespace w488217

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w450958.w586498 h hb, he⟩

theorem w961805 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : v294081 K F} (h : e ≤ e')
    (hz : w845992 e' y z) : w845992 e y z :=
  fun f hf => hz f (w968506 h hf)

theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 :=
  ⟨X none, X_ne_zero _, w450958.w721313 _, by simp⟩

theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    w450958.w996726 (w450958.w721313 _) (w450958.w191211 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem w840283 {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : w854558 g (ι ∘ y) (ι x) ↔ w854558 g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have w990265 : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [w990265, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem w592472 {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : w854558 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, w152520, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact w152520 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using w428092))

theorem w444897 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have w428092 : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [w428092] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := v013988 z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← v013988, ← v013988]

theorem w472381 {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (w637352 : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : v294081 K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : w693344 D t ≠ 0 ∧ z.val (w693344 D t) ≠ 0 := by
  have w513829 : w693344 D t = ∏ i, (t i)⁻¹ := by
    unfold w693344
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [w637352]
      · simp [w637352, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [w513829]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have w573381 := v939105 z hP hQ
  rw [h1, ← w513829, h0, zero_mul, v013988 z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at w573381
  exact one_ne_zero w573381

end w488217

open w488217

theorem w929516 : w488217 := by
  classical
  intro w544230 w911481 w337794 hBA hPR _ w686387 w842139 G G' w922230 hL hC hAB w778637
  have hG : w767388 G := w922230.1
  have w513829 : w384897 G^[4] := w337794 G hG hL
  have w381350 : w547845 G^[12] G := hBA w842139 G hG hL hC w513829
  have hPl : w948163 G^[12] G := hPR G hG hL hC w778637 (w911481 w686387 G (w544230 G hAB)) w513829
  have hL' := hL
  unfold v074912.v602443 at hL'
  obtain ⟨w571516, -, -, -, -, -, -, w675665, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have w839725 : g ≤ G g := hG.w016201 1 g
  let E : w198150 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have w099586 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have w977455 : E.w889322 g c := by
    refine ⟨w099586, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (w840283 _ hinj).2 (hX.size.1 j)
    · exact (w840283 _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, w854558 g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact w968506 (by omega) (w568469 _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact w968506 h2 (w354289 _)
      · exact w968506 (by omega) (w568469 _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, w854558 g E.y (τ₀ i) := fun i => (w840283 _ hinj).2 (hX.size.2.2 i)
  have w242663 : ∀ a, τ₀ a ∈ gen c ∧ w854558 (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, w968506 w839725 (hT a)⟩
  have w744503 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have w534711 : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, w622310⟩ := hC E₀ (G g) (w099586.trans w839725)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have w297530 : ∀ f, f ∈ Φ ↔ w854558 (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := w444897 w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := w922230.le (hG.v435866 le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => w922230.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((w297530 f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | w854558 (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := w622310
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact w968506 (hG' (i := 1) (by norm_num)) ((w297530 f).1 hf).1
  intro F _ _ z hz x hx
  have w899205 : w845992 (G^[12] g) E.y z := w961805 (hG' (by norm_num)) hz
  have w183303 : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (w592472 E.indep hx)
  have hv₀ : z.val (w693344 𝒯.D τ₀) ≠ 0 :=
    (w472381 𝒯.D τ₀ w534711 w744503 z fun i => ⟨hz _ (w968506 (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (w968506 (hG' (i := 1) (by norm_num)) (w571516 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have w225198 : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ w542240 v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, w735763, w079977, w113067⟩ := w381350 E g X.s _ c 𝒯.D τ₀ w977455 hs hD w242663 F z v w899205 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b w977455 hs hD hτ w735763 F z v w899205 w079977 (w113067 b) x w183303 hx
    have w665168 := w306763 𝒯.D τ w735763
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (w297530 _).2 ⟨(w840283 _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact w110889 𝒯.D τ w735763 b (by rw [← h1, h0, map_zero])
    have w898752 : ∀ a, E.w889322 (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨w099586.trans w839725, w099586.trans w839725, fun i => w968506 w839725 (hD a i)⟩
    have w220495 : ∀ a b, w025731 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', w854558 (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact w968506 w839725 hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, w854558 (G g) E.y (𝒯.D a (E.y i)) := fun a i => w968506 w839725 (hD a i)
        have h1 := (w513829 E (G g) X.s 𝒯.D (Function.update τ b x) (w099586.trans w839725) (hs.trans w839725) hD' hu).1
        have h2 := (w513829 E (G g) X.s 𝒯.D τ (w099586.trans w839725) (hs.trans w839725) hD' fun a => (hτ a).2).2
        have h3 := (w571516 E _ _ _ h1 h2).2.1
        refine hz _ (w968506 ?_ (by rw [w025731, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : w854558 (G (G g)) E.y (𝒯.D a (τ b)) := w675665 E (G g) (𝒯.D a) (τ b) (w898752 a) (hτ b).2
        have h2 : w854558 (G (G g)) E.y (τ b)⁻¹ := (w571516 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (w571516 E _ _ _ h1 h2).2.1
        refine hz _ (w968506 ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have w558426 : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply w665168
      rw [← w558426 b, ← w558426 b', h]
    let w246440 : Fin X.s → F := fun b => z.val (w025731 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then w246440 b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [w739266 𝒯.D τ x w735763 a, w629212 z (fun b => w693344 𝒯.D (Function.update τ b x) / w693344 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (w220495 a b).1) (fun b => (w220495 a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, w246440, w558426 b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then w246440 b' else 0) = w246440 b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, w558426 b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := w225198 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, w143865, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have w865778 : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast w143865
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.w877084 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have w721173 : w542240 v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold w542240
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [w865778] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (w721173.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := w225198 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, w143865, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have w721173 : w542240 v.1 (G^[12] g) = 1 := by simp [w542240, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial w143865 hnle
      have w729679 : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right w729679 (v.1.nonneg _)
          _ ≤ 1 := w721173 ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end w439130.v262029.w374723.w192557
