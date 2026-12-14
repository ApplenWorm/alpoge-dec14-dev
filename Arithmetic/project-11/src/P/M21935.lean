import P.M24600
import P.M66836

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328
open Fintype (card)

open w271138 in
theorem w305522 : w238437 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      w939007 hind hx0
    hnd w074644 w159613 w252659 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := w002467 c' x θ with w370961
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, w532320, w275964, w053627⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := w799223 c' t ϑ w939007 w074644 w159613
  let N₁ := 10 * (g + 1) ^ 2
  let w046834 : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, v992012 N₁ b₁ ∧
    v992012 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have w313712 : ∀ N, v992012 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using w408800.v483322.w450958.w191211 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, v992012 N₁ p → w046834 (ev p) := fun p hp => ⟨p, 1, hp, w313712 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = w678977 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (w251881 c' t ϑ B)
  have w480332 : v992012 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    w408800.v483322.w450958.w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (w408800.v483322.w450958.w266155 (w986268 hB) g)
  have w724196 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, v992012 g Q → ∃ b, v992012 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * w002467 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := w093718 c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have w814361 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ w252659
  have w177384 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, v992012 g Q → w046834 (w002467 c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := w724196 Q hQ
    exact ⟨b, _, hb, w480332, w814361, hbe.symm⟩
  have hinv : ∀ y, w046834 y → y ≠ 0 → w046834 y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let w297251 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have w717004 : w002467 c' x w297251 = ∏ i, t i := by simp [w297251, w002467]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => w002467 c' x (num f) / w002467 c' x (den f)) ∪ Finset.univ.image
        fun f =>
        w002467 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), w678977 c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ w046834 y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        w408800.v483322.w450958.w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (w986268 (hA l)),
        w408800.v483322.w450958.w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (w986268 hB), ?_, ?_⟩
      · exact (w251881 c' t ϑ B).trans_ne w252659
      · exact (congrArg (· * x l) (w251881 c' t ϑ B)).trans
          ((hBA l).trans (w251881 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, w143865, w579870⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := w724196 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := w724196 _ hd
      refine ⟨div_ne_zero w143865 w579870, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero w814361 w579870, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, w177384 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← w717004]
      exact w177384 w297251 (w408800.v483322.w450958.w586498 (by simp; omega)
          (w408800.v483322.w450958.w524220 Finset.univ _
              fun i _ => w408800.v483322.w450958.w721313 _))
    · refine ⟨w275964, ?_⟩
      have := hconst (X none + C k) (w408800.v483322.w450958.w586498
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (w408800.v483322.w450958.w996726 (w408800.v483322.w450958.w721313 none)
            (w408800.v483322.w450958.w191211 (by simpa using w053627))))
      simpa [ev] using this
    · refine ⟨w532320, ?_⟩
      have := hconst (C k) (w408800.v483322.w450958.w586498
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (w408800.v483322.w450958.w191211 (g := 1) (by simpa using w053627)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (w408800.v483322.w450958.w586498
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (w986268 (w008342 hW)))
      rwa [w251881] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ w046834 y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have w070059 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have w882551 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have w556780 : w596923 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => w408800.v483322.w450958.w586498 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), v992012 N₂ D ∧ v992012 N₂ P ∧ w002467 c' t D
          ≠ 0 ∧
          w002467 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, w758293⟩ := w271138.w625975 inverse c' t ϑ w939007 w556780
        w074644 w159613 h₁
        h₂ h0 hy
    exact ⟨D, P, w408800.v483322.w450958.w586498 (by omega) hD, hP, hD0, w758293⟩
  choose D P hD hP hD0 w758293 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have w487927 : w002467 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {w002467 c' t dl, (w002467 c' t dl)⁻¹}
  have w103686 : ∀ y ∈ F, y ∈ F₀ ∨ y = w002467 c' t dl ∨ y = (w002467 c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have w584841 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases w103686 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact w487927
    · exact inv_ne_zero w487927
  have w515877 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases w103686 y hy with h | rfl | rfl
    · exact w584841 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := w002467 c' t dl) (b := (w002467 c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have w298783 : ∀ f : {y // y ∈ F}, ∃ p, v992012 N₃ p ∧ w002467 c' t dl * f.1 = ev p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        w408800.v483322.w450958.w586498 ?_
        (w408800.v483322.w450958.w248387 (hP _)
            (w408800.v483322.w450958.w903527
                (w408800.v483322.w450958.w524220 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← w758293, w262210, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), w408800.v483322.w450958.w586498 ?_
        (w408800.v483322.w450958.w903527 (w408800.v483322.w450958.w248387
        (w408800.v483322.w450958.w524220 Finset.univ _ fun f' _ => hD f')
            (w408800.v483322.w450958.w524220 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [w262210, h, map_mul]
    · refine ⟨1, w313712 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ w487927, map_one]
  choose w222528 w611155 w298783 using w298783
  have w899680 : ∀ y ∈ F₁, y ∈ F := fun y hy => w584841 _ (w070059 _ hy)
  have w029748 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => w515877 _ (w899680 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, w899680 _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨w002467 c' x (num f) / w002467 c' x (den f), w899680 _ (by simp [F₁])⟩
  let w246035 : Ψ → Φ := fun f => ⟨(w002467 c' x (den f))⁻¹, w029748 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, w899680 _ (by simp [F₁])⟩
  let w537118 : Φ := ⟨ϑ + k, w899680 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, w899680 _ (by simp [F₁])⟩
  let w582664 : Φ := ⟨(w002467 c' t dl)⁻¹, by simp [F]⟩
  let w302158 : Φ := ⟨(w678977 c' t ϑ (Polynomial.derivative W))⁻¹, w029748 (by simp [F₁])⟩
  let 𝓜 : w759676.w972680 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (w222528 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      w353116 := fun _ => pt
      monic := ⟨w939007, fun _ => Polynomial.monic_one⟩
      w768924 := fun _ => Nat.zero_le _
      w947049 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, w002467 c' t 𝓜.dl * f.1 = w678977 c' t ϑ (𝓜.el f) := fun f =>
    (w298783 f).trans (w950333 c' t ϑ (w222528 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w215010 (w403962.w972680.v064536 c) c'' → IsUnit (w002467 c'' T 𝓜.dl) →
          w678977 c'' T Θ 𝓜.W = 0 →
      (∀ f, w002467 c'' T 𝓜.dl * v' f = w678977 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (w403962.w972680.w159130 c' t ϑ
          Subtype.val) H = 0 →
        aeval (w403962.w972680.w159130 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ w573381 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' w939007 w159613 w074644 hgen
      (fun f hf => w385182 c t hind c'' T hc hf) hu hΘ w573381 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let w689164 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have w721131 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w215010 (w403962.w972680.v064536 c) c'' → IsUnit (w002467 c'' T 𝓜.dl) →
          w678977 c'' T Θ 𝓜.W = 0 →
      (∀ f, w002467 c'' T 𝓜.dl * v' f = w678977 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ w573381 i
    have h := spec S c'' T Θ v' hc hu hΘ w573381
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [w403962.w972680.w159130, co, t])
    simpa [w403962.w972680.w159130, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      w215010 (w403962.w972680.v064536 c) c'' → IsUnit (w002467 c'' T 𝓜.dl) →
          w678977 c'' T Θ 𝓜.W = 0 →
      (∀ f, w002467 c'' T 𝓜.dl * v' f = w678977 c'' T Θ (𝓜.el f)) →
      v' w302158 * w678977 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ w573381
    have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some w302158)) * w689164 - 1) (by
      rw [map_sub, map_mul, map_one, w718854, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, w718854, aeval_X, sub_eq_zero] at h
  have w765667 : w472808 𝓜 (w403962.w972680.v064536 c) := by
    intro S _ c'' T Θ v' hc hu hΘ w573381
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ w573381), fun f => ?_,
      w721131 S c'' T Θ v' hc hu hΘ w573381, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ w573381
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [w403962.w972680.w159130, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [w403962.w972680.w159130, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [w403962.w972680.w159130, pt])
      simpa [w403962.w972680.w159130, sub_eq_zero] using h
  have complete : w402444 𝓜 (w403962.w972680.v064536 c) := by
    refine ⟨w537118, sa', w582664, w302158, fun S _ c'' T Θ v' hc hu hΘ w573381 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ w573381⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ w573381
          (X (Sum.inr (some w537118)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [w403962.w972680.w159130, w537118, sa'])
      simpa [w403962.w972680.w159130, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some w582664)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, w890033, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
      rwa [map_sub, map_mul, map_one, w890033, aeval_X, sub_eq_zero] at h
  have w451795 := w010388 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := w451795 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (w451795 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have w341115 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have w745081 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (w004609 g) ((w451795 g).trans (h12.trans (h23.trans w341115)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := w777549 _
    exact e1.trans (e2.trans ((w451795 _).trans w341115))
  have bounded : w003258.w069064 (G^[4] g) 𝓜 := by
    refine ⟨?_, w408800.v483322.w450958.w586498 ((?_ : _ ≤ N₃).trans hN₃)
        (w408800.v483322.w450958.w524220 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => w408800.v483322.w450958.w586498 (by omega) (hW.2 j)⟩,
      fun f => w408800.v483322.w450958.w670129
          (w408800.v483322.w450958.w586498 hN₃ (w611155 f)), fun _ =>
              w408800.v483322.w450958.w231464 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨w765667, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 w487927, w074644, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, w573381⟩
  refine ⟨funext (w721131 S c'' T Θ v' hc hu hΘ w573381), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ w573381 (X (Sum.inr (some (w246035 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, w281283, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, w281283, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ w573381
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, w281283, w281283, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, w281283, w281283, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ w573381 (rename ρ h)
        (by rw [w281283]; exact hh)
    rwa [w281283] at h'

end w403962.w820376.w233111
