import P.M49271
import P.M21716

noncomputable section
namespace w439130.w906888.w487073.w451509
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w972680
open w351061 (ht)
open w439130.w966260.Core (v827334)
open w439130.V.w618655 (w767388 Lift v992012 w674945 w854558 w198150)
open w439130.V.w618655.Field (v686540 w133511)
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, w586498 hb hg, hx⟩

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t :=
  let ⟨H, hH, w795580, w774704, w000881⟩ := h
  ⟨H, hH, w795580.trans he, w774704, w000881⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : v827334 γ s Φ B}
    {g g' : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g') : w674945 g' 𝓜 :=
  ⟨h.1.trans hg, w586498 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => w586498 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => w586498 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => w586498 (h.2.2.2.2 β) hg⟩

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (w914967 hG m)

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact w424165 hG _)

private theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (w496146 hL.1 hk b).trans (hL.2 b)

private theorem v077529 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = w021680 c x f := rfl

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w083857 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem w338706 : w090488 := by
  intro w862524 G G' hL w727006 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB w981180 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, w860498, w140698, hvs, w536946, hcomplete, hdl, hW, w298783, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB w981180 hξ
  choose node perm hπ using hfr
  let E : w198150 := w198150.mk X.K τ y hS.indep
  have w786086 : w618655.v074912.w353828 G := w727006.1
  have w129731 : w618655.v074912.v801307 G := w727006.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (w021680 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let w004780 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let w270243 : Finset X.K := Finset.univ.image fun β => w693344 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780 ∪ w270243
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => w496146 hG hk g
  have w595136 := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at w595136 hN1
  have hinv : w854558 (G (G g)) y (w021680 c X.T 𝓜.dl)⁻¹ := by
    refine (w129731 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, w002415 _, w860498.2.1, by rw [v077529]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact w968506 (hS.size.1 j) (w424165 hG g)
      · exact w968506 (hS.size.2.2 i) (w424165 hG g)
    · rw [v077529, v077529, map_one, mul_inv_cancel₀ hdl]
  have w083319 : ∀ β, w854558 (G^[3] g) y (w693344 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.w353116 (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact w968506 (w786086 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : w693344 X.D (ξ β) = -(v (𝓜.w353116 (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (w786086 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (w786086 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, w854558 (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, w004780, w270243, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact w968506 (hS.size.1 j) w595136
    · exact w968506 (hS.size.2.2 i) w595136
    · exact w968506 w140698 hN1
    · exact w968506 hinv (by simpa using hN2)
    · exact w968506 (hvs f) hN1
    · exact w968506 (w981180 p.1 p.2) w595136
    · exact w083319 β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : w004780.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : w270243.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780) w270243
    have w188269 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) w004780
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := w860498.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (w424165 hG g)) (hsg.trans (w424165 hG g))
    have w839725 := w424165 hG g
    have hsq := w914967 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ w004780 ∪ w270243).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (w616064 hL (by norm_num) g),
    fun x hx => w968506 (hsize x hx) (w616064 hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc w277847 w413845 a b hsum
  have w567135 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast w424165 hG g₁
  have w522544 : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have w472162 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right w567135 w522544.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (v064536 c) (G g₁) δ C hs w536946 hcomplete
    (w984947 w860498 (hG.1 hg₁)) w472162 (hC.trans w567135)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have w619423 : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := w914967 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := w424165 hG g₂
      nlinarith
    have h3 := w616064 hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have w401770 : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have w405464 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w619423) w401770.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have w370961 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have w983910 : (w021680 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have w573381 : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have w569935 : ∀ β, w693344 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, w270243])
  obtain ⟨w906454, w730721⟩ := w647016 z c X.T hc hT 𝓜.dl
  have w703458 : w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← w730721]
    intro h0
    have h1 := v939105 z w906454 w983910
    rw [mul_inv_cancel₀ hdl, v511997, h0, zero_mul] at h1
    exact one_ne_zero h1
  have w577065 : w094771 (v064536 c) (z.val ∘ c) := by
    intro f hf
    rw [← (w921950 z c hc f).2, (RingHom.mem_ker).1 hf, v767216]
  have hW' : w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (w385043 z c X.T hc hT ϑ w370961 𝓜.W).2, hW, v767216]
  have w785962 : ∀ f, w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← w730721, ← (w385043 z c X.T hc hT ϑ w370961 (𝓜.el f)).2, ← w298783 f, Function.comp_apply,
      v939105 z w906454 (w573381 f)]
  have hj : ∀ β, (z.val (v (𝓜.w353116 (node β))))⁻¹ = z.val (w693344 X.D (ξ β)) ∨
      (z.val (v (𝓜.w353116 (node β))))⁻¹ = -z.val (w693344 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← v939105 z (w573381 _) (w569935 β), h1, v511997]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← v286949 z (w569935 β), ← v939105 z (w573381 _) (neg_mem (w569935 β)), h1, v511997]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.w353116 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have w488747 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.w353116 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w404716 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.w353116 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w500537 : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : w449595 (fun β => (z.val (v (𝓜.w353116 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold w449595
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [w488747]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [w404716]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((w500537 p (b p)).1 h1) h2
      · exact absurd ((w500537 p (b p)).2 h2) h1
      · rfl
  have w351366 := ((w862524 F).2 (G' g₂))
  have w331450 : w067547 (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((w862524 F).2 (G (G g₁ + g₂))).2.2 (G' g₂) w619423).trans
      (w083857 w401770.le (by linarith [w351366.1]) w405464 (by rw [← w351366.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) w331450 w577065
    (fun j => w083857 w401770.le (w552000 _) w405464 (w277847 j)) (w413845 _ (by simp [𝒢, A₃]))
    (fun f => w413845 _ (by simp [𝒢, A₄])) w703458 hW' w785962 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine w652693 hrel (he.trans ?_)
  have h2 := w616064 hL (k := 2) (by norm_num) g₁
  simpa using h2

end w439130.w906888.w487073.w451509
