module
public import P.M66245
import P.M21716

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField MvPolynomial Module w439130.V.w972680
open w439130.w966260.Core (v827334)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem w331226 (hG : w767388 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem w914967 (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w496146 (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (w331226 hG _).le

private theorem w860628 (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (w496146 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem w204668 (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (w496146 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem w871728 (hG : w767388 G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := w914967 hG (G b)
  have h2 := hG.1 h
  have h3 := w331226 hG b
  nlinarith

end Bounds

section w991617

private theorem w586498 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : v992012 a P) : v992012 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w069882 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 a q) : w596923 b q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, w586498 h hb, h0⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : v827334 γ s Φ B} (hM : w674945 a 𝓜) : w674945 b 𝓜 :=
  ⟨hM.1.trans h, w586498 h hM.2.1, w069882 h hM.2.2.1,
    fun f => w069882 h (hM.2.2.2.1 f), fun β => w586498 h (hM.2.2.2.2 β)⟩

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : w739731 a r t) : w739731 b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem w260146 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = w021680 c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end w991617

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w392457 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem w083857 {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (w513829 : b * x ≤ J) : x ≤ ρ * J := by
  have w401770 : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) w401770) hx,
    mul_le_mul_of_nonneg_left w513829 w401770]

theorem w338706 : w090488 := by
  intro G G' hGG' w727006 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ w758730
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, w700477, w370961, w573381, w536946, hcomplete, hdl, hW, w298783, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ w758730
  choose node perm hπ using hfr
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := w331226 hG g
  have hg1 := w331226 hG (G g)
  have hg2 := w331226 hG (G (G g))
  have w083319 : ∀ β, w693344 X.D (ξ β) = (v (𝓜.w353116 (node β)))⁻¹ ∨
      w693344 X.D (ξ β) = -(v (𝓜.w353116 (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have w071221 : w854558 (G (G g)) y (w021680 c X.T 𝓜.dl)⁻¹ := by
    refine (w727006.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, w002415 _, w700477.2.1, by rwa [w260146], ?_⟩
    · rcases l with j | i
      · exact w968506 hg0.le (hS.size.1 j)
      · exact w968506 hg0.le (hS.size.2.2 i)
    · rw [w260146, map_one, mul_inv_cancel₀ hdl]
  have w719184 : ∀ β, w854558 (G (G (G g))) y (w693344 X.D (ξ β)) := by
    intro β
    have hi := (w727006.1 E (G g) _ _ (w573381 (𝓜.w353116 (node β))) (w573381 (𝓜.w353116 (node β)))).2.2.2.1
    rcases w083319 β with h | h <;> rw [h]
    · exact w968506 hg2.le hi
    · exact (w727006.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (w021680 c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => w693344 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := w700477.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have w087246 := w914967 hG g
    have w105579 := w914967 hG (G g)
    have w358612 := w204668 hGG' g
    nlinarith
  have w974735 : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → w854558 a y x → w854558 (G' g) y x :=
    fun h hx => w968506 (h.trans (w860628 hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, w854558 (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact w974735 (by omega) (hS.size.1 j)
    · exact w974735 (by omega) (hS.size.2.2 i)
    · cases t
      · exact w974735 (by omega) w071221
      · exact w974735 (by omega) w370961
    · exact w974735 (by omega) (w573381 f)
    · exact w974735 (by omega) (hξ β i)
    · exact w974735 le_rfl (w719184 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc w277847 w238270 a b hsum =>
    ?_⟩
  have w522544 : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have w048693 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (v064536 c) (G g + g₁) δ C hs w536946 hcomplete
    (w984947 (by omega) w700477) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have w298106 : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx w513829 =>
    w083857 hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (w871728 hG (by omega : g ≤ g₂)).trans (w860628 hGG' g₂)) w513829
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have w237722 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (w021680 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have w057364 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, w693344 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨w906454, w730721⟩ := w647016 z c X.T hc hT 𝓜.dl
  have w703458 : w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← w730721]
    intro h0
    have h1 := v939105 z w906454 hinv
    rw [mul_inv_cancel₀ hdl, v511997, h0, zero_mul] at h1
    exact one_ne_zero h1
  have w577065 : w094771 (v064536 c) (z.val ∘ c) := by
    intro f hf
    rw [← (w921950 z c hc f).2, (RingHom.mem_ker).1 hf, v767216]
  have hW' : w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (w385043 z c X.T hc hT ϑ w237722 𝓜.W).2, hW, v767216]
  have w785962 : ∀ f, w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      w930919 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← w730721, ← (w385043 z c X.T hc hT ϑ w237722 (𝓜.el f)).2, ← w298783 f, Function.comp_apply,
      v939105 z w906454 (w057364 f)]
  have hj : ∀ β, (z.val (v (𝓜.w353116 (node β))))⁻¹ = z.val (w693344 X.D (ξ β)) ∨
      (z.val (v (𝓜.w353116 (node β))))⁻¹ = -z.val (w693344 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases w314014 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← v939105 z (w057364 _) (hL β), h1, v511997]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← v286949 z (hL β), ← v939105 z (w057364 _) (neg_mem (hL β)), h1, v511997]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.w353116 (node β))))⁻¹ = w (z.val (w693344 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have w488747 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.w353116 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w404716 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.w353116 (node β))))⁻¹ = p (z.val (w693344 X.D (ξ β))) := fun p β => hw p.1 β
  have w500537 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : w449595 (fun β => (z.val (v (𝓜.w353116 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  refine w652693 (he.trans ((w871728 hG hg₁).trans (w860628 hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (w298106 (w392457 F) hdisc) w577065 (fun j => w298106 (w552000 _) (w277847 j))
    (w238270 _ (hm (.inr (.inr (.inl true)))))
    (fun f => w238270 _ (hm (.inr (.inr (.inr (.inl f)))))) w703458 hW' w785962 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end w439130.V.w618655.Field
