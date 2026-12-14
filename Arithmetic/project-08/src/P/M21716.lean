module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem v939105 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [w557432 z (mul_mem h h'), w557432 z h, w557432 z h', ← map_mul]
  rfl

theorem v286949 {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [w557432 z (neg_mem h), w557432 z h, ← map_neg]
  rfl

theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

theorem w361599 (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

end Values

section w421791
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem w377777 (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (w021680 c x f) = w021680 (k ∘ c) (k ∘ x) f := by
  simp only [w021680, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem w417466 (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (w930919 c x Θ a) = w930919 (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => w377777 k c x f

theorem w104209 (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end w421791

section w459132
variable {K F γ ι : Type} [Field K] [Field F] (z : v294081 K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem w647016 (f : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x f ∈ z.A ∧ z.val (w021680 c x f) = w021680 (z.val ∘ c) (z.val ∘ x) f := by
  have e := w377777 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, w377777, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (w557432 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (w557432 z (hx i)).symm]

theorem w385043 (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ a ∈ z.A ∧ z.val (w930919 c x Θ a) = w930919 (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := w417466 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, w417466, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (w557432 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (w557432 z (hx i)).symm,
    ← w557432 z hΘ]

end w459132

theorem w921950 {K F γ : Type} [Field K] [Field F] (z : v294081 K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := w104209 z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [w361599, w104209, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (w557432 z (hc j)).symm]

theorem w697139 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : w693344 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * w693344 d u := by
  unfold w693344
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem w314014 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : w693344 d (u ∘ π) = w693344 d u ∨ w693344 d (u ∘ π) = -w693344 d u := by
  rw [w697139]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem w695742 : w008195 := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.w775708
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, w536946, hcomplete, hdl, hW, w298783, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (w021680 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => w693344 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (v064536 c) hs w536946 hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ w795580 z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have w370961 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (w021680 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have w573381 : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, w693344 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨w906454, w730721⟩ := w647016 z c X.T hc hT 𝓜.dl
  have w703458 : w021680 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← w730721]
    intro h0
    have h1 := v939105 z w906454 hinv
    rw [mul_inv_cancel₀ hdl, v511997, h0, zero_mul] at h1
    exact one_ne_zero h1
  have w577065 : w094771 (v064536 c) (z.val ∘ c) := by
    intro g hg
    rw [← (w921950 z c hc g).2, (RingHom.mem_ker).1 hg, v767216]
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
      rw [← v939105 z (w573381 _) (hL β), h1, v511997]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← v286949 z (hL β), ← v939105 z (w573381 _) (neg_mem (hL β)), h1, v511997]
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
  have hsum' : w449595 (fun β => (z.val (v (𝓜.w353116 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold w449595
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [w488747]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [w404716]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((w500537 w (b w)).1 h1) h2
      · exact absurd ((w500537 w (b w)).2 h2) h1
      · rfl
  exact hF F w795580 J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc w577065 (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) w703458 hW' w785962 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end w439130.V.w972680
