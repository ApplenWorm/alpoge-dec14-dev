module
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061 MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma w557432 (z : v294081 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold v294081.val
  simp [hy]

private lemma v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

private lemma v245946 (z : v294081 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [w557432 z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma v854966 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy, ← map_add]
  rfl

private lemma v939105 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy, ← map_mul]
  rfl

private lemma w921950 (z : v294081 K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, v245946 z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [v939105 z hp.1 (he i), hp.2]⟩

private lemma v422543 (z : v294081 K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := v939105 z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, v511997] at h1
  exact one_ne_zero h1

end Point

private lemma w514979 (P : Pair) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) : 0 ≤ v563462 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma w948117 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (w513829 : w793808 J h c v) : w793808 I h c v :=
  ⟨fun f hf => w513829.1 f (hle hf), w513829.2⟩

private lemma w226101 {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : w793808 I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    w793808 (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma w199605 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : w387040 I h s) : w387040 J h s := by
  intro L _ _ c v hon
  exact hI L c v (w948117 hle hon)

private lemma w122415 {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section w637907
variable {P : Pair} (𝒰 : v249888 P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma w782531 {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      w793808 I h c (fun i => z.val (𝒰.gen i)) →
        w793808 I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ w793808 I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.w637907 𝒟 ε I₁ h₁) (e₂ : 𝒰.w637907 𝒟 ε I₂ h₂) : 𝒰.w637907 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, w784983, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, w885717, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min w784983 w885717, ?_⟩
  intro F _ _ hF z c hG hc hon w573381
  have hs := w514979 P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * v563462 P z) ∧ 𝒰.w899219 ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨w573381.1.trans (mul_le_mul_of_nonneg_right hle hs), w573381.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma w486525 {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ w793808 I h c (fun i => z.val (𝒰.gen i))) : 𝒰.w637907 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma w378898 : 𝒰.w456945 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine w486525 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr 
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma w083601 (hopen : w329123 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.w456945 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)) :
    w387040 I h (s + 1) → 𝒰.w637907 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have w069715 : ∀ a, a ∉ I → 𝒰.w637907 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (w122415 ha) (w199605 le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine w486525 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have w713276 : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨w713276, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine w782531 𝒰 ∅ ?_ (w069715 a ha) (w069715 b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (w226101 hon h0)
    · exact Or.inr (w226101 hon h0)
  by_cases hdom : w685947 I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have w029106 : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine w486525 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have w573381 := w921950 z 𝒰.gen (fun i => hG _ (by simp)) f
      refine v422543 z w573381.1 (hG _ (by simp)) w029106 ?_
      rw [w573381.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have w029106 : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine w782531 𝒰 (Finset.univ.image 𝒰.gen) ?_ (w069715 _ hr) (w069715 _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (w226101 hon ?_)
      have w573381 := (w921950 z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [w029106, v767216] at w573381
      rw [aeval_rename, Sum.elim_comp_inr]
      exact w573381.symm
  obtain ⟨h', hh', w647923⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine w782531 𝒰 ∅ ?_ w647923 (w069715 h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (w226101 hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end w637907

theorem w254448 : w204316 := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact w378898 𝒰
  | succ s ih => exact fun γ _ I h => w083601 𝒰 hopen hε ih h I

end w439130.V.v665907
