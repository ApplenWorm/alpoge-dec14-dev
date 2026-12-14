module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private lemma w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma w582231 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (w424165 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w921950 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set w362677 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval w362677 P : K) = aeval w P := comp_aeval_apply w362677 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval w362677 P) = aeval (fun l ↦ z.φ (w362677 l)) P :=
    comp_aeval_apply w362677 z.φ.toIntAlgHom P
  have w573381 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [v294081.val]
  refine ⟨h1 ▸ (aeval w362677 P).2, ?_⟩
  rw [← h1, w573381, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (w573381 (w362677 l)).symm)

private lemma v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [v294081.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  simp only [v294081.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem w144316 : w907043 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw w430589 w429428
  have hq : ∀ f ∈ S, w913216 (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (w430589.2 f hf) (w429428 f hf)
  choose a b ha hb w055743 hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := w424165 hL.1 (G g)
    have w911673 := w582231 hL g
    have h7 := hw.2.1
    have w376869 := w430589.1
    omega
  · have hg : g ≤ G' g := (w424165 hL.1 g).trans ((w424165 hL.1 _).trans (w582231 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact w968506 hg (hw.2.2 l)
    · refine w968506 (w582231 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ w968506 (w424165 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, w002415 _,
          hb f.1 f.2, w055743 f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (w055743 f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have w056385 : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have w143579 : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨w772803, hav⟩ := w921950 z w w056385 (a f hf)
    obtain ⟨w203463, hbv⟩ := w921950 z w w056385 (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (w055743 f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem w772803 w143579
    have w713276 : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := v939105 z w203463 w143579
      rw [mul_inv_cancel₀ (w055743 f hf), v511997, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : w913216 (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, w713276, by rw [← hbv, ← hav, ← v939105 z w203463 hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast w582231 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ w552000 _)

end w439130.V.w618655.Field
