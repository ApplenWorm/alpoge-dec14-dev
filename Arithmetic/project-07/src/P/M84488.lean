module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module

namespace w907043

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem w933051 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (w424165 hL.1) hn b).trans (hL.2 b)

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, w000881⟩ := hx
  exact ⟨H, hH, ⟨w795580.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, w000881⟩

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem w557432 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [w439130.V.v294081.val, hx]

theorem v939105 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [w557432 z hx, w557432 z hx', w557432 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem w921950 {ι K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [w104209]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have w573381 : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => w557432 z (hw l)
  rw [w573381, ← w104209, w557432 z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end w907043

open w907043 in
theorem w144316 : w907043 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw w430589 hgen
  obtain ⟨w520223, w788139, hwa⟩ := hw
  have hq : ∀ f ∈ S, w913216 (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨w520223, w788139, hwa⟩ (w430589.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have w839725 : g ≤ G g := w424165 hL.1 g
  have w417284 : G g ≤ G' g := w659456 hL (n := 1) (by omega) g
  have w688451 : G (G g) ≤ G' g := w659456 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using w788139)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans w430589.1
    have h5 := w933051 hL.1 g
    have w911673 := w430589.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact w968506 (w839725.trans w417284) (w430589.2 x hx)
    · exact w968506 (w839725.trans w417284) (hwa l)
    · obtain ⟨-, hb, w713276, -⟩ := hnd f hf
      refine w968506 w688451 ((hS.2.1 E (G g) ι).1 w _ (fun l => w968506 w839725 (hwa l)) ?_)
      exact ⟨1, den f, w002415 _, hb, w713276, by rw [map_one, mul_inv_cancel₀ w713276]⟩
  · intro F _ _ z hz f hf
    have w056385 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have w050955 : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, w713276, heq⟩ := hnd f hf
    obtain ⟨w203463, hbv⟩ := w921950 z w056385 (den f)
    obtain ⟨-, hav⟩ := w921950 z w056385 (num f)
    have w313712 : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← v939105 z w203463 w050955, mul_inv_cancel₀ w713276, w557432 z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one w313712
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← v939105 z w203463 hfA, heq]
    have w774704 := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => w552000 _)
    exact w774704.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w688451) hsum)

end w439130.V.w618655.Field
