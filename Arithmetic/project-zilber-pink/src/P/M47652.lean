import P.M63759
import P.M27053
import P.M80857
import P.M71871

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896 IntermediateField
open w810138.w645496 (w870640 w231743 w276988 w258983 w143326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem v024928 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem w343131 {N : ℕ} {A B : v460876 g ℤ} : w217070 N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem w290888 {N : ℕ} {A B : v460876 g ℤ} (h : w217070 N A B) : ∃ K, w914793 K ∧ v886128 A = v886128 B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := w343131.1 h
  exact ⟨w622489 K, w108499 K, by rw [← w331641]; exact w186075 _ _⟩
def w339653 (σ : ℂ ≃+* ℂ) (τ : w300491 g) : Prop := ∃ (τ' : w300491 g) (u : _) (γ : w467740 g), w180751 σ τ τ' u ∧ v089970 γ.1 τ' = τ

theorem v939934 (l1 : v804937) (w079641 : v972529) (a1 : w496287) {σ : ℂ ≃+* ℂ} {τ : w300491 g} {u : ℕ → v460876 g ℤ} (h : w180751 σ τ τ u) {α : v460876 g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → w914793 (α * v886128 (u N) * α⁻¹)) :
    w339653 σ (w913766 α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, w573381, -⟩ := a1 M hM dvd_rfl σ _ (w982188 w079641 hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := w559952 l1 w079641 g σ τ τ τ' u v α hα h w573381
  obtain ⟨w, -, hw⟩ := (w353593.1 w573381).2.2.v308409 (w335355 l1 w573381.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : w914793 δ := by
    obtain ⟨a, a0, w276667⟩ := w181856 δ
    obtain ⟨b, w277002, w965372⟩ := w181856 α⁻¹
    have w314287 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ w314287 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, w959505, e1⟩ := w290888 (hc _ w314287)
    obtain ⟨K', w026725, e2⟩ := w290888 (w545402.2 (((w687699 _).map_mul _ _).trans ((hw _ w314287).2.trans (w687699 _).map_one.symm)))
    rw [w231131, show v886128 (1 : v460876 g ℤ) = 1 from w005516] at e2
    rw [w231131, w231131, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have w174216 : w914793 (v886128 (w (D * (N₀ * (a * b))))) := w108499 _
    generalize v886128 (v _) = x, v886128 (u _) = y, v886128 (w _) = x' at *
    have w694113 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have w033666 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [w033666, w694113]
    exact ((s.add (((w276667.mul w959505).mul w965372).smul _)).mul w174216).v121055 ((w276667.mul w026725).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (w342742 ?_)⟩, w573381, ?_⟩
  · rw [w865032, w865032, w407383]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(w079641 g).1, ← e]; exact ((((w079641 g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem w202212 {M : ℕ} {k : w870640} {τ : w300491 g} (h : w231743 M k τ) : w047238 ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem v957260 (base : w810138.w006228) (w748634 : w276988) (g : ℕ) : w143928 fun M => ∃ C : ℕ, ∀ (k : w870640) (τ : w300491 g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → w339653 σ τ) → ∃ k₁, w231743 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, w748634⟩ := w748634 g M 1 𝒯 b hM
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (w285968 : w129794) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w001567 : w660895) (base : w810138.w006228) (w748634 : w276988) (w673710 : w810138.w650551) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : w870640) (τ : w300491 g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → w339653 σ τ) →
      v970510 𝔩 τ → 𝔩 ≤ w810138.v804134 τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, v699124 (𝔩 : Set (v460876 g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := w258983 (v957260 base w748634 g) (w673710 g)
  obtain ⟨⟨C, dg⟩, a, b, w246440⟩ := H M hM dvd_rfl
  obtain ⟨e, w001567⟩ := w001567 g
  obtain ⟨c, hc⟩ := v024928 (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := w246440 _ τ i.1 (w202212 i)
  obtain ⟨m1, w066881⟩ := (w285968 g).2.2.2.2 τ i.1
  have n1 := ((w811016 g τ).2.1 _ h1).1
  have w570428 := ((w811016 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → v460018 x τ ⊆ v460018 y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : v460018 (w810138.v804134 τ) τ = v460018 𝔥 τ := ((((w497427 g _ τ w570428).2.2.2.1 _ n1).2 (mono (w066881 _ h1.2.2))).2 h2.le)
  obtain ⟨w368453, w802905, w538570, w179563, w413218⟩ := (w485162 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (w485162 g w368453 τ).2 w538570
  obtain ⟨-, w087246, w105579⟩ := (w485162 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := w001567 𝔥 w368453 τ N n1 w538570.1 w802905 w413218 p1 h3
  obtain ⟨N₂, w080042, w773159⟩ := w001567 w368453 𝔩 τ N₁ w538570.1 t.1 (w105579 _ τ w538570.1 (by rw [w179563, ← w]; exact mono m))
    ((p2 _ τ w570428 (by rw [w179563, w])).trans (w066881 _ (((w285968 g).2.2.1 𝔩 _).2 t.1.2.2))) w087246 r2
  refine ⟨N₂, w080042.trans (le_trans ?_ (hc _)), w773159⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end w581521.w418758
