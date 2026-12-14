import P.M19001
import P.M37361
import P.M13951

set_option autoImplicit false
noncomputable section
namespace w837530.w946992
open w581521 w175273 w175273.w892357 w175273.w574571
open w810138 (w478944 w300491)
open w810138.F (v089376 w357546 v383889)
open w228282.w642562 (w870640 w022064 ht w909225 w337852 w654877 w703009 w775760 w903345 v261831 w773707 w521768 w882505 w175206 w958780 w606481 w552000 w711638 w471619 w842983)
open w056784 (w574571 w294455 v996760)
open w056784.P (v674267 w273801 w786984 w764603 w992191)
open w299695 (E Le w938564)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : w228282.Sub r} {B : w892357 g} (𝒟 : w228282.v974137 g r M 𝔲) (C : B.D.v410370) (C' : B.E.v410370)

structure w328335 (U c c1 w098477 : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  w641148 : w299695.w524132 U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log w098477 ≤ U ∧ 0 < w098477 ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : w870640, (∀ k : w870640, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ w036667 𝒟 C C' K
  ar : w574571 (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (w228768 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', v089376 (B.X r) (w228768 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ v383889 (B.X r) (w228768 𝒟.θ (C.θ M)) (v657442 M 𝔲) V q →
    q' ∈ V ∧ w810138.F.dim (B.X r) (w357546 (w228768 𝒟.θ (C.θ M))) (v657442 M 𝔲 q') = w810138.F.dim (B.X r) (w357546 (w228768 𝒟.θ (C.θ M))) (v657442 M 𝔲 q) ∧ ¬ v383889 (B.X r) (w228768 𝒟.θ (C.θ M)) (v657442 M 𝔲) V q'
  li : ∀ p ∈ w228282.w982834 g r, ∃ T ∈ w228282.v460018 (w228282.v482476 g 𝔲) p, w228282.w642562.w536022 M 𝔲 T ∧ ∀ (k : w870640) [NumberField k], w882505 M ∈ k → (∀ i, w022064 (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (w022064 (w228282.co M T) i)) ∧ (w773707 k (w022064 (w228282.co M T))).ncard ≤ U
  w570589 : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w703009 M T k y → w703009 M T' k y' →
    (w654877 k (w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T'))) (ht y / A + A ^ c1) ∨ w775760 𝔲 (A ^ c1) T T') ∧
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧
      (T' ∉ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) T) ∨ v261831 M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ w903345 𝔲 (E 170 R') T')
  w436026 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : w870640) [NumberField k] ξ, w830832 C y k ξ → C.w231743 k y' → w581521.H.v721114 B.D y (A ^ c) ∨
    w654877 k (fun O => w581521.H.w839332 C y O ∨ (w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y')) O ∧ y' ∉ w581521.w059429 (B.D.w499190 3) {y})) (ht ξ / A + A ^ c)
  w251239 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : w870640) [NumberField k₀] [NumberField k], C'.w231743 k₀ y → k₀ ≤ k → C'.w231743 k y' →
    w219439 B.E (A ^ c) y y' ∨ w654877 k (w337852 (w022064 (C'.θ 3 y)) (w022064 (C'.θ 3 y'))) (w909225 k₀ / A + (A + finrank ℚ k) ^ c)
  w922490 : ∀ y (k : w870640) [NumberField k] ξ (t : ℝ), w830832 C y k ξ → w654877 k (w581521.H.w839332 C y) t → ht ξ ≤ c * (w909225 k + t + (finrank ℚ k : ℝ) ^ 2)
  w038708 : ∀ y ∈ B.D.X, ∀ (k : w870640) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = w022064 (C.θ M y) i) → (∃ ξ, w830832 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (w098477 : ℂ) = 1 → w337852 (w022064 (C.θ M y)) (w022064 (C.θ M y')) O → w337852 (w022064 (C.θ 3 y)) (w022064 (C.θ 3 y')) O ∧
        (¬ w581521.H.w839332 C y O → y' ∈ w581521.w059429 (B.D.w499190 3) {y} → y' ∈ w581521.w059429 (B.D.w499190 M) {y})
  w695730 : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ w810138.F.dim (B.X r) (w357546 (w228768 𝒟.θ (C.θ M))) (v657442 M 𝔲 p) = k ∧ w775760 𝔲 N s.1 p.1 ∧ w219439 B.E N (B.v687841 p) (B.v687841 s)) →
    (∀ p ∈ T, ∀ q ∈ T, w478944 ((w228768 𝒟.θ (C.θ M)) p) ((w228768 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, v383889 (B.X r) (w228768 𝒟.θ (C.θ M)) (v657442 M 𝔲) V p
  hb : ∀ x ∈ V, ¬ v383889 (B.X r) (w228768 𝒟.θ (C.θ M)) (v657442 M 𝔲) V x → ∀ (k k₁ : w870640) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = w022064 (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → w882505 M ∈ k →
      (∀ i, w022064 (𝒟.θ x.1) i ∈ k) → w703009 M x.1 k₁ y → w228282.w642562.w536022 M 𝔲 x.1 → w654877 k (v261831 M 𝔲 x.1) t →
        ht y ≤ U * (w909225 k + t + finrank ℚ k + (ht α' + ht ω))

theorem w499190 {U c β : ℕ} (w091210 : w299695.w524132 U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_, w938564 w091210 ?_⟩ <;>
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem w879493 (h0 : w228282.w642562.v019152) {k : w870640} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : v674267 (x * y) ≤ v674267 x + v674267 y := by
  have e := w992191 h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show v674267 (x * y) = _ from e, show v674267 x = _ from w992191 h0 k ⟨x, a⟩, show v674267 y = _ from w992191 h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem w273571 (k : w870640) [NumberField k] : 0 ≤ w909225 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] w299695.E in
theorem v537254 (a : w481439) {U c c1 w098477 μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : w328335 𝒟 C C' U c c1 w098477 α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : w574571 α d H) (A2 : w574571 (Sum.elim α (w022064 ((w228768 𝒟.θ (C.θ M)) p))) d t) (w887069 : ¬ v383889 (B.X r) (w228768 𝒟.θ (C.θ M)) (v657442 M 𝔲) V p) :
    w574571 (Sum.elim α (w022064 ((w228768 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      v089376 (B.X r) (w228768 𝒟.θ (C.θ M)) σ p p' ∧ (w903345 𝔲 (E 170 (E 1 U)) p'.1 ∨ w581521.H.v721114 B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨w091210, ⟨l1, w441057, w013148, w763331, w116464, w343697⟩, ⟨K, w496529, w413455, F⟩, w957340, ne, cf, li, w570589, w436026, w251239, w922490, w038708, w695730, hb⟩ := J
  have A := w810138.w557246.w329596 a.G.f.w464591
  have h0 := a.h0
  obtain ⟨q0, w330112, w087246, w105579, w358612⟩ := w499190 w091210 w441057 rfl
  have bQ := w091210.E 1
  generalize E 1 U = Q at *
  have w383021 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) w091210)
  obtain ⟨β, hβ, q0, w330112, w087246⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast w330112, by exact_mod_cast w087246⟩
  have w643057 : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have w160042 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [w643057]
  have w609173 := w570589 _ w160042 Q (by omega) q0
  have lL := Real.log_natCast_nonneg w098477
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have w492572 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at w087246
  refine or_iff_not_imp_right.2 fun w266061 => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, w534253, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have w790841 : x ∈ B.X r := ⟨w534253.1, ex ▸ pm.2⟩
  have w785338 : ∀ {κ : Type} (v : κ → ℂ), w478944 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have w485854 : w478944 ((w228768 𝒟.θ (C.θ M)) p) ((w228768 𝒟.θ (C.θ M)) x) := w357994 ((𝒟.sep _ pm.1 _ w534253.1).2 (w228282.w884074 _ w534253)) (ex ▸ w785338 _)
  obtain ⟨w591753, -, w289926⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, w790841, w485854⟩ hp w887069
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have w260716 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → v089376 (B.X r) (w228768 𝒟.θ (C.θ M)) σ x x' →
      ¬ w903345 𝔲 (E 170 Q) x'.1 ∧ ¬ w581521.H.v721114 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s w391106 => not_or.1 fun u =>
    w266061 ⟨σ, x', fun i => s (some i), ⟨pm, w391106.2.1, w958780 (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [w606481 w391106, w175206 w485854]; ext i; simp [w022064])⟩, u.imp_right fun ⟨U, Y, n1, w570428, w074350, w809400, w888237⟩ => ⟨U, Y, n1, w570428, w074350, w809400, w888237.trans w330112⟩⟩
  obtain ⟨w706241, w131407⟩ := w260716 (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨w790841, w790841, w785338 _⟩
  clear w266061
  obtain ⟨dg, -, -⟩ := w273801 h0 A2
  obtain ⟨-, Ha, H0⟩ := w273801 h0 A1
  obtain ⟨w041300, w815879, -⟩ := w273801 h0 w957340
  rw [← w175206 w485854] at dg ⊢
  have w452954 : ∀ o, v674267 (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(w815879 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (w022064 ((w228768 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : w870640) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, w614456⟩ : ∃ (k : w870640) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := w041300.elim dg
    have w988070 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, w842983 ⊥ fun i => w810138.w557246.w351632 k₀ (w988070 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 w988070)))).trans d0⟩
  have w402393 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → w521768 O σ → ∀ a ∈ (⊥ : w870640), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ w471619 ⊥ ξ i
  replace w496529 := w496529 k (mk (.inl none))
  obtain ⟨m1, w066881⟩ := F.v509008 a w790841 w496529 fun i => mk (.inr i)
  obtain ⟨w916867, w501970⟩ := hn k (w496529 F.z) m1
  replace w916867 : ∀ i, IsAlgebraic ℚ (w368920 𝒟 C C' x i) := Sum.rec w916867 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, w066881 i⟩ : k))
  obtain ⟨k₁, _, w980861, w330046, w501970, w097384⟩ : ∃ (k₁ : w870640) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, w368920 𝒟 C C' x i ∈ k₁) ∧
      (w773707 k (w368920 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := w842983 k w916867
    have u : (w773707 k (w368920 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (w066881 i)).trans (s' _ (w066881 i)).symm))
      (w228282.w642562.w295469 k _ fun i => w471619 k (w368920 𝒟 C C' x) (Sum.inl i)).1).trans w501970
    exact ⟨_, this, le_sup_left, w471619 k _, u, w228282.w642562.w518627 A k w916867 u⟩
  obtain ⟨y, w715738⟩ : ∃ y, w703009 M x.1 k₁ y := ⟨_, (F.w715738 w790841 (w496529.trans w980861) w330046).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = w022064 (C.θ M x.2) i := ⟨fun i => ⟨_, w066881 (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, w044465, w033666⟩, lv⟩ := w038708 _ w790841.2 k ω (w496529 F.w209388) (w496529 F.w966821) hω
  obtain ⟨w859823, w430513⟩ := w228282.w642562.w295469 ⊥ k mk
  obtain ⟨𝒮, w042600, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = w773707 ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨w859823.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ w859823.diff]; exact (Set.ncard_le_ncard Set.diff_subset w859823).trans w430513⟩
  have w930011 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, w774279, w932084⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := w228282.w642562.w506348 𝒮 (fun i w005195 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ v089376 (B.X r) (w228768 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (w022064 ((w228768 𝒟.θ (C.θ M)) x')) = w005195 ∧
      w775760 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ w219439 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.v687841 x') (B.v687841 x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have w468464 : 2 ≤ β * 2 ^ i := w643057.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine w312980 w468464 (fun f => w695730 x w790841 (w810138.F.dim (B.X r) (w357546 (w228768 𝒟.θ (C.θ M))) (v657442 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans w468464)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, w391106⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' w391106 w591753 w289926
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (w774279.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have w253539 := w552000 y
  have z0 := w552000 z
  have w797567 := w273571 k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have w279962 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + w909225 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + w909225 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w247127 w187560 w850106 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w247127 (sq_nonneg _)) ((v081207 w643057 w932084 u v).2.2.2 s w187560 w850106)
  have w692547 := fun i u c' v w w247127 => le i u c' v w 0 w247127 le_rfl (sq_nonneg _)
  simp only [add_zero] at w692547
  obtain ⟨w900349, hl⟩ : ∃ w900349, w900349 = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := w228282.w642562.v930162.w214457 a.G.f.w464591 ⊥ 1 one_pos w402393 _ ξ k 𝒮
    (fun t => w900349 + U ^ 3 * ((ht y + ht z + w909225 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log w098477 + Y))) hk w042600 fun w005195 h' k' _ w219224 w685637 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := w042600.le h'
      obtain ⟨w630743, w367541⟩ := hj fun i => σ₀ (ξ i)
      show w654877 k' _ (w900349 + U ^ 3 * ((ht y + ht z + w909225 k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log w098477 + Y)))
      generalize j _ = i at w630743 w367541 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (w228282.w642562.w733012 a.wt h0 k' (w219224 (mk (.inl o))) (w685637 (.inl o)) ho (w452954 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (w228282.w642562.w510723 A a.wt ⊥ k k' hk one_pos w402393 w916867 w501970 s0 w219224 w685637
        (t := (ht y + ht z + w909225 k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log w098477 + Y)) (by positivity) fun σ w624511 s2 k₃ _ w156463 w894543 w258653 => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have w886459 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := w413455 σ (w886459 none)
      obtain ⟨x', w391106, e⟩ := F.w391106 a s1 w790841
      have e' : Sum.elim a' (w022064 ((w228768 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (w606481 w391106) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.w715738 w790841 (w496529.trans w156463) w894543
      obtain ⟨p2, r2⟩ := F.w715738 w391106.2.1 (w496529.trans w156463) (e ▸ w258653)
      have hy := (w711638 h0 fun i => (p1.2.2 i).trans (w715738.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + w909225 k by linarith only [z0, w797567])
      have hz := (w711638 h0 fun i => (r1.2 i).trans (w044465.2 i).symm).trans_le (show ht z ≤ ht y + ht z + w909225 k by linarith only [w253539, w797567])
      have A2 := (v081207 w643057 w932084 w630743 l1).2.1.trans' w643057
      rw [← e]
      rcases w367541 with rfl | w770535
      · by_cases o : x'.1 ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) x.1)
        · refine w228282.w642562.w654877.mono (w907449 a.wt w763331 ((w436026 _ w160042 _ _ k₃ _ r1 r2.1).resolve_left w131407) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨w492338 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.w278090 w790841 w391106.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ w391106.2.1.2 O v (w492338 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [w692547 0 w630743 _ le_rfl _ hz]
        · exact ((w609173 _ _ k₃ _ _ p1 p2).2.resolve_right (w260716 _ _ w886459 w391106).1).mono (fun O m => ⟨w492338 m .inl, .inl o⟩)
            (by linarith only [lL, w692547 0 w630743 _ l1 _ hy])
      rcases (w570589 _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, w247127, w⟩
      · exact w.mono (fun O m => w492338 m .inl) (by linarith only [lL, w692547 i w630743 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, w207706, w816711⟩ := w427369 σ hk (k₃ := k₃) (fun t u => (w624511 t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (w886459 o) (w156463 (mk (.inl o)))) fun i => w258653 (.inr (.inl i)))
      rcases w251239 _ A2 _ _ k₀ (k ⊔ k₀) ⟨w144755 w391106.2.1, inferInstance, s1 _ F.w111714 ▸ w207706 _ (w496529 F.w111714), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.w879939 s1 w391106) (s, t)) (w207706 _ (w066881 (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨w144755 w790841, inferInstance,
          le_sup_left (a := k) (w496529 F.w111714), fun s t => le_sup_left (a := k) (w066881 (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (w770535 ⟨x', ⟨σ, w886459, w391106⟩, e', ⟨𝔮, N₁, w247127.trans (v081207 w643057 w932084 w630743 l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le w156463 w816711)).1 v).mono (fun O m => w032220 (w492338 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i w630743 _ le_rfl (w909225 k₀) _ (by linarith only [f1, w253539, z0]) (Nat.cast_nonneg _) f2])
  have w389279 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + w909225 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + w909225 k) / β + Y :=
    fun c' v u w => (w692547 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le w643057) (v081207 w643057 w932084 (Nat.zero_le _) v).2.1) le_rfl)
  have w564077 := two_pos.trans_le w643057
  have e2 := (w922490 _ k z _ w044465 (((w436026 _ w160042 _ _ k z w044465 w044465.1).resolve_left w131407).mono (fun _ => .inl)
    (w389279 _ le_rfl _ (by linarith only [w253539, w797567])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w441057) (by positivity))
  have w694113 := hb x w591753 w289926 k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + w909225 k) / β + Y)) (by positivity) (w496529 F.z) m1 w715738 nm
    (((a.wt k).2.2.2 k₁ _ _ U w980861).2 w097384 (((w609173 _ _ k₁ y y w715738 w715738).2.resolve_right w706241).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (w389279 _ l1 _ (by linarith only [z0, w797567]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (w711638 h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have w837314 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast w358612
  obtain ⟨w574061, w727708⟩ := v952775 (X := d + H + 2) w253539 z0 w797567 w383021 w492572 H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 w930011)
    (le_trans (by exact_mod_cast w614456) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) w013148 (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj w087246 w105579 w837314 e1 e2
    (w033666.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w441057) (by positivity))) w694113
  have w468464 : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have w679305 : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at w468464 w679305 w574061 w727708 ⊢
  have w413276 : (1 : ℝ) ≤ Q := by linarith only [w837314, w383021]
  have w742726 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [w468464]) w413276).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le w413276 (by linarith only [w468464])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, w570428⟩ := w228282.w642562.w831879 h0 𝒟.α (x := w810138.F.v343061 (w228282.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => w330046 (.inl (i, _))⟩
    (fun i => ((w273801 h0 ⟨k₁, inferInstance, y, le_rfl, w715738.2.2, w574061⟩).2.1 (i, _) :)) (w253539.trans w574061) w116464
  have w074350 := w764603 h0 n1 w570428
  rw [w228282.w642562.w782959 𝒟 (w056784.P.w849590 n0)] at w074350
  have w809400 := (w273801 h0 ⟨k, inferInstance, ω, le_rfl, hω, w727708⟩).2.1
  have w752523 := w253539.trans w574061
  have w888237 := mul_le_mul_of_nonneg_right w837314 w752523
  have w539055 := le_mul_of_one_le_left w752523 w413276
  obtain ⟨k₂, n₂, w, w747348, w583709, w462446⟩ := w786984 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [w679305, w742726, w539055, w752523])
    · exact (congrArg v674267 (mul_div_mul_comm _ _ _ _)).trans_le ((w879493 h0 (m1 (i.1.1, i.2.1)) (w066881 (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (w074350 _) (w809400 (i.1.2, i.2.2))).trans (by linarith only [w888237, w752523])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, w747348, w583709, w462446.trans (w056784.P.v952775 bQ w468464 (by linarith only [w413276]))⟩
end w837530.w946992
