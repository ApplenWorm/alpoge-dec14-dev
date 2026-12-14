import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix MvPolynomial
open w933418 (v088177)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : v088177} {n N : ℕ}

theorem w567191 (P : w544874 A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : w295602 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [w544874.ad, v654344, Matrix.sum_apply, map_sum]

theorem w102187 (L : w148367 N) (ψ : B →+* B') (x : w295602 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem w965678 (ψ : B →+* B') : (w454723 s B).map ψ = w454723 s B' := by
  ext i j; by_cases h : i = j <;> simp [w454723, diagonal_apply, h]

theorem w506041 (g : w427199 N B) (x : w295602 N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem w566072 (L : w148367 N) (g : w427199 N B) (x : w295602 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem w380565 {P : w544874 A s.N n} {φ : A →+* B} {g : w427199 s.N B} (h : w452882 P φ g) (ψ : B →+* B') :
    w452882 P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, w102187] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [w544874.ad, v654344, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [w544874.ad, v654344, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [w566072, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, w567191, w965678] at e
    simpa [Function.comp_def] using e

theorem w373679 (g : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (w582664 (Int.castRingHom B) g Q) = w582664 (Int.castRingHom B') (g.map ψ) Q := by
  unfold w582664
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem w481330 {P : w544874 A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : w427199 s.N B}
    (h : v463352 P 𝒬 φ g) (ψ : B →+* B') : v463352 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨w380565 h.1 ψ, fun Q hQ => ?_⟩
  rw [← w373679, h.2 Q hQ, MvPolynomial.map_map]

theorem w494870 (a b : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (w582664 (Int.castRingHom B) a Q) := by
  unfold w582664
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem w281622 (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom B) (1 : w427199 N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold w582664
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w566774 (g : w427199 N B) (Q : MvPolynomial (Fin N) ℤ) :
    w582664 (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold w582664
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem w161254 {P : w544874 A s.N n} {φ : A →+* B} {g g' : w427199 s.N B} (hg : w452882 P φ g) (hg' : w452882 P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * w454723 s B = w454723 s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with w573381
    have hy : y = g' *ᵥ v := by rw [w573381, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← w573381]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : w454723 s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * w454723 s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = w454723 s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem w768845 {P : w544874 A s.N n} {φ : A →+* B} {g h : w427199 s.N B} (hg : w452882 P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * w454723 s B = w454723 s B * h) :
    w452882 P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem w130082 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem w832701 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : w427199 s.N k) :
    u * w454723 s k = w454723 s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [w454723, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact w130082 h2 _ _ this
  · intro hc
    ext i j
    simp only [w454723, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem w836625 : w336298 := by
  intro w449808 w775401 w323817 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, w387345, w417157, hk⟩ := w775401 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, w592180, hw⟩ := sh.w739279
  obtain ⟨⟨w151872, hI⟩, -, -⟩ := sh.inv
  obtain ⟨w809109, -, w859586⟩ := w449808 s.N l H w592180
  refine ⟨N₁ * 2 * w151872.factorial * w809109.factorial, by positivity, ?_⟩
  intro p e hp w237598 he k _ _ _ x hx
  have w713276 : ∀ m : ℕ, m ∣ N₁ * 2 * w151872.factorial * w809109.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact w237598 (h0.trans hm)
  have w192049 : (N₁ : k) ≠ 0 := w713276 _ ⟨2 * w151872.factorial * w809109.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast w713276 2 ⟨N₁ * w151872.factorial * w809109.factorial, by ring⟩
  have w906234 : (w151872.factorial : k) ≠ 0 := w713276 _ ⟨N₁ * 2 * w809109.factorial, by ring⟩
  have w916902 : (w809109.factorial : k) ≠ 0 := w713276 _ ⟨N₁ * 2 * w151872.factorial, by ring⟩
  have w850667 : w476069.v364617 w151872 (⊤ : Subring k) := ⟨(w151872.factorial : k)⁻¹, trivial, inv_mul_cancel₀ w906234⟩
  have w314744 : w476069.v364617 w809109 (⊤ : Subring k) := ⟨(w809109.factorial : k)⁻¹, trivial, inv_mul_cancel₀ w916902⟩
  obtain ⟨hex, huniq⟩ := hk k x w192049
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set w196953 : k →+* k := iterateFrobenius k p e with w456588
  have w617340 : ∀ a, w196953 a = a ^ p ^ e := fun a => by simp [w196953, iterateFrobenius_def]
  have w644548 : w196953.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, w617340, hx]
  have w295084 : v463352 P 𝒬 x (g.map w196953) := by
    have := w481330 hg w196953
    rwa [w644548] at this
  obtain ⟨w459517, w598513, huG⟩ := w161254 hg.1 w295084.1
  have w418463 : IsUnit (g.map w196953).det := (isUnit_iff_isUnit_det _).mp w295084.1.1
  have w565316 : ∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) (g * (g.map w196953)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [w494870, hg.2 Q hQ, ← w295084.2 Q hQ, ← w494870, mul_nonsing_inv _ w418463, w281622]
  have w593586 := hI k w850667 (g * (g.map w196953)⁻¹)
  have w524233 : g * (g.map w196953)⁻¹ ∈ w476069.G H (w476069.w095070 ⊤ μ) ⊤ := by
    rw [w593586.2 μ]
    refine ⟨w593586.1.2 ⟨⟨w459517, by rw [← hL]; exact w598513⟩, w565316⟩, fun i j hij => ?_⟩
    have e1 := (w832701 h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, w208087, ht⟩ := w859586 (w476069.w095070 ⊤ μ) k w196953 (p ^ e) 1 hq w314744 (fun a => by simp [w617340])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ w524233
  have w982066 := hI k w850667 t
  obtain ⟨w449538, w895881⟩ := (w982066.2 μ).1 w208087
  obtain ⟨⟨htU, htA⟩, w351318⟩ := w982066.1.1 w449538
  have w681929 : t * w454723 s k = w454723 s k * t := (w832701 h2 t).2 fun i j hij => by
    have e1 := w895881 i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : v463352 P 𝒬 x (t * g) := by
    refine ⟨w768845 hg.1 ⟨htU, by rw [hL]; exact htA, w681929⟩, fun Q hQ => ?_⟩
    rw [w494870, w351318 Q hQ, ← w566774, hg.2 Q hQ]
  have hfix : (t * g).map w196953 = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map w196953 = t * (g * (g.map w196953)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ w418463, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, w003997⟩ := huniq (t * g) hg'
  have w726112 : w196953.comp y = y := w003997 _ ⟨by rw [RingHom.comp_assoc, hy1, w644548], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have w415551 : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) w726112
    simpa [w617340] using e1
  obtain ⟨R', _, ψ, y', het, hy', w292917⟩ := w323817 A R k ι y p e hp he w387345 w415551
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, w481330 w417157 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], w292917⟩

end w581521.w704916
