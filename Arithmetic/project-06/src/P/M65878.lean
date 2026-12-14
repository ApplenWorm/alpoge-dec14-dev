import P.M33156
import P.M88644

noncomputable section
namespace w439130.v819083.w090191
open w351061 NumberField Height MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w798481
open w439130.V.w874488
open Fintype (card)

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private lemma w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : v992012 g P) : v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : w913216 e w x) : w913216 e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, w586498 h hp, w586498 h hq, h0, he⟩

private lemma w462380 {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : w913216 e w x) (h0 : x ≠ 0) : w913216 e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, w190203, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero w190203 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma w668928 {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : v992012 e c) (h0 : aeval w c ≠ 0) :
    w913216 e w (aeval w c)⁻¹ :=
  ⟨1, c, w002415 e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma w850792 (P : Pair) (b : Fin (P.M + 1)) : w913216 1 P.x (P.x b) :=
  ⟨X b, 1, w721313 b, w002415 1, by simp, by simp⟩

private lemma w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private lemma v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

private lemma v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma v701206 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [w557432 z (sub_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := v939105 z hy hi
  rw [mul_inv_cancel₀ h0, v511997] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma v082918 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : v294081 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [w557432 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (w557432 z (hf i)).symm

private lemma w921950 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set w362677 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval w362677 P : K) = aeval w P := comp_aeval_apply w362677 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval w362677 P) = aeval (fun l ↦ z.φ (w362677 l)) P :=
    comp_aeval_apply w362677 z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval w362677 P).2, ?_⟩
  rw [← h1, w557432 z (aeval w362677 P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (w557432 z (hw l)).symm))

private lemma w722807 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : v294081 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set w961900 : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (w961900.det : K) = M.det :=
    (RingHom.map_det z.A.subtype w961900).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, w557432 z w961900.det.2]
  refine (RingHom.map_det z.φ w961900).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (w557432 z (hM i j)).symm)

private lemma v422543 {P : Pair} {e : ℕ} {F : Type} [Field F] {z : v294081 P.K F}
    (hz : w883391 e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : w913216 e P.x y⁻¹) : z.val y ≠ 0 :=
  (v122144 z hy (hz _ hi) h0).1

private lemma w936188 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma w509911 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w936188, w936188] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma w443546 {P : Pair} {F : Type} [Field F] [NumberField F] (z : v294081 P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, v511997]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma w615555 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, w004267⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold w522146
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have w759487 : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (w004267 b)⟩
  exact Function.monotone_iterate_of_id_le w759487 (show 1 ≤ 9 by norm_num) b

end w439130.v819083.w090191

namespace w439130.v819083
open w351061 NumberField Height MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w798481
open w439130.V.w874488
open w439130.v819083.w090191
open Fintype (card)

theorem w753034 : w218147 := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu w513829 F _ _ z hz
  obtain ⟨hR, w560534⟩ := hC g P T hP
  obtain ⟨w197245, w083319⟩ := w560534 hD
  have w048693 := w615555 hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [w048693.1, w048693.2]
  have w839725 : g ≤ G' g := by nlinarith
  have w596979 : 1 ≤ G' g := by nlinarith
  have w633919 : G g ≤ G' g := w048693.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have w799057 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → w913216 e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (w326829 he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ w799057 w596979 (w850792 P b)
  have hxg : ∀ l, w913216 g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, w002415 g, w002415 g, by simp, by simp⟩
    · exact w326829 h0 (w850792 P l)
  have w222067 : ∀ s l, P.w107538 s (P.x l) ∈ z.A := fun s l ↦ w799057 w633919 (w197245 (P.x l) s (hxg l))
  have w598513 : ∀ β i, u β i ∈ z.A := fun β i ↦ w799057 w839725 (hu β i)
  have w062565 : ∀ s β i, P.w107538 s (u β i) ∈ z.A := fun s β i ↦ w799057 w633919 (w197245 _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ w513829 β (by
    rw [Pair.w965591]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have w167023 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ w799057 w839725 (w462380 (hu β i) (hu0 β i))
  have w353089 : ∀ β, z.val (P.w965591 (u β)) ≠ 0 := fun β ↦
    v422543 hz (w799057 w633919 (w083319 (u β) (hu β))) (w513829 β)
      (w326829 w633919 (w462380 (w083319 (u β) (hu β)) (w513829 β)))
  have w239323 : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (w921950 z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have w359842 : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have w255757 : ∀ s l, P.w107538 s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact w222067 _ _
    | inr b => exact w222067 _ _
  have w436378 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (w921950 z Y w359842 F).2.symm
  have w233430 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (w921950 z Y w359842 F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have w349868 : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb w221876 w528665 using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have w401770 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, w349868]
    exact w221876 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have w000881 : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have w713276 : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← w000881]; exact w528665 b
    rw [w000881]
    refine v422543 hz (w239323 _) w713276 (w326829 h2g (w668928 P.x ?_ w713276))
    exact w903527 _ (w954167 none (hRb b))
  choose num den hnum hden w567160 hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have w439650 : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have w166180 : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have w833284 : ∀ b, v992012 (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine w586498 ?_ (w903527 _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, v992012 (2 * (g + 1) ^ 4) (p k) ∧ v992012 (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨w586498 hgg (w903527 _ (hnum k.1 k.2)),
      w586498 hgg (w903527 _ (hden k.1 k.2))⟩
  have w190203 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    v422543 hz (w239323 _) (w567160 k.1 k.2)
      (w326829 w839725 (w668928 P.x (hden k.1 k.2) (w567160 k.1 k.2)))
  have htan : v732650 ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.w107538 s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [w436378, w401770, v767216]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), w436378, aeval_rename, w349868]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun w573381 ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ w573381)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.w107538 s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [v511997]
      · simp [h, Ne.symm h, v767216]
    · have hch := w936188 (P.w107538 s) Y (ρ i)
      rw [w401770, map_zero] at hch
      rw [← v767216 z, hch, v082918 z _ fun l ↦ mul_mem (w233430 _) (w255757 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [v939105 z (w233430 _) (w255757 s l), w436378]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [w436378, w436378, w166180, w439650]
    refine ⟨w190203 k, ?_⟩
    rw [← v939105 z (w239323 _) (w598513 _ _), hnd]
  have w764751 : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.w107538 s (u k.1 k.2)) =
      ∑ l, z.val (P.w107538 s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := w509911 (P.w107538 s) Y (p k) (q k) (u k.1 k.2)
      (by rw [w166180, w439650]; exact hnd k.1 k.2)
    simp only [w436378]
    rw [← v939105 z (w233430 _) (w062565 _ _ _), key,
      v082918 z _ fun l ↦ mul_mem (w255757 s l) (sub_mem (w233430 _) (mul_mem (w233430 _) (w598513 _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [v939105 z (w255757 s l) (sub_mem (w233430 _) (mul_mem (w233430 _) (w598513 _ _))),
      v701206 z (w233430 _) (mul_mem (w233430 _) (w598513 _ _)), v939105 z (w233430 _) (w598513 _ _)]
  have w286920 : ∀ β, w015344 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.w107538 s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.w965591 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.w107538 s (u β t)) / z.val (u β t)).det = _
    rw [Pair.w965591, w722807 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, v939105 z (w062565 s β t) (w167023 β t),
        (v122144 z (w598513 β t) (w167023 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (w062565 j β i) (w167023 β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard w833284 hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.w107538 s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.w107538 s (u k.1 k.2))) htan hquot w764751 with hex | w660186
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := w660186 (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [w286920]; exact w353089 _)
      (fun w ↦ by rw [w286920]; exact w353089 _)
    have w596599 : w449595 (w015344 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.w107538 s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        w449595 (fun β ↦ z.val (P.w965591 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [w449595, w286920]
    rw [← w596599]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with w736681
    have w152520 : 0 ≤ H := logHeight_nonneg _
    have w450578 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact w443546 z _
      | inr b => exact w443546 z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ w450578 l
        _ = _ := by simp [Fintype.card_sum]
    have w083233 : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have w688553 : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast w083233
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left w688553 w152520]

end w439130.v819083
