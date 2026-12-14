import P.M15797
import P.M80583
import P.M13837
import P.M90030
import P.M81413
import P.M69782
import P.M19678

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379
open v476208
open HahnSeries (single)
open w049587 w024080

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem w978992 (C : w569116 A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem w889373 (C : w569116 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext n
  simp [w569116.v688623, w569116.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem w360944 {N : ℕ} (C : w569116 A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).v812463 co p = ρ (C.v812463 co p) := rfl

private theorem w367578 (w930249 : v754175) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : w371391 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : w575226 1 Φ)
    (w412930 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : w575226 1 Ψ)
    (w124298 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', w763155, hcomm⟩ := (((w930249.w700253 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at w763155
  have w295639 : w371391 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, w412930, BaseChange.w611220, map_one]
  have := (w930249.root A' a (y.map ρ) ha hu' w295639).unique ⟨hΨ, w124298⟩ ⟨w763155, h1⟩
  intro z
  rw [this, hcomm]

private theorem w350031 (C : w569116 A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).w635591 Ψ S = ρ (C.w635591 Φ S) := by
  unfold w569116.w635591
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [w569116.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem w622859 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem w289120 {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem w620428 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem w565478 (hg : 0 < g) {S : Finset ℕ} (hS : w147810 g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem w548810 {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem w596749 : w988187 := by
  intro cells w445718 w848280 w728490 w734324 w597970 g N S₀ co hg w209012 w734129 hrange S hS
  obtain ⟨U, _, t, w854751, ht, w792005, w702593, hsurj, huniv, w700477⟩ := w728490 g N S₀ co hg w209012 hrange
  have w930249 := cells.w930249
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let w450218 := w854751.map ιB
  have hCB : w450218.v225906 := BaseChange.w121456 ιB w792005
  have w371273 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have w120696 : w371391 (2 * g) (w450218.v688623 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    w938072.w551201 hCB le_rfl _
  obtain ⟨w844064, ⟨w124114, w135879⟩, -⟩ := w930249.root _ (2 * g) (w450218.v688623 X) (by omega) (w620428 hg w371273) w120696
  obtain ⟨m0, hm0⟩ : ∃ m, m = w450218.w635591 w844064 S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let w473844 := w450218.map lam
  have w686387 : w473844.v225906 := BaseChange.w121456 lam hCB
  have w262778 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, w371273, map_one]
  have w780970 : w473844.v688623 (lam ∘ X) = (w450218.v688623 X).map lam := w889373 w450218 lam X
  obtain ⟨w550791, ⟨w592778, w630017⟩, -⟩ := w930249.root _ (2 * g) (w473844.v688623 (lam ∘ X)) (by omega)
    (w620428 hg w262778) (w938072.w551201 w686387 le_rfl _)
  have w507974 : ∀ z, w550791 (z.map lam) = (w844064 z).map lam :=
    w367578 w930249 lam (by omega) (w620428 hg w371273) w120696 w124114 w135879 w592778 (by rw [← w780970]; exact w630017)
  have w454687 : w473844.w635591 w550791 S = lam m0 := by
    rw [w350031 w450218 lam w507974 S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', w674016, w700722⟩ := (w930249.move _ g w473844 1 w550791 S w686387 w592778 hS).1
    (by rw [w454687]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (w854751.v812463 co p)) (Sum.elim X fun _ => ιB t)
  have w940233 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine w041046.w624885 γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (w041046.w764089 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (w854751.v812463 co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have w393235 := w548810 (L := Localization.Away m0) m0 w940233 γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨w366876, w430840, w730233, w924408⟩ := w445718.1 _ _ γ₀ w940233
  obtain ⟨ν₁, hν₁, w437305, w292288⟩ := w445718.1 _ _ γ₁ w393235
  have hfB := w700477 _ ιB w366876 w430840 (w730233 (Sum.inr (Sum.inr 0))) (fun p => w730233 (Sum.inl p))
  have w524057 : ∀ j, w488775 ν₁ (ex^[20 * (g + j + 1)] g) (w473844.f j) :=
    w700477 _ (lam.comp ιB) ν₁ hν₁ (w437305 (Sum.inr (Sum.inr 0))) (fun p => w437305 (Sum.inl p))
  obtain ⟨w437522, w968562, w544475⟩ := w924408 m0 _ (hm0 ▸ w657228 w848280 w734324 w366876 w430840 hg hCB w371273
    (w730233 (Sum.inr (Sum.inr 0))) X (fun h => w730233 (Sum.inr (Sum.inl h))) hfB w124114 w135879 S)
  have hw : w473844.w635591 w550791 C'.w658876 * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [w674016, w454687, IsLocalization.Away.mul_invSelf]
  obtain ⟨w083319, hcoeff⟩ := w455182 w848280 w734324 w597970 ν₁ hν₁ hg w686387 hC' w262778
    (w437305 (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => w437305 (Sum.inr (Sum.inl h))) w524057 w592778 w630017 w700722 hw
    (w437305 (Sum.inr (Sum.inr 1)))
  obtain ⟨w575483, w659027, w871645⟩ := w292288 _ _ w083319
  have htop : C'.top < 2 * g := by
    simpa [w569116.top, w674016] using w565478 hg hS
  choose w955793 w637147 hQe using fun h : Fin (2 * g) =>
    w292288 ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have w046396 : ∀ p, co p ∈ w740608 g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose w196408 w064445 hQz using fun p : Fin N =>
    w292288 (C'.v812463 co p) _ (by
      have hp := w046396 p
      simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let w455039 : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let w452174 : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim w452174 fun _ => w455039 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim w452174 fun i => w455039 (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, w452174, w455039, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, w452174, w455039, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (w455039 0) - 1, rename e₀ w437522 * X (w455039 1) - 1,
        rename e₁ w575483 * X (w455039 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (w452174 h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (w955793 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (w196408 p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (w749534.w728065 g (k := 109 * g + 68) (by omega))
  have w740289 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := w749534.w595182 g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := w749534.w938894 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have w148147 : ∀ j, v992012 (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact w668918 w740289 _
      · exact w912172 (w903527 he₀ w968562) _
      · exact w912172 (w903527 he₁ w659027) _
    · show v992012 _ (if h.1 ∈ S₀ then X (w452174 h) else 0)
      split_ifs
      · exact w721313 (by omega) _
      · exact w231464 _
    · show v992012 _ (if h.1 ∉ S then rename e₁ (w955793 h) else 0)
      split_ifs
      all_goals first
        | exact w231464 _
        | exact w586498 (s := ex^[109 * g + 68] g + 1) (by omega) (w903527 he₁ (w637147 h))
    · exact w586498 (by omega) (w327469 (w903527 he₁ (w064445 p)) _)
  have w471838 : ex^[109 * g + 68] g + 3 ≤ w531275 g := by
    have h1 := w749534.w196191 (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := w749534.w357308 (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := w254011 (w226374 co w734129 hrange) E w148147
  refine ⟨P, fun i => w586498 w471838 (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w455039 k) = u k :=
    fun u k => by simp [w455039]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w452174 h) = b h := fun u h => by simp [w452174]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (rename e₀ w437522) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (rename e₁ w575483) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (rename e₁ (w955793 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (rename e₁ (w196408 p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, w055743, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, w055743 h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let w425399 : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have w744408 : ∀ a, w425399 (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have w249483 : ∀ h, w425399 (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have w768485 : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have w321248 : IsUnit (small g : R) := ⟨⟨_, _, w768485, by rw [mul_comm]; exact w768485⟩, rfl⟩
  have w784561 : C.map ρ = w450218.map w425399 := by
    rw [← hσ, w978992, w978992]
    congr 1
    exact RingHom.ext fun a => (w744408 a).symm
  have w332601 : (C.map ρ).v225906 := BaseChange.w121456 ρ hC.1
  have w622183 : (C.map ρ).w658876 = S₀ := hC.2.2.2
  have w332264 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, w425399 (γ₀ k) = Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show w425399 (ιB _) = ρ (C.v812463 co p)
      rw [w744408, ← hσ, w360944]
    · show w425399 (X h) = Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w452174 h)
      rw [w249483, hvb]
    · show w425399 (ιB t) = Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w455039 0)
      rw [w744408, hvu, hu]
  have w863246 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (w425399 m0), w425399 m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = w425399 a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.v812463 co p)
      rw [hψ, w744408, ← hσ, w360944]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w452174 h)
      rw [hψ, w249483, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w455039 0)
        rw [hψ, w744408, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u)) (w455039 1)
        rw [hvu]
        refine w289120 (a := w425399 m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have w336429 : ∀ hm : IsUnit (w425399 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).w864198 S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm w055743
    have w330884 : C.map ρ = w473844.map (IsLocalization.Away.lift m0 hm) := by
      rw [w784561, w978992]
      exact congrArg w450218.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have w080484 : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, w249483]
    obtain ⟨Φ', w763155, hcomm⟩ := (((w930249.w700253 _).2 1).2 w550791 w592778).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.v187437 (IsLocalization.Away.lift m0 hm) w700722 w763155 hcomm
    rw [map_one] at w763155 hiso
    refine ⟨fun h hh => w055743 h (w622183 ▸ hh), BaseChange.w121456 _ hC', w674016, Φ', by rw [w330884]; exact hiso, ?_⟩
    rw [w330884, w080484, w889373, hcomm, w630017, BaseChange.w611220, map_one]
  have normal : ∀ hm : IsUnit (w425399 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).v645707 := by
    intro hm w055743 heq
    refine ⟨((cells.w628867 R g (C.map ρ) hg w321248 w332601).1 S b _ (w336429 hm w055743)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [w569116.map, w674016] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have w055743 : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (w622183.symm ▸ hh)
    obtain ⟨-, w675665, w105040, w921237, w406057, w139835⟩ := hD.1
    obtain ⟨w062325, w876295, w573702⟩ := (((w930249.w700253 _).2 1).2 w844064 w124114).2.2.1 R w425399
    rw [map_one] at w876295
    have w607654 : (C.map ρ).v688623 b = (w450218.v688623 X).map w425399 := by
      rw [w784561, ← w889373]
      congr 1
      exact funext fun h => (w249483 h).symm
    have w378552 : w371391 (2 * g) ((C.map ρ).v688623 b) := w938072.w551201 w332601 le_rfl b
    have w076390 : w921237 = w062325 := (w930249.root R (2 * g) _ (by omega) (w620428 hg w768485) w378552).unique
      ⟨w406057.1, w139835⟩ ⟨w876295, by rw [w607654, w573702, w135879, BaseChange.w611220, map_one]⟩
    have hm : IsUnit (w425399 m0) := by
      have hu := (w930249.move R g (C.map ρ) 1 w921237 S w332601 w406057.1 hS).2 ⟨D, w675665, w105040, w406057⟩
      rw [w076390, w784561, w350031 w450218 w425399 w573702 S, ← hm0] at hu
      exact hu
    have w404953 : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.w628867 R g (C.map ρ) hg w321248 w332601).1 S b _ (w336429 hm w055743)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : w425399 m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨w768485, ?_, ?_⟩, w055743, fun h hh => ?_, fun p => ?_⟩
    · rw [w622859 γ₀ e₀ _ w425399 (w332264 u hu0) w437522, w544475]
      exact h1
    · rw [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) w575483, w871645, ← BaseChange.w314033, ← w404953]
      exact hD.2.2.mul_val_inv
    · rw [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) (w955793 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [w105040]; exact hh)
      rw [w404953] at this
      exact this
    · rw [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) (w196408 p), hQz p, ← w360944, ← w404953, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, w055743, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := w289120 h0 w768485
    rw [w622859 γ₀ e₀ _ w425399 (w332264 u hu0) w437522, w544475] at h1
    have hm : IsUnit (w425399 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) w575483, w871645] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨w336429 hm w055743, normal hm w055743 fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) (w955793 h), hQe h] at this
    · rw [BaseChange.w314033]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [w360944, ← hQz p, ← w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) (w196408 p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨w918091, w860464, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := w289120 h0 w768485
    have w752010 : u' 0 = ρ (σ t) := w289120 w918091 w768485
    rw [w622859 γ₀ e₀ _ w425399 (w332264 u hu0) w437522, w544475] at h1
    rw [w622859 γ₀ e₀ _ w425399 (w332264 u' w752010) w437522, w544475] at w860464
    have hm : IsUnit (w425399 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [w622859 γ₁ e₁ _ _ (w863246 u hu0 hm h1) w575483, w871645] at h2
    rw [w622859 γ₁ e₁ _ _ (w863246 u' w752010 hm w860464) w575483, w871645] at h2'
    funext k
    fin_cases k
    · exact hu0.trans w752010.symm
    · exact w289120 h1 w860464
    · exact w289120 h2 h2'

end w439130.w705092.w541206.v228379
