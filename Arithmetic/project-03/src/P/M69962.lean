module
public import P.M37192

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial

structure Cone.w050231 (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  w582376 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.v668546 m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.v668546 m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.w050231.v439092 {𝒞 : Cone} (E : 𝒞.w050231) : Cone :=
  { 𝒞 with
    I := E.I
    w582376 := E.w582376
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    w399424 := fun α i => E.le (𝒞.w399424 α i)
    Δ := E.Δ
    w720922 := E.homogeneous
    w245440 := fun α => (𝒞.w245440 α).trans (E.dvd α)
    span := E.span }

def Cone.w855579 (𝒞 : Cone) (N : ℤ) : 𝒞.w050231 where
  I := 𝒞.I
  le := le_rfl
  w582376 := 𝒞.w582376
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.w720922 α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace w451509

theorem w455346 {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem w312513 {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : w300491 p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((w455346 k S hN).pow n).mul_right_eq_zero.mp h

theorem w455190 {𝒞 : Cone} (E : 𝒞.w050231) {c : ℕ}
    (h : 𝒞.w880395 c) : E.v439092.w880395 c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem w865755 {𝒞 : Cone} (E : 𝒞.w050231) {N : ℕ} (hN : 0 < N)
    (w577065 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.v439092.w276765 g e b p₀) :
    𝒞.w276765 g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have w237598 : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have w290885 : ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S]
      (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.w884527 y → E.v439092.w884527 y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (w577065 G hG).elim fun _ hn =>
      w312513 (w080701.w702044 p) w237598 hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((w455346 (w080701.w702044 p) S w237598).map _).mul hα).pow n)
  obtain ⟨P, w795580, w713276, w451795⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => w290885 _ _ (hx j)
  exact ⟨P, w795580, w713276, fun S _ _ y hy => w451795 S y (w290885 S y hy)⟩

end w451509

end w439130.w611278
