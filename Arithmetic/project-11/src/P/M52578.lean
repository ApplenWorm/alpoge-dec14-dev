import P.M62871

noncomputable section

namespace w403962.w494645

open w357961 Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem w352308 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem w068266 {d w b t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem w864707 {d w b' b t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem w351371 {d w b t u Z g : S} {K e : ℕ} (w185869 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w w185869
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem w979018 {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem w043823 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem w157342 {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem w745171 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def w777494 (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def w069939 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (w777494 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem w690945 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (w002467 c x).comp (w777494 γ σ ν) = w002467 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [w002467, w777494])
    (fun i => by rcases i with g | l <;> simp [w002467, w777494])

private theorem w963573 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    w002467 c x (w069939 a) =
      (a.map (w002467 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [w069939, hom_eval₂, w690945, eval_map]
  simp [w002467]

private theorem w781157 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    w002467 c x (w777494 γ σ ν q) = w002467 c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (w690945 c x) q

variable {ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def w545395 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := w069939 (derivative 𝒜.W)

def w856946 : ℕ := 𝒜.W.natDegree + M + 1

def w482777 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * w069939 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    w069939 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def w015545 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (w482777 𝒜 j * w545395 𝒜 ^ (j : ℕ)) * X) τ

def w209532 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((w015545 𝒜 τ).natDegree + 1),
    (w015545 𝒜 τ).coeff k *
      (w545395 𝒜 ^ 𝒜.W.natDegree) ^ ((w015545 𝒜 τ).natDegree - k)

private theorem w924990 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * w002467 c x (w545395 𝒜) = 1) :
    w002467 c x (w209532 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w015545 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => w002467 c x (w482777 𝒜 j * w545395 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * w002467 c x (w545395 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [w209532, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, w745171 _ _ _ _ hs, ← eval₂_eq_sum_range,
    w015545, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def w507593 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, w069939 (𝒜.β f)

def w053685 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  w777494 γ σ ν 𝒜.D * w545395 𝒜 ^ w856946 𝒜 M * w507593 𝒜 * w209532 𝒜 τ

def w100051 (f : φ) :
    w594081 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => w777494 γ σ ν 𝒜.D * w545395 𝒜 ^ (w856946 𝒜 M - (𝒜.W.natDegree - j)) *
      w507593 𝒜 * w209532 𝒜 τ * w482777 𝒜 j
  | .inr (.inl (some i, j)) => w545395 𝒜 ^ (w856946 𝒜 M - j) * w507593 𝒜 *
      w209532 𝒜 τ * w069939 (hasseDeriv j (𝒜.z f i)) * (-w069939 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => w777494 γ σ ν 𝒜.D * w545395 𝒜 ^ (w856946 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, w069939 (𝒜.β g)) * w209532 𝒜 τ *
      w069939 (hasseDeriv j (𝒜.β f)) * (-w069939 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => w777494 γ σ ν 𝒜.D * w545395 𝒜 ^ w856946 𝒜 M *
      w507593 𝒜 * (w545395 𝒜 ^ 𝒜.W.natDegree) ^ (w015545 𝒜 τ).natDegree

def w342238 : w413887 γ (σ ⊕ Option ν) (w594081 𝒜.W.natDegree M ζ) φ where
  D := w053685 𝒜 M τ
  W := X
  z f w := C (w100051 𝒜 M τ f w)
  β f := C (w545395 𝒜 ^ w856946 𝒜 M * w507593 𝒜 * w209532 𝒜 τ *
    w069939 (𝒜.β f))
  monic := monic_X

theorem w034348 : w608149 𝒜 M τ (w342238 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (w002467 c x (w053685 𝒜 M τ)) := hD
    simp only [w053685, map_mul, map_pow] at hD'
    have w627317 := isUnit_of_mul_isUnit_left hD'
    have w959680 := isUnit_of_mul_isUnit_left w627317
    have hb := isUnit_of_mul_isUnit_right w627317
    have hw := (isUnit_pow_iff (by unfold w856946; omega : w856946 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right w959680)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have w000881 (a) : (a.map (w002467 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        w002467 c x (w069939 a) := (w963573 c x a).symm
    have hχ (q) :
        w002467 c (x ∘ Sum.map id some) q = w002467 c x (w777494 γ σ ν q) :=
      (w781157 c x q).symm
    refine ⟨u, by rw [derivative_map, w000881]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left w959680, fun f => ?_⟩
    have hsplit : w002467 c x (w507593 𝒜) =
        w002467 c x (∏ g ∈ Finset.univ.erase f, w069939 (𝒜.β g)) *
          w002467 c x (w069939 (𝒜.β f)) := by
      rw [w507593, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (w002467 c x (w069939 (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [w000881]; exact hbf, fun β hβ => ?_, fun Z w512847 => ?_⟩
    · have h : w002467 c x (w053685 𝒜 M τ) * β = w002467 c x
          (w545395 𝒜 ^ w856946 𝒜 M * w507593 𝒜 * w209532 𝒜 τ *
            w069939 (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [w053685, map_mul, map_pow] at h
      rw [hχ, w000881]
      exact w352308 hD' h
    have h (w) : w002467 c x (w053685 𝒜 M τ) * Z w =
        w002467 c x (w100051 𝒜 M τ f w) := (w512847 w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = w002467 c x (w482777 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [w100051, w053685, map_mul, map_pow] at hj
      exact w351371 (by unfold w856946; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, w000881, w482777, map_mul, map_pow, map_neg, map_one]
      exact w043823 (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [w100051, w053685, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, w000881, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w068266 (by unfold w856946; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [w100051, w053685, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, w000881]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w864707 (by unfold w856946; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [w100051, w053685, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          w002467 c x (w209532 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (w015545 𝒜 τ).natDegree := by
        rw [w924990 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact w157342 hu (by omega)
      rw [hτ]
      exact w979018 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change w002467 c x (w053685 𝒜 M τ) ≠ 0
    have hw : w002467 c x (w545395 𝒜) ≠ 0 := by
      rwa [w545395, w963573, ← derivative_map]
    have w133151 : w002467 c x (w069939 𝒜.W) = 0 := by rwa [w963573]
    set u := (w002467 c x (w545395 𝒜))⁻¹
    have hu : u * w002467 c x (w545395 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        w002467 c x (w482777 𝒜 j * w545395 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have w525050 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * w002467 c x (w545395          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : w069939 (derivative 𝒜.W) = w545395 𝒜 := rfl
        simp only [w482777, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(w002467 c x (w545395 𝒜) * w002467       c x (w545395 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [w482777, map_mul, map_pow, w133151,   zero_pow h1, mul_zero, zero_mul]
    have ht : w002467 c x (w209532 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := w924990 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : w002467 c x (w507593 𝒜) ≠ 0 := by
      rw [w507593, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [w963573]; exact hβ f
    have hd : w002467 c x (w777494 γ σ ν 𝒜.D) ≠ 0 := by
      rwa [w781157]
    simp only [w053685, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem w937234 {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, w608149 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨w342238 𝒜 M τ, w034348 𝒜 M τ⟩

end w403962.w494645
