import P.M19410

section

noncomputable section
namespace w439130.V.v748001
open w357961 w439130.V Polynomial

namespace w547424

section Algebra
variable {S : Type} [CommRing S]

theorem w297617 {d w b t β w296653 : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * w296653) : d * β = w296653 :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem w656938 {d w b t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
        (d * b * t * c * P * u ^ j) * hK)

theorem w875268 {d w b' w296653 t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * w296653) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * w296653) * t * Z = d * w ^ (K - j) * b' * t * c * P) : w296653 * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination w296653 * h - (d * b' * w296653 * t * c * P * w ^ (K - j)) * hq +
        (d * b' * w296653 * t * c * P * u ^ j) * hK)

theorem w669178 {d w b t u Z g : S} {K e : ℕ} (w185869 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w w185869
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem w477695 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem w655923 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem w501665 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem w869664 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1),
        a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) =
        MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def v926054 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def w309995 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (v926054 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem w591856 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (w021680 c x).comp (v926054 γ σ ν) = w021680 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [w021680, v926054])
    (fun i => by rcases i with g | l <;> simp [w021680, v926054])

theorem w611489 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    w021680 c x (w309995 a) = (a.map (w021680 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [w309995, hom_eval₂, w591856, eval_map]
  congr 1
  simp [w021680]

theorem w402711 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    w930919 c x 0 (C a) = w021680 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def w231151 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := w309995 (derivative 𝒜.W)

def w986759 : ℕ := 𝒜.W.natDegree + M + 1

def w478263 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * w309995 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    w309995 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def w730358 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * X) τ

def w350342 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((w730358 𝒜 τ).natDegree + 1),
    (w730358 𝒜 τ).coeff k * (w231151 𝒜 ^ 𝒜.W.natDegree) ^ ((w730358 𝒜 τ).natDegree - k)

theorem w248348 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * w021680 c x (w231151 𝒜) = 1) :
    w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => w021680 c x
          (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * w021680 c x (w231151 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h1 := w104209 (eval₂RingHom (w021680 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((w730358 𝒜 τ).natDegree + 1),
          w021680 c x ((w730358 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [w350342, map_sum]
        simp only [map_mul, map_pow]
        exact w869664 _ _ _ _ hs
    _ = (w730358 𝒜 τ).eval₂ (w021680 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [w730358, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def w681160 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, w309995 (𝒜.β f)

def v198511 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  v926054 γ σ ν 𝒜.D * w231151 𝒜 ^ w986759 𝒜 M * w681160 𝒜 * w350342 𝒜 τ

def v952775 (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => v926054 γ σ ν 𝒜.D * w231151 𝒜 ^ (w986759 𝒜 M - (𝒜.W.natDegree - j)) * w681160 𝒜 *
                w350342 𝒜 τ *
      w478263 𝒜 j
  | .inr (.inl (some i, j)) => w231151 𝒜 ^ (w986759 𝒜 M - j) * w681160 𝒜 * w350342 𝒜 τ *
      w309995 (hasseDeriv j (𝒜.z f i)) * (-w309995 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => v926054 γ σ ν 𝒜.D * w231151 𝒜 ^ (w986759 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, w309995 (𝒜.β g)) * w350342 𝒜 τ *
      w309995 (hasseDeriv j (𝒜.β f)) * (-w309995 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => v926054 γ σ ν 𝒜.D * w231151 𝒜 ^ w986759 𝒜 M * w681160 𝒜 *
      (w231151 𝒜 ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree

def v929462 : v748001 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := v198511 𝒜 M τ
  W := X
  z f w := C (v952775 𝒜 M τ f w)
  β f := C (w231151 𝒜 ^ w986759 𝒜 M * w681160 𝒜 * w350342 𝒜 τ * w309995 (𝒜.β f))
  monic := monic_X

theorem w159858 : v696127 𝒜 M τ (v929462 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (w021680 c x (v198511 𝒜 M τ)) := hD
    simp only [v198511, map_mul, map_pow] at hD'
    have w627317 := isUnit_of_mul_isUnit_left hD'
    have w959680 := isUnit_of_mul_isUnit_left w627317
    have hb := isUnit_of_mul_isUnit_right w627317
    have hd := isUnit_of_mul_isUnit_left w959680
    have hw := (isUnit_pow_iff (by unfold w986759; omega : w986759 𝒜 M ≠ 0)).mp
        (isUnit_of_mul_isUnit_right w959680)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have w000881 : ∀ a, (a.map (w021680 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        w021680 c x (w309995 a) :=
      fun a => (w611489 c x a).symm
    have hχ : ∀ q, w021680 c (x ∘ Sum.map id some) q = w021680 c x (v926054 γ σ ν q) :=
      fun q => (RingHom.congr_fun (w591856 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, w000881]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (w021680 c x (w309995 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => w309995 (𝒜.β g))
          (Finset.mem_univ f))) hb
    refine ⟨by rw [w000881]; exact hbf, fun β hβ => ?_, fun Z w512847 => ?_⟩
    · have h : w021680 c x (v198511 𝒜 M τ) * β =
          w930919 c x 0 (C (w231151 𝒜 ^ w986759 𝒜 M * w681160 𝒜 * w350342 𝒜 τ * w309995 (𝒜.β f))) := hβ
      rw [w402711] at h
      simp only [v198511, map_mul, map_pow] at h
      rw [hχ, w000881]
      exact w297617 hD' h
    have h : ∀ w, w021680 c x (v198511 𝒜 M τ) * Z w = w021680 c x (v952775 𝒜 M τ f w) := fun w => by
      have h' : w021680 c x (v198511 𝒜 M τ) * Z w = w930919 c x 0 (C (v952775 𝒜 M τ f w)) := w512847 w
      rwa [w402711] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = w021680 c x (w478263 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [v952775, v198511, map_mul, map_pow] at hj
      exact w669178 (by unfold w986759; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have w525050 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, w000881, w478263, map_mul, map_pow, map_neg, map_one]
      exact w655923 (by omega)
    · have w493926 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [v952775, v198511, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, w000881, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w656938 (by unfold w986759; omega) hD' hu hj
    · have w493926 := j.isLt
      have hsplit : w021680 c x (w681160 𝒜) =
          w021680 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, w309995 (𝒜.β g)) *
            w021680 c x (w309995 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [w681160, ← Finset.prod_erase_mul Finset.univ (fun g => w309995 (𝒜.β g))
            (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [v952775, v198511, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have w750152 := hD'
      rw [hsplit] at w750152
      simp only [hasseDeriv_map, w000881]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w875268 (by unfold w986759; omega) w750152 hu hj
    · have hj := h (.inr (.inr ()))
      simp only [v952775, v198511, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree := by
        rw [w248348 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have w525050 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact w501665 hu (by omega)
      rw [hτ]
      exact w477695 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show w021680 c x (v198511 𝒜 M τ) ≠ 0
    have hw : w021680 c x (w231151 𝒜) ≠ 0 := by
      rw [w231151, w611489, ← derivative_map]
      exact hW'
    have w133151 : w021680 c x (w309995 𝒜.W) = 0 := by
      rw [w611489]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * w021680 c x (w231151 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have w110546 : w309995 (derivative 𝒜.W) = w231151 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, w021680 c x
        (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have w525050 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * w021680 c x (w231151 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [w478263, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, w110546, map_mul,
            map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(w021680 c x (w231151 𝒜) * w021680 c x (w231151 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [w478263, map_mul, map_pow, w133151, zero_pow h1, mul_zero, zero_mul]
    have ht : w021680 c x (w350342 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := w248348 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => w021680 c x (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : w021680 c x (w681160 𝒜) ≠ 0 := by
      rw [w681160, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [w611489]; exact hβ f
    have hd : w021680 c x (v926054 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, w591856]
      exact hD0
    simp only [v198511, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end w547424

end w439130.V.v748001
