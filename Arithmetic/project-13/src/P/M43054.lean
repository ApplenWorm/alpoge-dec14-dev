import P.M87570
import P.M23085

section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.v621234
open w439130.V.v621234.w047766 w439130.V.v621234.v349639
open w439130.w966260.Core (v827334 w647678)
open w357961.w080701 (w702044)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : v995985 Φ η ψ ζ)

private theorem w712996 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    w864373 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (w864373 v u μ) := by
  simp only [w864373, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem w800567 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    w864373 (v * w) u μ = w864373 v u μ * w864373 w 1 μ := by
  simp only [w864373, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem w228544 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.w734346 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.w734346 b D v u f) := by
  simp only [v995985.w734346, v995985.w464261, w712996, map_mul, map_pow]

private theorem w998360 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.w734346 b D (v * w) u f = 𝒞.w734346 b D v u f * 𝒞.w734346 b D w 1 f := by
  simp only [v995985.w734346, v995985.w464261, w800567, Pi.mul_apply]
  ring

private theorem w024867 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.w734346 b (D + D') v u f = 𝒞.w734346 b D v u f * v f.2 ^ D' := by
  simp only [v995985.w734346, pow_add]
  ring

private theorem w851951 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.w553362 inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.w553362 inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [v995985.w553362, Sum.elim_inl, v995985.v493246]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, w712996]
  · simp [v995985.w553362]
  · simp [v995985.w553362]

private theorem w732398 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.w553362 inv (v * w) u f i = 𝒞.w553362 inv v u f i * 𝒞.w553362 inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [v995985.w553362, Sum.elim_inl, v995985.v493246]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, w800567]
  · simp only [v995985.w553362, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [v995985.w553362, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem w372214 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : w548559.w560912 S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, w548559.w265716 Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    w548559.w265716 Ψ 0 m (𝒞.w553362 inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [v995985.w553362, Sum.elim_inl, v995985.v493246]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [w864373] using hw μ.1
  · simpa [v995985.w553362] using hw (inv f.2)
  · simpa [v995985.w553362] using (hw g).mul (hw (inv f.2))

private theorem w479494 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : w548559.w560912 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, w548559.w265716 Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    w548559.w265716 Ψ 0 m (𝒞.w734346 b D w 1 f) := by
  simp only [v995985.w734346, v995985.w464261, w864373, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).v712382 (by ring)
end Classes

private abbrev w605624 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev w022976 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  v129527 (v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def w226030 (ι : Type) (ρ : w300491 p Φ (w605624 p Φ s n)) :
    w300491 p Φ (w022976 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def w139977 (ι : Type) : w300491 p ι (w022976 p Φ ι s n) :=
  w300491.map C (w317477 p (fun _ : ι => n) (v129527 (w702044 p) fun _ : Φ => n))

private theorem w602894 (hn : 0 < n) {N : ℝ} {ρ : w300491 p Φ (w605624 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ (w702044 p) 1 (N * v957260 p 1 J)) (f : Φ) :
    w548559.w265716 (w576041 (K := w702044 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (w226030 ι ρ f) :=
  w548559.w265716.v122109.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact w305349 (hρ f j (by omega))

private theorem w651195 (hn : 0 < n) (N : ℝ) (i : ι) :
    w548559.w265716 (w576041 (K := w702044 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (w139977 p Φ s n ι i) :=
  fun j hj => by
    rw [w139977, w300491.map, WittVector.map_coeff, w711854.w181528 (by omega : j < n),
        one_mul]
    exact w130398 _

private theorem w988924 (hn : 0 < n) (N : ℝ)
    {z : w300491 p ι (w022976 p Φ ι s n)}
    (hz : ∀ i, w548559.w265716 (w576041 (K := w702044 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : v129527 (w702044 p) fun _ : ι => n} (hR : R ∈ w271546 p _ (w702044 p) 1 k) :
    ev (w702044 p) _ z R ∈
      (w576041 (K := w702044 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine w548559.w560912.w380315 _ w909709 w513544 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (w017895 p hn a k).1 (w606670.1 hR a ha)
    change w724118 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def w808088 : (v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[w702044 p] v129527 (w702044 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (w702044 p) _) X

private theorem w397497 (a : v174850 fun _ : Φ => n) (r : v129527 (w702044 p) fun _ : Φ => n) :
    w808088 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (w702044 p) (v129527 (w702044 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem w948358 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ w271546 p _ (w702044 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a → H.coeff a = 0)) :
    w808088 p Φ n H ∈ w271546 p _ (w702044 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : v957260 p 1 a ≤ k := by
    rw [w017895 p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : v129527 (w702044 p) fun _ : Φ => n) ∈ w271546 p _ (w702044 p) 1 k := by
    rw [w606670]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [w397497]
  exact w294710 (hH a).1 h1

variable (p s n) in
private def w593185 (ρ : w300491 p Φ (w605624 p Φ s n)) (J : v174850 fun _ : Fin s => n)
    (P : v129527 (w702044 p) fun _ : Φ => n) : v129527 (w702044 p) fun _ : Φ => n :=
  w808088 p Φ n ((ev (w702044 p) _ (w139977 p Φ s n Φ * w226030 Φ ρ) P).coeff J)

private theorem w040578 (hn : 0 < n) {N : ℕ} {ρ : w300491 p Φ (w605624 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ (w702044 p) 1 (N * v957260 p 1 J)) {t : ℕ}
    (J : v174850 fun _ : Fin s => n) (w513829 : v957260 p 1 J ≤ t) {k : ℕ} {P : v129527 (w702044 p) fun _ : Φ => n}
    (hP : P ∈ w271546 p _ (w702044 p) 1 k) : w593185 p s n ρ J P ∈ w271546 p _ (w702044 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := w988924 hn (N : ℝ)
    (fun f => ((w651195 (s := s) hn (N : ℝ) f).mul (w602894 (ι := Φ) hn hρ f)).v712382
        (by ring)) hP
  refine w948358 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact w606670.2 fun b hb => ((w606670.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg N))

variable (p s n) in
private def w595271 {η ψ ζ : Type} [Fintype η] (𝒞 : v995985 Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : w300491 p Φ (w605624 p Φ s n)) (f : ψ × Φ)
    (R : v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n) :
    w022976 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.w734346 b E (w226030 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (w702044 p) _ (w139977 p Φ s n (ζ ⊕ Option Φ) * 𝒞.w553362 inv
        (w226030 (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem w148353 (hn : 0 < n) {N : ℝ} {ρ : w300491 p Φ (w605624 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ (w702044 p) 1 (N * v957260 p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : v995985 Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ w271546 p _ (w702044 p) 1 k) :
    w595271 p s n 𝒞 inv b E ρ f R ∈
      (w576041 (K := w702044 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := w576041 (K := w702044 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, w548559.w265716 Ψ 0 (n - 1) (w226030 (ζ ⊕ Option Φ) ρ g) := w602894 hn hρ
  have w640775 : (𝒞.w734346 b E (w226030 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    w821464 Ψ (by simpa using w479494 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have w000881 := w988924 hn N (z := w139977 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.w553362 inv (w226030 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((w651195 hn N i).mul (w372214 𝒞 inv hw f i)).v712382 (by ring)) hR
  unfold w595271
  simpa only [zero_add] using Ψ.mul w640775 w000881
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (w702044 p) S]

variable (n) in
private def w957468 (v : w300491 p Φ S) (y : w300491 p ι S) :
    (v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[w702044 p] S :=
  aevalTower (ev (w702044 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def w689022 (v : w300491 p Φ S) (y : w300491 p ι S) :
    (w022976 p Φ ι s n) →ₐ[w702044 p] w343906 p S s n t :=
  (Ideal.Quotient.mkₐ (w702044 p) _).comp (mapAlgHom (w957468 n v y))

private theorem w985526 (v : w300491 p Φ S) (y : w300491 p ι S)
    (P : w022976 p Φ ι s n) :
    w689022 s t v y P = Ideal.Quotient.mk (w363190 p S s n t)
      (MvPolynomial.map (w957468 n v y : (v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem w691343 (v : w300491 p Φ S) (y : w300491 p ι S) (P : w605624 p Φ s n) :
    w689022 s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (w702044 p) _ fun f => WittVector.map (algebraMap S (w343906 p S s n t))
          (v f)).toRingHom
        (fun x : v973332 (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (w689022 (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (w702044 p) _ fun f => WittVector.map (algebraMap S (w343906 p S s n t))
          (v f)).toRingHom
        (fun x : v973332 (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [w689022, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, w957468,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, v642294]
      exact (w968919 (IsScalarTower.toAlgHom (w702044 p) S (w343906 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [w689022, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          w511317, w300491.map,
        WittVector.map_coeff, w711854.w995281]
  exact DFunLike.congr_fun h P

private theorem w762805 (v : w300491 p Φ S) (y : w300491 p ι S)
    (ρ : w300491 p Φ (w605624 p Φ s n)) (f : Φ) :
    WittVector.map (w689022 s t v y).toRingHom (w226030 ι ρ f) =
      w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) f := by
  rw [w226030, map_add, map_one, w834502]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact w691343 v y _

private theorem w546366 (v : w300491 p Φ S) (y : w300491 p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (w689022 s t v y).toRingHom
        (w139977 p Φ s n ι i)) =
      WittVector.truncate n (w584929 p S s n t (y i)) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff, w584929, WittVector.map_coeff, w139977, w300491.map,
      WittVector.map_coeff,
    w711854.w181528 (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    w689022, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, w957468,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, v642294]
  rfl

private theorem w273736 {ρ : w300491 p Φ (w605624 p Φ s n)} (v : w300491 p Φ S)
    {v' : w300491 p Φ (w343906 p S s n t)}
    (hv' : ∀ g, w647678 n (v' g) (w584929 p S s n t (v g) *
      w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) g))
    (P : v129527 (w702044 p) fun _ : Φ => n) :
    ev (w702044 p) _ v' P = w689022 s t v v
        (ev (w702044 p) _ (w139977 p Φ s n Φ * w226030 Φ ρ) P) := by
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun g => ?_) P
  rw [w711854.w763967.2 (hv' g)]
  simp only [w300491.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [w546366, w762805]

private theorem w293538 (v : w300491 p Φ S)
    (H : v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : Φ => n) :
    w957468 n v v H = ev (w702044 p) _ v (w808088 p Φ n H) := by
  have h : w957468 n v v = (ev (w702044 p) _ v).comp (w808088 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, w957468, w808088, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, w957468, w808088, aevalTower_X, w695311]
  exact DFunLike.congr_fun h H

private theorem w432634 (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : v995985 Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : w300491 p Φ (w605624 p Φ s n)} (v : w300491 p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : w300491 p Φ (w343906 p S s n t)}
    (hv' : ∀ g, w647678 n (v' g) (w584929 p S s n t (v g) *
      w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) g))
    (f : ψ × Φ) (R : v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n) :
    w011551 (𝒞.w734346 b E v'
        (fun j => Units.map (w584929 p S s n t :
            WittVector p S →* WittVector p (w343906 p S s n t)) (u j)) f) R
        (𝒞.w553362 inv v'
          (fun j => Units.map (w584929 p S s n t :
              WittVector p S →* WittVector p (w343906 p S s n t)) (u j)) f) =
      algebraMap S (w343906 p S s n t) ((𝒞.w734346 b E v u f).coeff 0 ^ p ^ (n - 1)) *
        w689022 s t v (𝒞.w553362 inv v u f) (w595271 p s n 𝒞 inv b E ρ f R) := by
  set Ψ := w689022 s t v (𝒞.w553362 inv v u f) with hΨ
  set w := w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) with w381514
  set u' := fun j =>
    Units.map (w584929 p S s n t : WittVector p S →* WittVector p (w343906 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (w226030 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => w762805 v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (w022976 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (w343906 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.w734346 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.w734346 b E v u f).coeff 0) *
        Ψ ((𝒞.w734346 b E (w226030 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.w734346 b E v' u' f).coeff 0 =
        (𝒞.w734346 b E ((fun g => w584929 p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← w228544, ← w228544]
      refine congrArg (fun x => 𝒞.w734346 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, w998360, WittVector.mul_coeff_zero, hu', w228544, w584929, WittVector.map_coeff,
        ← hw, ← h1,
      w228544, WittVector.map_coeff]
    rfl
  have he : ev (w702044 p) _ (𝒞.w553362 inv v' u' f) R =
      Ψ (ev (w702044 p) _ (w139977 p Φ s n (ζ ⊕ Option Φ) * 𝒞.w553362 inv
          (w226030 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [w968919]
    refine DFunLike.congr_fun (w480998 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.w553362 inv v' u' f i) =
        WittVector.truncate n (𝒞.w553362 inv
            ((fun g => w584929 p S s n t (v g)) * w) u' f i) := by
      rw [← w851951, ← w851951]
      refine congrArg (fun x => 𝒞.w553362 inv x _ f i) (funext fun g => ?_)
      exact w711854.w763967.2 (hv' g)
    rw [e1, w732398, map_mul, hu', w851951]
    simp only [w300491.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [w546366]
    congr 1
    all_goals first | rfl | rw [w851951] | rw [← hw, ← h1, w851951]
  rw [w011551, hg, he, w595271, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def w833949 (ζ : Type) : v129527 (w702044 p) (fun _ : Option Φ => n) →ₐ[w702044 p] v129527 (w702044 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (w702044 p) _ fun o => w317477 p (fun _ : ζ ⊕ Option Φ => n) (w702044 p) (Sum.inr o)

private theorem w552842 {ζ S : Type} [CommRing S] [Algebra (w702044 p) S] (z : w300491 p (ζ ⊕ Option Φ) S)
    (X : v129527 (w702044 p) fun _ : Option Φ => n) :
    ev (w702044 p) _ z (w833949 p n ζ X) = ev (w702044 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (w702044 p) _ z).comp (w833949 p n ζ) = ev (w702044 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, w833949, w695311]
    rw [w711854.w181528 (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, w695311]
    rfl
  exact DFunLike.congr_fun h X

private theorem w288907 {ζ : Type} (hn : 0 < n) {X : v129527 (w702044 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ w271546 p _ (w702044 p) 1 c) : w833949 p n ζ X ∈ w271546 p _ (w702044 p) 1 c := by
  have h : aeval (fun v : v973332 (fun _ : Option Φ => n) =>
      (w317477 p (fun _ : ζ ⊕ Option Φ => n) (w702044 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (w548559.w178168 (w702044 p) fun v : v973332 (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine w548559.w560912.w380315 _ (w548559.w957124 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ a)
      (fun v : v973332 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [w711854.w181528 v.2]
      exact w548559.w901833 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (w017895 p hn a c).1 (w606670.1 hX a ha))
  have e : w833949 p n ζ X = aeval (fun v : v973332 (fun _ : Option Φ => n) =>
      (w317477 p (fun _ : ζ ⊕ Option Φ => n) (w702044 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, w606670]
  intro b hb
  rw [w017895 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem w608890 [Finite Φ] (clear : w309416) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : v995985 Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : v129527 (v129527 (w702044 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ w271546 p _ (w702044 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a → H.coeff a = 0)) :
    ∃ R' : v129527 (w702044 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ w271546 p _ (w702044 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (v : w300491 p Φ S) (u : η → (WittVector p S)ˣ),
        ev (w702044 p) _ (𝒞.w553362 inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          w957468 n v (𝒞.w553362 inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : v129527 (w702044 p) fun _ : Φ => n) (hh : h ∈ w271546 p _ (w702044 p) 1 c) =>
      clear p (w702044 p) Φ n c h hn hh
  choose w007812 w914978 w325312 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * w833949 p n ζ (w007812 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : v957260 p 1 a ≤ k := by
      rw [w017895 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n) ∈ w271546 p _ (w702044 p) 1 k := by
      rw [w606670]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := w288907 (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (w606670.2 fun b hb => le_of_eq (w423200.1 (w914978 (H.coeff a) (hH a).1) b hb))
    simpa using w294710 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : v174850 fun _ : ζ ⊕ Option Φ => n) (r : v129527 (w702044 p) fun _ : Φ => n),
        w957468 n v (𝒞.w553362 inv v u f) (monomial a r) =
          ev (w702044 p) _ v r * ev (w702044 p) _ (𝒞.w553362 inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (w702044 p) (fun _ : Φ => n) v).toRingHom
          (fun x : v973332 (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.w553362 inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.w553362 inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, w552842, e, w325312 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem w949211 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (w350180 y))
  have w759487 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le w759487 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := w571671 _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (w702044 p) S]

private theorem w688478 (T : w300491 p (Fin s) S) (N : v129527 (w702044 p) fun _ : Fin s => n) :
    ev (w702044 p) _ ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) N =
      Ideal.Quotient.mk _ (ev (w702044 p) _ (w300491.map C T + w317477 p _ S) N) := by
  have e : (fun i => w584929 p S s n t (T i)) + w511317 p S s n t =
      w300491.map (Ideal.Quotient.mkₐ (w702044 p) (w363190 p S s n t) :
        (v129527 S fun _ : Fin s => n) →+* w343906 p S s n t) (w300491.map C T + w317477 p _ S) := by
    rw [w300491.v984210]
    congr 1
  rw [e, ← w968919, Ideal.Quotient.mkₐ_eq_mk]

private theorem w964274 (T : w300491 p (Fin s) S) (N : v129527 (w702044 p) fun _ : Fin s => n)
    (J : v174850 fun _ : Fin s => n) :
    (ev (w702044 p) _ (w300491.map C T + w317477 p _ S) N).coeff J = ev (w702044 p) _ T (D p _ J N) := by
  classical
  rw [v393700 (w300491.map C T) (w317477 p _ S) N (s := insert J (w073250 p _ (w702044 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem w874520 : w135773 := by
  intro clear a G G' w424931 w518335 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨w536946, hcomp, w700477⟩ := hvalid
  obtain ⟨N, w729139, hN⟩ := w518335 γ Φ Unit s 𝓜 I g w536946 hcomp w700477
  refine ⟨n * N * t, w949211 w424931 w729139, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, w799057⟩ := hN p (w702044 p) n (t + 1) c hn hc
  have w694965 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ (w702044 p) 1 ((N : ℝ) * v957260 p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have w141809 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
      (Θ : WittVector p S)
      (v : w300491 p Φ S), w281707 𝓜 p c T Θ v → ∃ (w223361 : WittVector p (w343906 p S s n t))
        (v' : w300491 p Φ (w343906 p S s n t)),
        w281707 𝓜 p c ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) w223361 v' ∧
        ∀ g, w647678 n (v' g) (w584929 p S s n t (v g) *
          w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) g) := by
    intro S _ _ T Θ v w167635
    have hc' : ∀ g, w584929 p S s n t (WittVector.map (algebraMap (w702044 p) S) (c g)) =
        WittVector.map (algebraMap (w702044 p) (w343906 p S s n t)) (c g) := fun g => by
      ext j
      simp only [w584929, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (w702044 p) S (w343906 p S s n t) _).symm
    have w180136 := w895456 𝓜 (w584929 p S s n t) w167635
    simp only [hc'] at w180136
    have w379503 : ∀ J' : v174850 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ v957260 p 1 J' →
        ev (w702044 p) _ (w511317 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [w970789, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact w799057 (w343906 p S s n t) (fun i => w584929 p S s n t (T i))
      (w511317 p S s n t) (w584929 p S s n t Θ) (fun f => w584929 p S s n t (v f)) w180136 w379503
  refine ⟨fun J P => w593185 p s n ρ J P, fun J w513829 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := w040578 hn w694965 J w513829 hP
    refine w606670.2 fun b hb => ((w606670.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, w897961⟩ := hP f
    have hY := w148353 (s := s) hn w694965 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        w271546 p _ (w702044 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a →
          ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨w606670.2 fun b hb => ((w606670.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', w480605, w619919⟩ := w608890 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at w480605, ?_⟩
    intro S _ _ T Θ v u w167635
    obtain ⟨w223361, v', w575759, hv'⟩ := w141809 S T Θ v w167635
    have w365541 := w897961 (w343906 p S s n t) _ w223361 v'
      (fun j => Units.map (w584929 p S s n t :
          WittVector p S →* WittVector p (w343906 p S s n t)) (u j)) w575759
    rw [w273736 v hv', w432634 hn 𝒞 𝓜.inv b E v u hv' f R, w985526,
      w985526, ← v642294, ← map_mul] at w365541
    have hcoeff := w485408 w365541 w513829
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        w293538] at hcoeff
    have hh := (w536946 (WittVector p S) _ T Θ v (w843271 _ hc) w167635.1 w167635.2.1 w167635.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have w462571 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (w702044 p) _ v (w808088 p Φ n _) = _
    rw [hcoeff, w011551, w619919 S v u, w024867, WittVector.mul_coeff_zero, w462571]
    linear_combination (-((𝒞.w734346 b E v u f).coeff 0 ^ p ^ (n - 1) *
      w957468 n v (𝒞.w553362 𝓜.inv v u f)
          ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro w856897 P P' w728137 S _ _ T Θ v w167635
    obtain ⟨w223361, v', w575759, hv'⟩ := w141809 S T Θ v w167635
    have h := w728137 _ _ w223361 v' w575759
    rw [w273736 v hv', w273736 v hv', ← map_mul, w688478, w985526] at h
    have hcoeff := w485408 h w513829
    rw [w964274, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, w293538, w293538]
    rfl

end w439130.V.v817492
