module
public import P.M66201

@[expose] public section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334 w647678)

namespace w047766
open v349639

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)

theorem w895456 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : w884527 𝓜 c T Θ v) :
    w884527 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, w021680 (fun g => f (c g)) (fun i => f (T i)) P = f (w021680 c T P) := fun P => by
    rw [w021680, w021680, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, w930919 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (w930919 c T Θ a) := fun a => by
    rw [w930919, w930919, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem w843271 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : w094771 I c) : w094771 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem w717205 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : v129527 K dep) :
    ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (w317477 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [w695311, w711854.w995281 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem w850502 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : w300491 p ι S)
    (Q : v129527 K dep) : ev K dep (w300491.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (w968919 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def w363190 : Ideal (v129527 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ v957260 p 1 J})

abbrev w343906 : Type := v129527 S (fun _ : Fin s => n) ⧸ w363190 p S s n t

def w511317 : w300491 p (Fin s) (w343906 p S s n t) := w300491.map (Ideal.Quotient.mk _) (w317477 p _ S)

def w584929 : WittVector p S →+* WittVector p (w343906 p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem w970789 {K : Type} [CommRing K] [Algebra K S] (Q : v129527 K fun _ : Fin s => n) :
    ev K _ (w511317 p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← w717205 p]
  exact (w968919 (Ideal.Quotient.mkₐ K (w363190 p S s n t)) (w317477 p _ S) Q).symm

theorem v642294 (x : S) : Ideal.Quotient.mk (w363190 p S s n t) (C x) = algebraMap S (w343906 p S s n t) x := rfl

theorem w485408 {P P' : v129527 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (w363190 p S s n t) P = Ideal.Quotient.mk _ P') {J : v174850 fun _ : Fin s => n}
    (w513829 : v957260 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, w363190, mem_ideal_span_monomial_image] at h
  by_contra w713276
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 w713276)
  have : v957260 p 1 J' ≤ v957260 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, w763942]
    exact le_add_of_nonneg_right (w073840 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ v957260 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : v943885 Φ B s)

variable (n) in
def w322544 (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    v129527 (v129527 K fun _ : Φ => n) (fun _ : v298554 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def w445778 (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : v298554 Φ s => n) fun _ : Fin s => n) →ₐ[K] w343906 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (w322544 𝓜 n κ v u))

theorem w503256 (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ) (P : v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n) :
    w445778 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (w343906 p S s n t)) (v f)).toRingHom
        (fun x : v973332 (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (w343906 p S s n t)) (v f)).toRingHom
        (fun x : v973332 (fun _ : Fin s => n) => (w511317 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [w445778, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, w322544, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, v642294]
      exact (w968919 (IsScalarTower.toAlgHom K S (w343906 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [w445778, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, w511317, w300491.map,
        WittVector.map_coeff, w711854.w995281]
  exact DFunLike.congr_fun h P

def w834502 {A : Type} [CommRing A] [Algebra K A] (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : w300491 p Φ A) (ε : w300491 p (Fin s) A) : w300491 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : v973332 (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem w301384 (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom (w551851 p n ρ f) =
      w834502 ρ (fun g => w584929 p S s n t (v g)) (w511317 p S s n t) f := by
  rw [w551851, map_add, map_one, w834502]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact w503256 𝓜 κ v u _

theorem w330741 (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ) (i : v298554 Φ s) :
    WittVector.truncate n (WittVector.map (w445778 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (w589439 p n i)) = WittVector.truncate n (w584929 p S s n t (κ.w719260 𝓜 v u i)) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff, w584929, WittVector.map_coeff, w589439, w300491.map, WittVector.map_coeff,
    w711854.w181528 (dep := fun _ : v298554 Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, w445778, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, w322544, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, v642294]
  rfl
end Main

end w047766

open w047766 v349639 in
theorem w162218 : w092489 := by
  intro w518335 clear γ Φ B _ s 𝓜 I w536946 hcomp n t hn
  obtain ⟨N, hN⟩ := w518335 γ Φ B s 𝓜 I w536946 hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J w513829 => ?_⟩
  obtain ⟨ρ, hρ, w799057⟩ := hN p (w080701.w702044 p) n (t + 1) c hn hc
  have hG := w790387 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ w271546 p _ (w080701.w702044 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a → ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨w606670.2 fun b hb => ((w606670.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', w480605, w619919⟩ := w719900 (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at w480605, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, w584929 p S s n t (c' g) =
      WittVector.map (algebraMap (w080701.w702044 p) (w343906 p S s n t)) (c g) := fun g => by
    ext j
    simp only [w584929, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (w080701.w702044 p) S (w343906 p S s n t) _).symm
  have w167635 := w895456 𝓜 (w584929 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at w167635
  have w379503 : ∀ J' : v174850 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ v957260 p 1 J' →
      ev (w080701.w702044 p) _ (w511317 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [w970789, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨w223361, v', w575759, hv'⟩ := w799057 (w343906 p S s n t) (fun i => w584929 p S s n t (T i))
    (w511317 p S s n t) (w584929 p S s n t Θ) (fun f => w584929 p S s n t (v f)) w167635 w379503
  have w365541 := hF (w343906 p S s n t) ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) w223361 v'
    (fun b => Units.map (w584929 p S s n t) (u b)) w575759.1 w575759.2.1 w575759.2.2
  have hv'' : ∀ f, w647678 n (v' f) (((fun f => w584929 p S s n t (v f)) *
      w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) f) := hv'
  have hg0 : (κ.w464261 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.w464261 𝓜 l E v u).coeff 0) *
        (κ.w464261 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) 1).coeff 0 := by
    have e : (κ.w464261 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
        (κ.w464261 𝓜 l E ((fun f => w584929 p S s n t (v f)) *
          w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t))
            (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 := by
      rw [w976310, w976310, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, w987923, w133941, WittVector.mul_coeff_zero, w584929, WittVector.map_coeff]
  have w102971 : ev (w080701.w702044 p) _ (κ.w719260 𝓜 v' (fun b => Units.map (w584929 p S s n t) (u b))) R =
      ev (w080701.w702044 p) _ (fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) *
        κ.w719260 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) 1 i) R := by
    have h := w480998 (K := w080701.w702044 p) (dep := fun _ : v298554 Φ s => n)
      (fun i => w735360 𝓜 κ n (fun b => Units.map (w584929 p S s n t) (u b))
        (fun g => w711854.w763967.2 (hv'' g)) i)
    rw [h, w003590, show κ.w719260 𝓜 (fun f => w584929 p S s n t (v f)) (fun b => Units.map (w584929 p S s n t) (u b))
      = fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) from funext (w107984 𝓜 κ _ v u)]
    rfl
  have w903009 : w445778 𝓜 t κ v u (w452634 p 𝓜 κ n l E ρ R) =
      (κ.w464261 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (w080701.w702044 p) _ (fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) *
        κ.w719260 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom (w551851 p n ρ f)) =
        w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t) :=
      funext fun f => w301384 𝓜 κ v u ρ f
    have w794512 : (fun b => Units.map (WittVector.map (p := p) (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (v129527 (v129527 (v129527 (w080701.w702044 p) fun _ : Φ => n) fun _ : v298554 Φ s => n) fun _ : Fin s => n) →*
          WittVector p (w343906 p S s n t))
        ((1 : Bool → (WittVector p (v129527 (v129527 (v129527 (w080701.w702044 p) fun _ : Φ => n) fun _ : v298554 Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : w445778 𝓜 t κ v u ((κ.w464261 𝓜 l E (w551851 p n ρ) 1).coeff 0) =
        (WittVector.map (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom (κ.w464261 𝓜 l E (w551851 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [w452634, map_mul, map_pow, e1, ← w133941, hw, w794512, w968919]
    congr 1
    refine DFunLike.congr_fun (w480998 (K := w080701.w702044 p) (dep := fun _ : v298554 Φ s => n) fun i => ?_) R
    simp only [w300491.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [w330741, ← w107984 𝓜 κ (WittVector.map (p := p)
      (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom) (w551851 p n ρ) 1 i, hw, w794512]
  have hL : ev (w080701.w702044 p) _ ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q) := by
    have e : (fun i => w584929 p S s n t (T i)) + w511317 p S s n t =
        w300491.map (Ideal.Quotient.mkₐ (w080701.w702044 p) (w363190 p S s n t) :
          (v129527 S fun _ : Fin s => n) →+* w343906 p S s n t)
          (w300491.map C T + w317477 p _ S) := by
      rw [w300491.v984210]
      congr 1
    rw [e, ← w968919, Ideal.Quotient.mkₐ_eq_mk]
  have w065034 : (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q).coeff J = ev (w080701.w702044 p) _ T (D p _ J Q) := by
    classical
    rw [v393700 (w300491.map C T) (w317477 p _ S) Q (s := insert J (w073250 p _ (w080701.w702044 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have w062960 : Ideal.Quotient.mk (w363190 p S s n t) (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (w322544 (K := w080701.w702044 p) 𝓜 n κ v u :
          (v129527 (v129527 (w080701.w702044 p) fun _ : Φ => n) fun _ : v298554 Φ s => n) →+* S) (w452634 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, w365541, hg0, w102971, map_mul, v642294, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← w903009]
    rfl
  have hcoeff : ev (w080701.w702044 p) _ T (D p _ J Q) = (κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (w080701.w702044 p) _ v) (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2)
        ((w452634 p 𝓜 κ n l E ρ R).coeff J) := by
    have := w485408 w062960 w513829
    rw [w065034, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (w536946 (WittVector p S) c' T Θ v (w843271 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have w462571 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, w619919 S v u, w052488, WittVector.mul_coeff_zero, w462571]
  linear_combination (-((κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (w080701.w702044 p) _ v)
    (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2) ((w452634 p 𝓜 κ n l E ρ R).coeff J))) * hab

end w439130.V.v621234
