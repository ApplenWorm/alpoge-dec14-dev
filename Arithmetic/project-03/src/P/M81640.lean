module

public import P.M63323
public import P.M21302
public import P.M32271
public import P.M90944
public import P.M17836

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571

open MvPolynomial w439130.V.w618655 Fintype w439130.w611278.w960669.w827218

section w026274
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem w235117 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (w382262 ℓ ρ θ u x j) = w382262 ℓ ρ θ u (φ ∘ x) j := by
  simp [w382262, w335257, map_sum, map_mul, map_pow, map_intCast]

def w371836 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  w382262 ℓ ρ θ u X

def w770520 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  w382262 ℓ ρ θ u fun o => o.elim 1 X

def w336278 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (w770520 ℓ ρ θ u) Δ

def w149695 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (w371836 ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem w235924 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (w371836 ℓ ρ θ u j) = w382262 ℓ ρ θ u f j := by
  have h := w235117 (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [w371836, h]
  congr 1
  funext o
  simp

theorem w081013 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (w491099 : A)
    (hY : aeval f Y = aeval f (rename some den) * w491099) :
    aeval f (w149695 ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (w382262 ℓ ρ θ u f)).toRingHom w491099 := by
  rw [w149695, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (w371836 ℓ ρ θ u) (P.coeff i)) = aeval (w382262 ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (w371836 ℓ ρ θ u j)) = w382262 ℓ ρ θ u f from funext (w235924 ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem w517482 {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : w440010 w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (w827218.w223371 T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (w827218.w223371 T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    w364882.w006047.w917247 _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have w579418 := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) w579418
    simpa [Polynomial.coeff_map] using this)
  rw [w364882.w006047.w917247, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem w276690 {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem w115634 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (w770520 ℓ ρ θ u j) = w382262 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := w235117 (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [w770520, h]
  congr 1
  funext o
  cases o <;> simp

theorem w416644 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (w336278 ℓ ρ θ u den Δ) = aeval x den * aeval (w382262 ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [w336278, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (w770520 ℓ ρ θ u j)) = w382262 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (w115634 ℓ ρ θ u x)]

theorem w250619 (C : w827218.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    w762582 C j = T * algebraMap K L (w382262 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := w235117 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, w762582, w382262, w382262, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [w335257, w827218.w223371, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem w111316 (den : MvPolynomial ι ℤ) :
    aeval (w827218.w223371 T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem w019037 (C : w827218.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (w762582 C) Δ ≠ 0 := by
  have h : aeval (w762582 C) Δ = aeval (R := ℚ) (w762582 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem w654604 (C : w827218.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (w336278 C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [w416644]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => w019037 C hΔ ?_
  rw [show w762582 C = fun j => T * algebraMap K L (w382262 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (w250619 C), w276690 hh,
    show (fun j => algebraMap K L (w382262 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ w382262 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem w260650 (hT : Transcendental K T) (C : w827218.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, w021680 C (num o) = aeval (w762582 C) Δ * w827218.w223371 T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : w440010 w x) (hoff : aeval x (w336278 C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [w416644] at hoff
  obtain ⟨w579870, w647932⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ w579870]
  have w780414 : aeval (w827218.w223371 T w) C.Y = aeval (w827218.w223371 T w) (rename some C.den) * C.y := by
    rw [w111316, C.w151690.1]
  have w462571 : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ w579870
  refine ⟨w382262 C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, w647932, ?_, fun o => ?_⟩
  · have hL := w081013 C.ℓ ρ θ u C.Y C.den C.F le_rfl (w827218.w223371 T w) C.y w780414
    have hF : w021680 C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (w382262 C.ℓ ρ θ u (w827218.w223371 T w))).toRingHom C.y = w021680 C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := w517482 hT hx hL
    rw [w081013 C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left w462571
  · set d := (num o).natDegree
    have w695307 : ∀ g : Option ι → L', aeval g (aeval (w371836 C.ℓ ρ θ u) Δ) = aeval (w382262 C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (w371836 C.ℓ ρ θ u j)) = w382262 C.ℓ ρ θ u g from funext (w235924 _ ρ θ u g)]
    have w701094 : aeval (w827218.w223371 T w) (aeval (w371836 C.ℓ ρ θ u) Δ) = aeval (w762582 C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (w827218.w223371 T w) (w371836 C.ℓ ρ θ u j)) = w762582 C from
          funext (w235924 _ ρ θ u (w827218.w223371 T w))]
    have hL : aeval (w827218.w223371 T w) (w149695 C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (w371836 C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, w081013 C.ℓ ρ θ u C.Y C.den (num o) le_rfl (w827218.w223371 T w) C.y w780414,
        show (num o).eval₂ (aeval (w382262 C.ℓ ρ θ u (w827218.w223371 T w))).toRingHom C.y = w021680 C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, w701094, aeval_X]
      ring
    have h1 := w517482 hT hx hL
    rw [map_sub, w081013 C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      w695307, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ w579870
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (w382262 C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (w382262 C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end w026274


section w817985
open w364882.w006047

theorem w204526 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w814784 h (hq.2 k)⟩

theorem w444646 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : v992012 g P) (hq : w596923 g' q) : w596923 (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact w248387 hP (hq.2 k)⟩

theorem w143931 {ι : Type} (o : Option ι) :
    v992012 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (w191211 (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact w721313 i

theorem w333203 {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    v992012 (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (w770520 ℓ ρ θ u j) := by
  have w220495 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), v992012 (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * w335257 ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : v992012 s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := w191211 (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact w248387 hC (w248387 (w248387 (w248387 (w143931 none)
      (w143931 _)) (w266155 (w143931 _) ρ)) (w143931 _))
  exact ((w951798 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ w220495).1

theorem w557390 (hW : v413650) (hI : v612257) (hL : w673210) (hV : v757890) : w795571 := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu w573381 hX C
  obtain ⟨D₁, N, w083519, eqn, base, product, rel, w505463, w731726, hh₁, hsep, w572590, hbase, w728137, w432456, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, w027689, hh₂, w240097, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun w713276 => h ⟨i, w713276⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact w573381 (funext fun j => not_not.mp fun w713276 => h ⟨j, w713276⟩)
  obtain ⟨D₃, p, w877967, hpb, w049386, w589805, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.w016201 _ _) hX C D₂ num hb₂ hnb w027689 hh₂ w240097 hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.w324033 h le_rfl
  have w344415 : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [w344415] at w877967 hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.w016201 _ _
  have w759598 : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have w962674 : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have w850534 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.w397981 s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.v707039 (hG.up (hG.v707039 h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have w484094 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.v707039 (hG.up (hG.v707039 h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.v904578 (hG.up w850534 (by norm_num)) (hG.v904578 w962674 w962674)
  have w295084 : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.v707039 (hG.v707039 hsB w759598) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.v707039 e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := w762582 C with ht
  have w647932 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero w731726 w027689) w049386
  have w795580 : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul w589805).totalDegree w647932
  have w661420 : Δ.IsHomogeneous Δ.totalDegree := by rw [w795580]; exact (hh₁.mul hh₂).mul w589805
  have ht₁ : aeval t D₁ ≠ 0 := w019037 C w731726
  have ht₂ : aeval t D₂ ≠ 0 := w019037 C w027689
  have ht₃ : aeval t D₃ ≠ 0 := w019037 C w049386
  have w107972 : ∀ k, (Polynomial.C (D₂ * D₃) * w083519 k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      w021680 C (w083519 k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * w021680 C (w083519 k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have w815542 : ∀ o, w021680 C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * w827218.w223371 X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * w021680 C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have w295178 : v992012 (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (w336278 C.ℓ ρ θ u C.den Δ) :=
    w248387 C.size.2.2.2.2 ((w951798 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (w248387 (w248387 w505463.1 hb₂) w877967) _ (w333203 C.ℓ ρ θ u C.size.2.2.1))
  have w184347 : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.v904578 (hG.up w484094 (by norm_num)) w295084
    have e2 := hG.v707039 (hG.up w484094 (by norm_num)) e1
    have w694113 := hG.v707039 (hG.up hsB (by norm_num)) e2
    exact hG.up w694113 (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * w083519 k, eqn, base, product, rel, w336278 C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, w647932, w654604 C w647932 w661420⟩, ⟨C.monic, w572590⟩, ?_, ?_, C.indep,
    C.minimal, w815542, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => w260650 hX C Δ _ w815542 L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.w016201 _ _
    refine ⟨C.size.1.trans hsS, w204526 hsS C.size.2.1,
      w814784 (hS (w484094.trans (hle (by norm_num)))) (w248387 (w248387 w505463.1 hb₂) w877967),
      fun o => w204526 (hS (h2B.trans (hle (by norm_num))))
        (w444646 (w248387 w505463.1 w877967) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      w814784 (hS w184347) w295178, w505463.2.1.trans (hS hs1),
      fun k => ⟨w204526 (hS (h2B.trans (hle (by norm_num))))
        (w444646 (w248387 hb₂ w877967) (w505463.2.2.1 k).1),
        w204526 (hS hs1) (w505463.2.2.1 k).2⟩,
      fun k => w814784 (hS hs1) (w505463.2.2.2.1 k), fun k hk => w505463.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨w661420, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases w240097 o k with h | ⟨d, hd, w061861⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul w589805).mul w061861⟩
      rw [w795580]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * w021680 C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * w083519 (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * w021680 C (w083519 (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * w083519 (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * w021680 C (w083519 (product q)) = _
      rw [w728137 q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := w432456 k
    rw [← w107972 k] at h
    exact h
  · have h := hrel
    rw [← funext w107972] at h
    exact h
  · have h := hclosed
    rw [← funext w107972] at h
    exact h

end w817985

end w439130.w611278.w960669.w795571
