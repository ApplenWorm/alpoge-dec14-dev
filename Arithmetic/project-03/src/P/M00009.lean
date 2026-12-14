module
public import P.M31713
public import P.M35508
public import P.M15473
public import P.M33268

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def w405588 (ν : v100803 R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def w094632 (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem w247532 (n k : ℕ) (P : R[X]) :
    (w094632 n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [w094632, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem w445032 (n : ℕ) (P : R[X]) : w829881 n (w094632 n P) := by
  refine ⟨by simp [w247532], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [w247532, show k ≠ n by omega, show ¬k < n by omega]

private theorem w075991 {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : w829881 n (P.map f)) :
    (w094632 n P).map f = P.map f := by
  ext k
  rw [coeff_map, w247532, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem w531788 {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : v126896 d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * w984790 d (u.map (mapRingHom f)) q = f (∑ q, L q * w984790 d u q) := by
  simp [w984790, coeff_map, map_sum]

private theorem v322891 {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace w405588

variable {ν : v100803 R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : w405588 ν s π φ) (hs : s' ≤ s) : w405588 ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : w767388 G) {i j b n : ℕ}
include hG

theorem v105279 (h : w405588 ν (G^[j] b) π φ) (hij : i ≤ j) : w405588 ν (G^[i] b) π φ :=
  h.mono (hG.w324033 hij le_rfl)

theorem eq (h : w405588 ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.v796781 hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem v185148 (h : w405588 ν (G^[i + 1] b) π φ) : w405588 ν.v185148 (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.w940624 hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem w275045 (h : w405588 ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.v185148.size p ≤ G^[i] b)
    (hq : ν.v185148.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.v185148 hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem v951357 (h : w405588 ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.v185148.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.w940624 hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem w961559 (h : w405588 ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.v185148.size q ≤ G^[i] b)
    (hn : w829881 n (q.map φ)) : w829881 n (q.map π) := by
  refine ⟨?_, (h.v105279 hG (i := i + 1) (by omega)).v951357 hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.w940624 hG hq n) (ν.v207317 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem w730560 (h : w405588 ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.v185148.size l ≤ G^[i] b)
    (hq : ν.v185148.size q ≤ G^[i] b) (hn : w974128 n (l.map φ) (q.map φ)) :
    w974128 n (l.map π) (q.map π) := by
  unfold w974128 at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.w940624 hG (ν.v185148.v904578 hG hl hq) n) (ν.v207317 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem w341020 (h : w405588 ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.v185148.size P ≤ G^[i] b)
    (hE : ν.v185148.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.v185148 hG (i := i + 8) (E %ₘ P) (ν.w653387 hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem w543020 (h : w405588 ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : w829881 n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.v185148.size P ≤ G^[i] b) (hE : ν.v185148.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : w829881 n (P.map π) := (h.v105279 hG (i := i + 2) (by omega)).w961559 hG hP hm
  have hP' : ν.v185148.size (w094632 n P) ≤ G^[i + 2] b := by
    refine ν.w810820 hG (i := i + 1) ((w445032 n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [w247532]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.w940624 hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.v105279 hG (i := i + 11) (by omega)).w341020 hG (i := i + 2) (w445032 n P).v730958 hP'
    (hG.up hE (by omega)) (by rwa [w075991 φ hm])
  rwa [w075991 π hπ] at hd'

theorem w097793 (h : w405588 ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.w284285.size P ≤ G^[i] b)
    (hE : ν.w284285.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.v185148 hG (i := i + 9)).w341020 hG hm hP hE hd

theorem v715624 (h : w405588 ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → v126896 d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (w573381 : ∀ a, ν.w284285.size (v a) ≤ G^[i] b)
    (hφ : w693289 (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    w693289 (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (v126896 d)).card ≤ G^[i + 4] b :=
    hG.up (hG.w877672 (hG.w162816 hd)) (by omega)
  have hx : ν.size (∑ q, L a q * w984790 d (v c) q) ≤ G^[i + 5] b :=
    ν.v812981 hG (i := i + 4) hcard fun q _ => ν.v904578 hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.w837634 hG (w573381 c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.w634057 hG (ν.v207317 hG) (ν.v827238 hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← w531788, v322891]; exact hφ a c)
  show ∑ q, π (L a q) * w984790 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [w531788, hxy, v322891]

end w405588

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def w875362 : Set (MvPolynomial ι ℤ) := {q | v992012 s q ∧ MvPolynomial.aeval t q = 0}

theorem w260691 : ∀ q ∈ Ideal.span (w875362 t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (w875362 t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem w037724 : w405588 (w211514 ι) s (Ideal.Quotient.mk (Ideal.span (w875362 t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w861991.1 hr, hφ⟩)

end Relations

end w439130.w250134
