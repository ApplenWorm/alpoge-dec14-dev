module
public import P.M58130
public import P.M80595
public import P.M51258
import all P.M51258

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735 w439130.V.w618655
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {A : Type} [CommRing A] {u : w201712 s A} {P : w001041 A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

private theorem w741810 {l : ℕ} {Q : A[X][Y]} (hQ : (w900740 A).w284285.size Q ≤ G^[l] b) :
    w036954 Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (w900740 A).v185148.v951357 hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (w900740 A).v185148.w940624 hG hQ k
    rwa [w153303] at this
  exact hG.v707039 (i := l + 1) (hG.up h1 (by omega)) h2

theorem w001041.w776169.w136241 (h : P.w776169 u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.w841495 (G^[i] b)) (hu : u.w841495 (w900740 A) (G^[i] b)) (hP : P.w841495 (w900740 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : w962455 s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ w714333 p (P.v135461 u c e) (k * p), ∀ (x : w281707 p A) (C : w574486 u x),
        C.w309539 j j' m = r x := by
  classical
  set N : w962455 s.σ.g → A[X][Y] := fun j => u.w136368 c (s.basis j) %ₘ u.w399135 c with hN
  have hE := hu.w101137 hG hs c
  have w070265 : ∀ j, w036954 (N j) ≤ G^[i + 20] b := fun j =>
    w741810 hG ((w900740 A).v185148.w653387 hG (hu.w220935 hG hs c (s.basis j)) hE)
  have w426862 : w036954 (u.w399135 c) ≤ G^[i + 20] b := hG.up (w741810 hG hE) (by omega)
  have hnum : w036954 P.num ≤ G^[i + 20] b := hG.up (w741810 hG hP.num) (by omega)
  have hden : w036954 P.den ≤ G^[i + 20] b := hG.up (w741810 hG hP.den) (by omega)
  have hpc : w036954 P.w826713 ≤ G^[i + 20] b := hG.up (w741810 hG hP.w826713) (by omega)
  have hwc : w036954 P.w294514 ≤ G^[i + 20] b :=
    hG.up (w741810 hG hP.w294514) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [w153303] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [w153303] at this
    exact hG.up this (by omega)
  have hpn : (P.w474787 ^ e).natDegree ≤ G^[i + 20] b := by
    have := (w900740 A).v185148.v049081 hG (hP.w020725 hG) (hG.up he (by omega))
    rw [w153303] at this
    exact hG.up this (by omega)
  have w110546 : 1 ≤ G^[i + 20] b := hG.v207317
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.v749740 le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.v904578 h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.v904578 (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.v904578 (i := i + 23) (hG.v764192 (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.v749740 h4) (by omega)
  generalize G^[i + 20] b = d at w070265 w426862 hnum hden hpc hwc hn ha hpn w110546 hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.v135461 u c e with w508491
  by_cases w713276 : IsEmpty (w281707 p A)
  · exact ⟨0, zero_mem _, fun x => w713276.elim x⟩
  have : Nonempty (w281707 p A) := not_isEmpty_iff.1 w713276
  obtain ⟨g, hg0, hg1, hgt⟩ := w856911 p A
  set Φ := w887489 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, w344380 Q ⊆ w344380 (u.w399135 c) ∪ w344380 P.num ∪ w344380 P.den ∪
      w344380 P.w826713 ∪ w344380 P.w294514 ∪ w270035 P.n ∪ w270035 P.a ∪
        w270035 (P.w474787 ^ e) ∪ ⋃ i, w344380 (u.w136368 c (s.basis i) %ₘ u.w399135 c) → w344380 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have w081952 : ∀ {q : A[X]}, w270035 q ⊆ w344380 (u.w399135 c) ∪ w344380 P.num ∪ w344380 P.den ∪
      w344380 P.w826713 ∪ w344380 P.w294514 ∪ w270035 P.n ∪ w270035 P.a ∪
        w270035 (P.w474787 ^ e) ∪ ⋃ i, w344380 (u.w136368 c (s.basis i) %ₘ u.w399135 c) → w270035 q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have w019127 : ∀ a ∈ Z, v545052 p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, w072050]
    exact w251555 subset_rfl (by omega) (w952718 ha)
  have hZc : ∀ a ∈ Z, (w038842.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact w019127 a ha
  have w193155 : ∀ a ∈ Z, g a ∈ (Φ.w665400 p).F d 0 := fun a ha => by
    refine w925180.w840065.2 ⟨by rw [hg0]; exact w019127 a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, w072050]
    exact w251555 subset_rfl (by nlinarith) (w076632 ha)
  set D := P.w041425 u c e g with w134855
  have w723505 : D.G.Monic := (v088177.w024196 u.core c).map _
  have hm' : D.m.Monic := (h.w880696.v730958.pow e).map _
  have hD : D.w272276 Φ d := by
    refine ⟨w480983 w193155 (hZ2 ?_) (by omega), w480983 w193155 (hZ2 ?_) (by omega),
      w480983 w193155 (hZ2 ?_) (by omega), w048054 hZc (w081952 ?_) (by omega),
      w048054 hZc (w081952 ?_) (by omega), w048054 hZc (w081952 ?_) (by omega),
      w480983 hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have w285842 : ∀ i, Φ.w272276 d ((N i).map (mapRingHom (v545052 p))) := fun i =>
    w480983 w019127 (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (w070265 i)
  have hPb : Φ.w272276 d (P.w826713.map (mapRingHom (v545052 p))) :=
    w480983 w019127 (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.w061338 u c j j' m (p + 1)).map (mapRingHom (v545052 p)) with w332491
  have hB : B ∈ (Φ.w284285 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.w284285 d).mul_mem ((Φ.w284285 d).mul_mem ((Φ.w284285 d).v027533 (w285842 j).w973062 m)
      (w285842 j').w973062) ((Φ.w284285 d).v027533 hPb.w973062 (p + 1))
    rw [w332491, w001041.w061338, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.w284285 d).v824598 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := w014759.w070338 hD w723505 hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have w506359 : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have w944681 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m w506359).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.v080867 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.v824598 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, w072050] at hr'
  refine ⟨D.v080867 B (p + 1), w251555 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.w609014 he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : w281707 p A => w080701.w702044 p) x with w000881
  have hz : ev.comp (w038842.comp g) = w038842.comp x.v139867 := by
    rw [x.w925993]
    refine RingHom.ext fun a => ?_
    simp [w000881, hg0, w281707.v711957, WittVector.constantCoeff_apply]
  have hgx : (v878620 ev).comp g = x.v139867 := hgt x
  have w252782 : D.v878620 ev = P.w041425 u c e x.v139867 := by
    simp only [w134855, w014759.v878620, w001041.w041425, w413962, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have w434634 : B.map (mapRingHom ev) = (P.w061338 u c j j' m (p + 1)).map (mapRingHom x.v711957) := by
    rw [w332491, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.v080867 B (p + 1))
  rw [w014759.w732315 D w723505 hm' ev B (p + 1), w252782, w434634]

end w439130.w250134
