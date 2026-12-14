module
public import P.M90329
public import P.M40888

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {A : Type} [CommRing A] {b : w201712 s A} {P : w001041 A} {c c' : s.σ.Γ} {e : ℕ}

private def w036954 (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem w154514 (Q : A[X][Y]) : Q.natDegree ≤ w036954 Q := Nat.le_add_right _ _

private theorem w725370 (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ w036954 Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem w480983 {T : Type} [CommRing T] {Φ : w925180 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : w344380 Q ⊆ Z) (hd : w036954 Q ≤ d) :
    Φ.w272276 d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((w154514 Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((w725370 Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem w048054 {T : Type} [CommRing T] {Φ : w925180 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : w270035 q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.w272276 d (C (q.map f)) :=
  w925180.w453843 (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem w001041.w776169.w261796 (h : P.w776169 b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : w962455 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ w714333 p (P.v135461 b c e) (k * p), ∀ (x : w281707 p A) (C : w574486 b x),
        C.w309539 i j m = r x := by
  classical
  set N : w962455 s.σ.g → A[X][Y] := fun i => b.w136368 c (s.basis i) %ₘ b.w399135 c with hN
  set d : ℕ := 1 + w036954 (b.w399135 c) + w036954 P.num + w036954 P.den + w036954 P.w826713 +
    w036954 P.w294514 + P.n.natDegree + (P.w474787 ^ e).natDegree + P.a.natDegree +
      ∑ i, w036954 (N i) with hd
  have w070265 : ∀ i, w036954 (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => w036954 (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have w110546 : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.v135461 b c e with w508491
  by_cases w713276 : IsEmpty (w281707 p A)
  · exact ⟨0, zero_mem _, fun x => w713276.elim x⟩
  have : Nonempty (w281707 p A) := not_isEmpty_iff.1 w713276
  obtain ⟨g, hg0, hg1, hgt⟩ := w856911 p A
  set Φ := w887489 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, w344380 Q ⊆ w344380 (b.w399135 c) ∪ w344380 P.num ∪ w344380 P.den ∪
      w344380 P.w826713 ∪ w344380 P.w294514 ∪ w270035 P.n ∪ w270035 P.a ∪
        w270035 (P.w474787 ^ e) ∪ ⋃ i, w344380 (b.w136368 c (s.basis i) %ₘ b.w399135 c) → w344380 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have w081952 : ∀ {q : A[X]}, w270035 q ⊆ w344380 (b.w399135 c) ∪ w344380 P.num ∪ w344380 P.den ∪
      w344380 P.w826713 ∪ w344380 P.w294514 ∪ w270035 P.n ∪ w270035 P.a ∪
        w270035 (P.w474787 ^ e) ∪ ⋃ i, w344380 (b.w136368 c (s.basis i) %ₘ b.w399135 c) → w270035 q ⊆ Z :=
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
  set D := P.w041425 b c e g with w134855
  have hG : D.G.Monic := (v088177.w024196 b.core c).map _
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
  set B := (P.w061338 b c i j m (p + 1)).map (mapRingHom (v545052 p)) with w332491
  have hB : B ∈ (Φ.w284285 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.w284285 d).mul_mem ((Φ.w284285 d).mul_mem ((Φ.w284285 d).v027533 (w285842 i).w973062 m)
      (w285842 j).w973062) ((Φ.w284285 d).v027533 hPb.w973062 (p + 1))
    rw [w332491, w001041.w061338, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.w284285 d).v824598 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := w014759.w070338 hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have w506359 : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have w944681 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m w506359).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.v080867 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.v824598 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, w072050] at hr'
  refine ⟨D.v080867 B (p + 1), w251555 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.w609014 he C hm]
  set ev := Pi.evalRingHom (fun _ : w281707 p A => w080701.w702044 p) x with w000881
  have hz : ev.comp (w038842.comp g) = w038842.comp x.v139867 := by
    rw [x.w925993]
    refine RingHom.ext fun a => ?_
    simp [w000881, hg0, w281707.v711957, WittVector.constantCoeff_apply]
  have hgx : (v878620 ev).comp g = x.v139867 := hgt x
  have w252782 : D.v878620 ev = P.w041425 b c e x.v139867 := by
    simp only [w134855, w014759.v878620, w001041.w041425, w413962, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have w434634 : B.map (mapRingHom ev) = (P.w061338 b c i j m (p + 1)).map (mapRingHom x.v711957) := by
    rw [w332491, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.v080867 B (p + 1))
  rw [w014759.w732315 D hG hm' ev B (p + 1), w252782, w434634]

end w439130.w250134
