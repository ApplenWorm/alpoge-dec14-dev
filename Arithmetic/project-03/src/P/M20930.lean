module
public import P.M00661
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial w439130.V.w618655

namespace w879957

section Bounds
variable {σ : Type}

theorem w814784 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w211081 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

theorem w630178 {N e b : ℕ} (h : N ^ e ≤ b) : v992012 b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine w211081 ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have h := w211081 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := (w951798 σ σ g g 0 0).2.1

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w814784 h hb, he⟩

theorem w596682 {E : w198150} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.w889322 g w) :
    E.w889322 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => w077248 h (hw.2.2 l)⟩

theorem w722959 {G : ℕ → ℕ} (hS : w991617 G) (E : w198150) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, w854558 g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : v992012 g' q) :
    w854558 (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, w002415 g', by simp, by simp⟩

theorem w336152 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem w226121 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact w336152 w base _

theorem w034204 {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ w978860 c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section w016305
variable {σ : Type}

def w721565 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem w453100 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (w721565 D N A).Monic ∧ (w721565 D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [w721565, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem w729830 {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, v992012 b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    v992012 b ((w721565 D N A).coeff k) := by
  rw [w721565, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have w352744 : k ≠ D := by omega
    simp only [w352744, ↓reduceIte, zero_sub]
    exact w480969 (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact w002415 b
    · exact w231464 b

theorem w302257 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (w721565 D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have w220495 : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [w721565, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => w220495 i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def w018185 (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem w303020 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (w018185 e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [w018185, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end w016305
end w879957

open w879957 in
theorem w942091 (G : ℕ → ℕ) (hG : w767388 G) (hS : w991617 G) (hM : v287062 G) (E : w198150) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.w889322 g w) (hu : v992012 g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : v827334 (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ w596923 (G^[40] g) W ∧ v992012 (G^[40] g) den ∧ den ≠ 0 ∧
      w857070 (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, w159613, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.v269580 g).le
  have hw1 : ∀ l, w854558 (G g) E.y (w l) := fun l => w077248 hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with w629573
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.w770042 M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, w226121] at h
    exact h
  obtain ⟨D, β, hD0, w348618, hβ, w343979, hind⟩ := w487254 hζ M.indep M.minimal M.w715110 hqp
  have w536993 : D ≤ G g := w348618.trans w159613.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have w009678 : ∀ o : Option (Fin M.dim), w854558 (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact w722959 hS E w hw1 (w814784 hg1 hu)
    | some j => exact w722959 hS E w hw1 (hbase j)
  have w462571 : ∀ i ≤ D, w854558 (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : v992012 (G^[2] g) (M.prim ^ i) :=
      w814784 (hG.v904578 (i := 1) (hi.trans w536993) le_rfl) (w266155 hprim i)
    have h := w722959 hS E w (fun l => w077248 (hG.w016201 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.w889322 (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.w016201 3 g), ?_, fun o => w077248 (hG.w324033 (by norm_num) le_rfl) (w009678 o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.v269580 (G g)))).trans (hG.w324033 (i := 2) (by norm_num) le_rfl)
  have w191572 : E.w889322 (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.w016201 3 g), by rw [Fintype.card_fin]; exact w536993.trans (hG.w324033 (i := 1) (by norm_num) le_rfl),
      fun i => w462571 i i.2.le⟩
  have w477261 : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left w343979, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF w191572 (w462571 D le_rfl) w477261
  have w645343 : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact w343979)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : w854558 (G^[2] g) E.y (1 : E.K) := by
    have h := w722959 hS E w hw1 (w002415 (G g))
    rw [map_one] at h
    exact h
  have h0 : w854558 (G^[2] g) E.y (0 : E.K) := by
    have h := w722959 hS E w hw1 (w231464 (G g))
    rw [map_zero] at h
    exact h
  have w777271 : G^[2] g ≤ G^[4] g := hG.w324033 (by norm_num) le_rfl
  have w229152 : D ≤ G^[4] g := w536993.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  have w498977 : E.w889322 (G^[4] g) (fun w541482 : Fin D × Fin D => if w541482.1 = w541482.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.w016201 4 g), ?_, fun w541482 => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.v904578 (i := 1) w536993 w536993).trans w777271
    · show w854558 (G^[4] g) E.y (if w541482.1 = w541482.2 then (1 : E.K) else 0)
      split_ifs
      · exact w077248 w777271 h1
      · exact w077248 w777271 h0
  have haF : E.w889322 (G^[4] g) a :=
    ⟨hτ.trans (hG.w016201 4 g), by rw [Fintype.card_fin]; exact w229152, fun j => (ha j).2⟩
  obtain ⟨N, A, w595136, w729679, w914168, w631487⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun w541482 : Fin D × Fin D => if w541482.1 = w541482.2 then (1 : E.K) else 0) a
    (w596682 (hG.w324033 (by norm_num) le_rfl) hcF) w498977 haF (by rw [Fintype.card_fin]; exact w229152)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [w645343 s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [w631487 s]
    simp
  have w443466 : N ≤ G^[5] g := w729679
  have w646132 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.v049081 w443466 he
  have w118499 : D ≤ G^[5] g := w536993.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  have w534712 : G g ≤ G^[5] g := hG.w324033 (i := 1) (by norm_num) le_rfl
  have w710631 : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.v707039 hx hy) (by norm_num)
  obtain ⟨w939007, w040182⟩ := w453100 D N A
  refine ⟨N, w721565 D N A, C ((N : ℤ) ^ G g) * M.den, fun l => w018185 (G g) N (M.num l), w595136,
    hG.up w443466 (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨w939007, by rw [w040182]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [w040182]
    exact w536993.trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  · refine w729830 (fun i => ?_) k
    refine w814784 (w710631 _ _ le_rfl le_rfl) (w248387 (w630178 ?_) (w814784 ?_ (w914168 i)))
    · exact (Nat.pow_le_pow_right w595136 (by omega)).trans (w646132 D w118499)
    · exact hG.w324033 (i := 5) (by norm_num) le_rfl
  · refine w814784 (w710631 _ _ le_rfl le_rfl) (w248387 (w630178 (w646132 _ w534712)) (w814784 ?_ hden))
    exact hG.w324033 (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 w595136.ne')
  · exact w302257 _ hA' hpa
  · intro R hR w924505 k _ ω hω
    rw [w040182] at hR
    have w639332 : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (w034204 _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := w924505
          unfold w021680 at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 w595136.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact w685764 hζ M.indep (w639332 i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, w336152, aeval_X, w226121, sub_eq_zero] at hdl
    rw [w303020 _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end w439130.w364882.w740349
