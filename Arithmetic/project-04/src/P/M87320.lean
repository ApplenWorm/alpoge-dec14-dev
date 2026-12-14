import Mathlib
import P.M20694
import P.M08580

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

namespace C.v409455

variable {L : Type} [Field L]

theorem w811202 (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem w419473 (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem w467733 : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem w408091 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact w467733
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact w018216.C.w580702 ih hG

noncomputable def w475112 (m : ℕ) (w858269 w971503 q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * w858269 ^ i * w971503 ^ (m - i)

theorem w113465 {m E : ℕ} {w858269 w971503 : L[X]} (h0 : w858269.natDegree ≤ E)
    (h1 : w971503.natDegree ≤ E) (q : L[X]) : (w475112 m w858269 w971503 q).natDegree ≤ m * E := by
  unfold w475112
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * w858269 ^ i * w971503 ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * w858269 ^ i).natDegree + (w971503 ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem w974431 {m : ℕ} {w858269 w971503 q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : w971503.eval x ≠ 0) :
    (w475112 m w858269 w971503 q).eval x = w971503.eval x ^ m * q.eval (w858269.eval x / w971503.eval x) := by
  unfold w475112
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have w462571 : w971503.eval x ^ m = w971503.eval x ^ i * w971503.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [w462571, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (w858269 w971503 w572631 w564293 : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (w475112 m w858269 w971503 (G.coeff j)) * (w572631.map C) ^ j * (w564293.map C) ^ (m - j)

theorem w865469 {m E : ℕ} {w858269 w971503 w572631 w564293 : L[X]} (h0 : w858269.natDegree ≤ E)
    (h1 : w971503.natDegree ≤ E) (w918091 : w572631.natDegree ≤ E) (w860464 : w564293.natDegree ≤ E)
    (G : L[X][X]) : subst m w858269 w971503 w572631 w564293 G ∈ box (m * E) (m * E) := by
  rw [← w018216.C.w908613]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [w018216.C.w908613]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (w475112 m w858269 w971503 (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    w018216.C.w570544 (w113465 h0 h1 _) le_rfl (w811202 _)
  have a2 : (w572631.map C) ^ j ∈ box 0 (j * E) :=
    w018216.C.w570544 (by simp) (Nat.mul_le_mul_left _ w918091) (w408091 (w419473 w572631) j)
  have a3 : (w564293.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    w018216.C.w570544 (by simp) (Nat.mul_le_mul_left _ w860464)
      (w408091 (w419473 w564293) (m - j))
  have := w018216.C.w580702 (w018216.C.w580702 a1 a2) a3
  refine w018216.C.w570544 (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem w001984 {m : ℕ} {w858269 w971503 w572631 w564293 : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : w971503.eval x ≠ 0) (hy : w564293.eval y ≠ 0) :
    evalEval x y (subst m w858269 w971503 w572631 w564293 G) = w971503.eval x ^ m * w564293.eval y ^ m *
      evalEval (w858269.eval x / w971503.eval x) (w572631.eval y / w564293.eval y) G := by
  have w937673 : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have w734129 : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (w018216.C.w767609.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' w937673, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, w974431 (w734129 j) x hx, eval_mul, eval_pow, eval_C]
  have w462571 : w564293.eval y ^ m = w564293.eval y ^ j * w564293.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [w462571, div_pow]
  field_simp


theorem w596789 : w166291 (1 : L[X][X]) = 0 := by
  unfold w166291
  rw [map_one, natDegree_one]

theorem w067010 (u : (L[X][X])ˣ) : w166291 (u : L[X][X]) = 0 ∧ w901615 (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (w166291 G, w901615 G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [w018216.C.w713721 u.ne_zero u⁻¹.ne_zero, w018216.C.w573631 u.ne_zero u⁻¹.ne_zero, w596789] at h
  have h2 : w901615 (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem w213950 (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem w651987 {f : L[X][X]} (hf : Irreducible f) : 1 ≤ w166291 f + w901615 f := by
  by_contra h
  have hX : w166291 f = 0 := by omega
  have hY : w901615 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (w018216.C.w767609.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem w038829 (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ w166291 s.prod + w901615 s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, w018216.C.w713721 ha.ne_zero h0,
        w018216.C.w573631 ha.ne_zero h0]
      have := w651987 ha
      omega

theorem w027916 {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    w166291 f ≤ w166291 G ∧ w901615 f ≤ w901615 G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [w018216.C.w713721 hf hr, w018216.C.w573631 hf hr]
  omega

theorem w926792 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : w166291 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ w195482 f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ w901615 f := by
  classical
  by_contra h
  have hY : w901615 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have w795580 : (f.coeff 0).natDegree ≤ m := w018216.C.w767609.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, w138866, rfl⟩ := Finset.mem_image.mp hx
      have := hP z w138866
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem w223099 {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem w072283 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : w901615 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ w195482 f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ w166291 f := by
  classical
  have key := w926792 (m := m) (w223099 hf)
    (by rw [w018216.C.w899125]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [w018216.C.w027406] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [w018216.C.w457261, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem w345290 (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ w166291 G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (w018216.C.w767609.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem w494666 (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.v409455

theorem w930921 {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (w858269 w971503 w572631 w564293 : L[X]) (h0 : w858269.natDegree ≤ E) (h1 : w971503.natDegree ≤ E)
    (w918091 : w572631.natDegree ≤ E) (w860464 : w564293.natDegree ≤ E) :
    ∃ w517287 ∈ box (m * E) (m * E), ∀ x y : L, w971503.eval x ≠ 0 → w564293.eval y ≠ 0 →
      evalEval x y w517287 = w971503.eval x ^ m * w564293.eval y ^ m *
        evalEval (w858269.eval x / w971503.eval x) (w572631.eval y / w564293.eval y) G :=
  ⟨C.v409455.subst m w858269 w971503 w572631 w564293 G, C.v409455.w865469 h0 h1 w918091 w860464 G,
    fun x y hx hy => C.v409455.w001984 hG x y hx hy⟩

theorem w570065 {L : Type} [Field L] {m : ℕ} {w385834 : L[X][X]} (w112154 : w385834 ≠ 0) (w046396 : w385834 ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ w385834 ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ w385834 → ∃ f ∈ F, Associated g f) ∧
      w195482 w385834 ⊆ ⋃ f ∈ F, w195482 f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ w195482 f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → w030724 m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, w385834.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, w385834.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors w385834 with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod w112154
  obtain ⟨hp0, w130203⟩ := C.v409455.w038829 s hirr
  have w815779 := (C.v409455.w067010 u)
  have w416158 : w166291 s.prod + w901615 s.prod = w166291 w385834 + w901615 w385834 := by
    rw [← hu, w018216.C.w713721 hp0 u.ne_zero, w018216.C.w573631 hp0 u.ne_zero, w815779.1, w815779.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have w013210 : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have w300447 : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have w031074 : ∀ f ∈ F, Irreducible f ∧ f ∣ w385834 ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := w013210 f hf
    have w979145 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := w979145.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ w385834 :=
      (w979145.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have w795580 := C.v409455.w027916 w112154 hD
    exact ⟨hI, hD, w795580.1.trans w046396.1, w795580.2.trans w046396.2⟩
  refine ⟨⟨F, ?_, w031074, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := w046396.1
        have := w046396.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd w112154 hg hdvd
    exact ⟨Quot.out (Associates.mk q), w300447 q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 w385834 = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, w190203⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), w300447 q hq, ?_⟩
      obtain ⟨v, w573381⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← w573381, evalEval_mul, w190203, zero_mul]
    · exact absurd hz (C.v409455.w213950 u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := w031074 f hf
    have hP' : ∀ z ∈ P, z ∈ w195482 f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.v409455.w072283 hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.v409455.w926792 hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, w268958⟩ := C.v409455.w345290 w385834 w112154
    exact ⟨S, hS.trans w046396.1, w268958⟩
  · obtain ⟨S, hS, w268958⟩ := C.v409455.w345290 (Bivariate.swap w385834) (C.v409455.w223099 w112154)
    refine ⟨S, hS.trans (by rw [w018216.C.w899125]; exact w046396.2), fun y hy => w268958 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.v409455.w494666, hy]

end w018216
