module
public import P.M83181
public import P.M80980
public import P.M09964
public import P.M54963
public import P.M60797

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace v100803

private theorem w491101 {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem w652732 {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : v100803 R) {G : ℕ → ℕ} (hG : w767388 G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem w373210 (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.w284285.size u ≤ G^[i + 2] b := by
  refine ν.w473016 hG (w652732 fun l hl => ?_) (fun l => w652732 fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem w907051 (hu : ν.w284285.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.v951357 hG (ν.v185148.w940624 hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.v185148.v951357 hG hu)) (by omega)⟩

private theorem w340292 (hu : ν.w284285.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.w940624 hG (ν.v185148.w940624 hG hu l) k

theorem v127563 (hu : ν.w284285.size u ≤ G^[i] b) : ν.w284285.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.w373210 hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [w491101] at h
    obtain ⟨h1, h2⟩ := ν.w907051 hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [w491101]
    exact ν.w340292 hG hu l k

theorem w101762 (hu : ν.w284285.size u ≤ G^[i] b) : ν.w284285.size (w295056 u) ≤ G^[i + 16] b := by
  unfold w295056
  exact hG.up (ν.v127563 hG (ν.v185148.w264976 hG (ν.v127563 hG hu))) (by omega)

theorem w451426 (hq : ν.w284285.size q ≤ G^[i] b) (hu : ν.w284285.size u ≤ G^[i] b) :
    ν.w284285.size (w076590 q u) ≤ G^[i + 18] b := by
  unfold w076590
  exact hG.up (ν.w284285.v796781 hG
    (ν.w284285.v904578 hG (hG.up (ν.v185148.w264976 hG hq) (by omega)) (ν.w101762 hG hu))
    (ν.w284285.v904578 hG (ν.w101762 hG hq) (hG.up (ν.v185148.w264976 hG hu) (by omega)))) (by omega)

theorem w327486 (hq : ν.w284285.size q ≤ G^[i] b) (hu : ν.w284285.size u ≤ G^[i] b)
    (w573381 : ν.w284285.size v ≤ G^[i] b) : ν.w284285.size (w134753 q u v) ≤ G^[i + 20] b := by
  unfold w134753
  exact hG.up (ν.w284285.v796781 hG
    (ν.w284285.v904578 hG (hG.up hu (by omega)) (ν.w451426 hG hq w573381))
    (ν.w284285.v904578 hG (hG.up w573381 (by omega)) (ν.w451426 hG hq hu))) (by omega)

omit ν in
theorem _root_.w439130.V.w618655.w767388.w162816 (hd : d ≤ G^[i] b) : Nat.card (v126896 d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (v126896 d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.w738684 (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem w870545 {A : v126896 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.w284285.size (w548488 A) ≤ G^[i + 4] b := by
  unfold w548488
  have hc : (Finset.univ : Finset (v126896 d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.w162816 hd
  refine hG.up (ν.w284285.v812981 hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.v185148.w795537 hG (hG.up h2 (by omega)) (ν.w795537 hG h1 (hA t))

theorem w126988 {A : v126896 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.w284285.size (w332808 A) ≤ G^[i + 5] b := by
  unfold w332808
  have h1 := ν.w870545 hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.w634057 hG (hA t) (ν.v827238 hG))
  have h2 := ν.w284285.v049081 hG (ν.v185148.w610292 hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.w284285.v707039 hG h2 h1

theorem w837634 (hu : ν.w284285.size u ≤ G^[i] b) (t : v126896 d) :
    ν.size (w984790 d u t) ≤ G^[i + 2] b := by
  unfold w984790
  exact ν.w340292 hG hu _ _

theorem w833014 {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.w284285.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.v185148.w795537 hG (hG.up hl (by omega)) (ν.w795537 hG hk (ν.v207317 hG))

theorem w897617 (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.w284285.size (w460232 R n a) ≤ G^[i + 2] b := by
  unfold w460232
  exact ν.w833014 hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem w608532 {S : Type} [CommRing S] [Algebra R S] (μ : v100803 S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.w284285.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (w853463 d q x y z) ≤ G^[i + 8] b := by
  unfold w853463
  have w110546 : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.w738684 (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.v812981 hG (i := i + 7) ?_ fun j hj => μ.v812981 hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up w110546 (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans w110546) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have w080892 : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have w453312 : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have w775185 : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.w340292 hG hq k j)
    have hy' := μ.v049081 hG (hG.up hy (show i ≤ i + 2 by omega)) w453312
    have hz' := μ.v049081 hG (hG.up hz (show i ≤ i + 2 by omega)) w080892
    have hx' := μ.v049081 hG (hG.up hx (show i ≤ i + 2 by omega)) w775185
    have h1 := μ.v904578 hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.v904578 hG h1 (hG.up hz' (by omega))
    exact μ.v904578 hG h2 (hG.up hx' (by omega))

theorem w231099 (hd : d ≤ G^[i] b) (hq : ν.w284285.size q ≤ G^[i] b) (hw : ν.w284285.size w ≤ G^[i] b)
    (hu : ν.w284285.size u ≤ G^[i] b) (w573381 : ν.w284285.size v ≤ G^[i] b) :
    ν.w284285.size (w853463 d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.w284285.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.v185148.w658910 _).trans (ν.w658910 r)
  exact ν.w608532 hG ν.w284285 hμ hd hq hw hu w573381

theorem w382097 {ι : Type} [Fintype ι] [DecidableEq ι] {r : w483981 ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : v189202 ι) : ν.v185148.size (w473284 r a) ≤ G^[i + 5] b := by
  simp only [w473284, v370472.w617463]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.v185148.v094816 hG hc fun l _ => ?_) (by omega)
  unfold v370472.w379305
  refine ν.v185148.w634057 hG ?_ ?_
  · exact hG.up (ν.v185148.v796781 hG (ν.w610292 hG (i := i)) (hG.up (ν.w655083 hG (hr _)) (by omega))) (by omega)
  · exact ν.v185148.v796781 hG (ν.v185148.v207317 hG)
      (ν.v185148.v904578 hG (hG.up (ν.w655083 hG (hr _)) (show i ≤ i + 1 by omega)) (ν.w610292 hG (i := i)))

theorem w534881 (hu : w856334 d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.w284285.size u ≤ G^[i + 2] b := by
  refine ν.w373210 hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end v100803

end w439130.w250134
