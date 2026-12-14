module
public import P.M00728
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750.v131027 Function
open w439130.V.w564828.v131027 (w110534)

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have w713276 : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [w713276]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem w666759 {X : w289150} {g g' : ℕ} (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' := by
  unfold w289150.v074912 at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

private theorem w582527 {X : w289150} {g g' : ℕ} {J : ℝ} (h : X.w639170 g J) (hg : g ≤ g')
    (w513829 : 0 ≤ J) : X.w639170 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w513829
  unfold w289150.w639170 at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem w129896 {X : w289150} {g g' : ℕ} {Φ : Finset X.K} (h : X.w302273 g Φ)
    (hg : g ≤ g') : X.w302273 g' Φ := by
  unfold w289150.w302273 w133511 at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => w968506 (h.1.2 x hx) hg⟩, h.2⟩

private theorem w522612 {X : w289150} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.w026923 g v) (hg : g ≤ g') : X.w026923 g' v := by
  unfold w289150.w026923 at h ⊢
  exact ⟨h.1, h.2.1, fun a i => w968506 (h.2.2 a i) hg⟩

private theorem w092575 (X : w289150) {g : ℕ} (hg : 1 ≤ g) : X.w026923 g X.D := by
  unfold w289150.w026923
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact w354289 _ hg
    · exact w568469 _ hg

private theorem w848641 (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem w312810 {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have w539986 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have w562141 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have w783728 : (support fun w => B w + g w + e w + p w).Finite :=
    (w562141.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib w562141 hp]
  exact finsum_le_finsum w539986 w783728 h

theorem w621792 : w443164 := by
  intro w290037 place G G' hL val volume w543663 gate quot X E Φ r g v J w390116 hΦ w573381
    ⟨b, t, w751357, ht, w082701, hvt⟩
  have hG := hL.1
  have w513829 : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', w214884, -⟩ := w390116.2.2
    exact le_trans (by exact_mod_cast (hG.w324033 le_rfl hg').trans (hL.2 g')) w214884.1
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w513829
  have w400025 : g ≤ G g := (hG.v269580 g).le
  have w689217 : G g ≤ G (G g) := (hG.v269580 _).le
  have w272294 : X.w262278 G (G (G g)) J :=
    w290037 G G' X g (G (G g)) 2 J hG (w400025.trans w689217) le_rfl
      (fun b _ => (hG.w324033 (by norm_num) le_rfl).trans (hL.2 b)) w390116
  have w115869 := (val X (G (G g)) J).1 w272294
  have w958662 : X.w131981 (G g) (G (G g)) J := by
    unfold w289150.w131981 at w115869 ⊢
    exact ⟨w666759 w390116.1 w400025, w582527 w390116.2.1 w400025 w632629, w115869.2.2.1, w115869.2.2.2⟩
  have w596979 : 1 ≤ G g := le_trans (by omega) (hG.w188650 g)
  obtain ⟨D, w241891, w708459⟩ := (w543663 X g w390116.1).2 b t w082701 ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J w958662 (w129896 hΦ w400025) w751357 ht
    (fun k => w968506 (w082701 k) w400025) w241891 w708459 (w522612 w573381 w400025) hvt
  choose τ w551961 hτ w239805 using hloc
  obtain ⟨w549770, w715850⟩ := gate X b (G (G g)) t D J τ w272294 ht
    (fun k => w968506 (w082701 k) (w400025.trans w689217)) w241891 fun w => ⟨w551961 w, hτ w⟩
  have w533180 := w129896 hΦ w400025
  have w780481 := volume X E Φ (G g) (Fin X.s) X.D J w958662 w533180 (w092575 X w596979)
  have w434734 := volume X E Φ (G g) (Fin r) v J w958662 w533180 (w522612 w573381 w400025)
  obtain ⟨w724872, w685004, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, w567642⟩ := w848641 (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, w916320⟩ := w848641 0 E fun q => Real.log (q : ℕ)
  have w167635 : ∀ w, Real.log (X.w497895 E Φ X.D w) + Real.log (w440787 w Δ) ≤
      Real.log (X.w497895 E Φ v w) + w707301 X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := w239805 w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := w312810 w167635 w780481.2.1 w434734.2.1 w724872 w549770 he hp
  rw [w567642, w916320, w685004, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.v707039 a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.v904578 (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.v904578 d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have w271105 : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) w513829
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left w632629 (by positivity) w271105
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold w289150.w481695 w289150.w907786
  rw [v296260]
  linarith

end w439130.V.w214750.w772755
