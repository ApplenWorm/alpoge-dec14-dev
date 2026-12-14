module
public import P.M79099
public import P.M68711
public import P.M15138
public import P.M13364

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w780821
open NumberField Height Module MvPolynomial w439130.V.w618655

section w991617
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem w077248 {x : R} {a b : ℕ} (h : a ≤ b) (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem w568469 {s : ℕ} (hs : 1 ≤ s) : w854558 s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end w991617

section Values
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem w557432 {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem v767216 : z.val 0 = 0 := by rw [w557432 z (zero_mem _)]; exact map_zero z.φ

theorem v511997 : z.val 1 = 1 := by rw [w557432 z (one_mem _)]; exact map_one z.φ

theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (add_mem ha hb), ← map_add]; rfl

theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (mul_mem ha hb), ← map_mul]; rfl

theorem v122144 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, v767216, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← v939105 z ha ha', mul_inv_cancel₀ h0, v511997]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem w269033 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section w177257
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : w439130.V.v294081 K F) (w : FinitePlace F)

open Classical in
def w904940 (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def w040270 (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem w924395 (u : K) : w904940 z w u = u ∨ w904940 z w u = u⁻¹ := by
  unfold w904940; split_ifs <;> simp

theorem w789178 (v : K) : w040270 z w v = v ∨ w040270 z w v = 1 + v := by
  unfold w040270; split_ifs <;> simp

theorem w364322 {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (w904940 z w u)) ≤ 1 := by
  unfold w904940
  split_ifs with h
  · exact h
  · rw [v122144 z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem w067883 {v : K} (w573381 : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (w040270 z w v)) = 1 := by
  unfold w040270
  split_ifs with h1
  · exact h1
  · rw [v854966 z (one_mem _) w573381, v511997]; exact w269033 w (lt_of_le_of_ne h h1)

theorem w817071 {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (w040270 z w v) = D v := by
  unfold w040270; split_ifs <;> simp

end w177257

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem w238811 (hΦ : Φ.w534570 g c U T) {g' : ℕ} (h : g ≤ g') : Φ.w534570 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => w077248 h (w911673 j),
    fun l => ⟨w077248 h (h7 l).1, fun i => w077248 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem w804391 (hΦ : Φ.w534570 g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra w713276
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg w713276] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem w171750 (hΦ : Φ.w534570 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem w045529 (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end w780821

open NumberField Height Module MvPolynomial w439130.V.w618655

open w780821 in
theorem w484063 : w780821 := by
  intro G G' w513829 hT hP w114902 w600352 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard w925897 hcodim
    F _ _ z hz V hV
  classical
  have hG : w767388 G := w513829.1
  let E : w198150 := w615998.w228390 hΦ
  have w571516 : v074912.w353828 G := hT.1.1
  have w890316 : v074912.v801307 G := hT.1.2.1
  have w188932 : v074912.v687292 G := hT.1.2.2.2.2.2.2.2.1
  have w465117 : w332159 G := hT.2.2.2.2.2.1
  have w242877 := w171750 hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := w804391 hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have w775873 : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => w967015 w513829 (by omega) g
  have w366172 : ∀ i, g ≤ G^[i] g := fun i => (w877084 hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w496146 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, w854558 s (w970900 c U ξ T) a → w854558 (G s) (w970900 c U ξ T) a⁻¹ :=
    fun ha => (w571516 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, w854558 s (w970900 c U ξ T) a → w854558 s (w970900 c U ξ T) a' →
      w854558 (G s) (w970900 c U ξ T) (a * a') := fun ha ha' => (w571516 E _ _ _ ha ha').2.1
  have w081924 : ∀ {s : ℕ} {a a' : K}, w854558 s (w970900 c U ξ T) a → w854558 s (w970900 c U ξ T) a' →
      w854558 (G s) (w970900 c U ξ T) (a + a') := fun ha ha' => (w571516 E _ _ _ ha ha').1
  have w313712 : ∀ {s : ℕ}, 1 ≤ s → w854558 (G s) (w970900 c U ξ T) 1 := fun hs => by
    have := (w571516 E _ _ _ (w568469 hs) (w568469 hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, w854558 s (w970900 c U ξ T) v →
      w854558 (G s) (w970900 c U ξ T) (Φ.D i v) := by
    intro s hs i v w573381
    refine w188932 E s ((Φ.D i).restrictScalars ℚ) v ⟨w242877.trans hs, w242877.trans hs, ?_⟩ w573381
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show w854558 s (w970900 c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact w568469 (hg1.trans hs)
    · show w854558 s (w970900 c U ξ T) (Φ.D i (ξ l))
      exact w077248 hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → w854558 (G^[i] g) (w970900 c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (w077248 (w775873 hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, w854558 (G^[2] g) (w970900 c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (w077248 (w366172 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have w082701 : ∀ i, w854558 g (w970900 c U ξ T) (t i) := w925897
  have w032802 : ∀ i, w854558 (G g) (w970900 c U ξ T) (t i)⁻¹ := fun i => hinv (w082701 i)
  have hqs : ∀ i i0, w854558 (G^[2] g) (w970900 c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (w077248 (w366172 1) (w082701 i)) (w032802 i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (w082701 i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (w032802 i)
  obtain ⟨S0, w005167, hS0⟩ := w067768.w744959 hG (w970900 c U ξ T) hΦ.2.2.2.2.1 (G g)
    (w242877.trans (w833966 hG g).le)
  let S' := S0.filter fun u => w854558 (G g) (w970900 c U ξ T) u
  have w235516 : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans w005167
  have hus : ∀ p : S', w854558 (G g) (w970900 c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), w854558 (G^[2] g) (w970900 c U ξ T) (w904940 z w p.1) := fun w p => by
    rcases w924395 z w p.1 with h | h <;> rw [h]
    · exact w077248 (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), w854558 (G^[4] g) (w970900 c U ξ T) (w040270 z w (w904940 z w p.1)) :=
    fun w p => by
    rcases w789178 z w (w904940 z w p.1) with h | h <;> rw [h]
    · exact w077248 (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine w081924 ?_ (w077248 (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact w313712 (le_trans hg1 (w366172 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), w854558 (G^[3] g) (w970900 c U ξ T) (Φ.D i (w904940 z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (w366172 2) i (hps w p)
  have w527694 : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), w904940 z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have w387345 : ∀ w (p : S'), w040270 z w (w904940 z w p.1) ∈ z.A ∧
      (w040270 z w (w904940 z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (w904940 z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have w408049 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (w522362 hG ((w877084 hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have w908284 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let w825404 : Option {β : K × Fin Φ.n // w854558 g2 (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let w145921 : Option {β : K × Fin Φ.n // w854558 g2 (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // w854558 g2 (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : w854558 g2 (w970900 c U ξ T) (w040270 z w (w904940 z w p.1.1)) ∧
        Φ.D p.2 (w040270 z w (w904940 z w p.1.1)) ≠ 0 then
      some ⟨(w040270 z w (w904940 z w p.1.1), p.2), h⟩ else none
  let w027734 : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have w132604 : ∀ w, ∃ β ∈ w027734 w, ∀ β' ∈ w027734 w, w (w825404 β') ≤ w (w825404 β) := fun w =>
    Finset.exists_max_image (w027734 w) (fun β => w (w825404 β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose w333496 w605272 hbmax using w132604
  let μ : FinitePlace F → ℝ := fun w => w (w825404 (w333496 w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [w825404] using this
  have w353612 : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (w904940 z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (w904940 z w p.1.1) = 0
    · rw [hD0, v767216, map_zero]; exact zero_le_one.trans (hμ1 w)
    have w675665 : Φ.D p.2 (w040270 z w (w904940 z w p.1.1)) ≠ 0 := by rw [w817071]; exact hD0
    have w240261 : w854558 g2 (w970900 c U ξ T) (w040270 z w (w904940 z w p.1.1)) :=
      w077248 w908284 (hss w p.1)
    have hc : cand w p = some ⟨(w040270 z w (w904940 z w p.1.1), p.2), w240261, w675665⟩ := dif_pos ⟨w240261, w675665⟩
    have hm : cand w p ∈ w027734 w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (w904940 z w p.1.1))) =
      w (z.val (Φ.D p.2 (w040270 z w (w904940 z w p.1.1)) / w040270 z w (w904940 z w p.1.1)))
    rw [w817071, div_eq_mul_inv, v939105 z (hdm w p.1 p.2) (w387345 w p.1).2, v122144 z (w387345 w p.1).1 (w387345 w p.1).2,
      map_mul, map_inv₀, w067883 z w (hvm w p.1)
        (w364322 z w (w527694 p.1).1 (w527694 p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ w027734 w, ∀ i, w (w145921 β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [w145921]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact w067883 z w (hvm w p.1) (w364322 z w (w527694 p.1).1 (w527694 p.1).2)
    · simp [w145921]
  let w202979 : FinitePlace F → Option {β : K × Fin Φ.n // w854558 g2 (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then w333496 w else none
  have hframe : w439130.V.w449595 w825404 w145921 (fun _ => none) w202979 = ∑ w ∈ V, Real.log (μ w) := by
    unfold w439130.V.w449595
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (w825404 none)) = 0 := by simp [w825404]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [w202979, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (w333496 w) (w605272 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [w202979, hV', w825404, w145921]
  have w384037 : w451606 (G g2) (w970900 c U ξ T) z := fun a ha =>
    hz a (w077248 ((hG.1 w408049).trans ((it 8).le.trans (w775873 (by omega)))) ha)
  have w853659 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.w496685 G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact w114902 g2 γ k c r ι ρ hρ ω K o ξ Φ U T (w238811 hΦ (le_trans (w366172 4) w908284)) F z w384037
      (fun _ => none) w202979
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, w854558 g (w970900 c U ξ T) (c' j) := fun j => w615998.w319448 hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, v992012 (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq w190203
    have hQ : w913216 (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : w854558 (G (G (G^[6] g))) (w970900 c U ξ T) (aeval c' q) :=
      (w890316 E _ γ).1 c' (aeval c' q) (fun j => w077248 ((w366172 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (w077248 (w775873 (by omega)) hqs)).2 w190203
  obtain ⟨ν, w563615, w928787, w623494⟩ := w097869.w337729 hG w465117 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have w225198 : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (w563615 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, w802658⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le w802658) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let w885804 : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (w904940 z w p.1.1))
    have w943307 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have w041676 : G^[4] g + G^[4] g ≤ G^[5] g := (w522362 hG le_rfl le_rfl).1
      have w632523 : G^[4] g * G^[4] g ≤ G^[5] g := (w522362 hG le_rfl le_rfl).2
      have w911673 : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (w522362 hG w041676 w632523).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul w235516 (hn.trans (w366172 4))
      have := w366172 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have w133916 : E.w889322 (G^[6] g) w885804 := by
      refine ⟨w242877.trans (w366172 6), w943307, ?_⟩
      rintro (l | i | p)
      · exact w077248 (mono (by omega)) (hxs l)
      · exact w077248 (mono (by omega)) (hqs i i0)
      · exact w077248 (mono (by omega)) (hds w p.1 p.2)
    have w267212 : E.w889322 (G^[6] g) c' :=
      ⟨w242877.trans (w366172 6), hγ.trans (w366172 6), fun j => w077248 (w366172 6) (hcs j)⟩
    have w633072 : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, w885804 i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O w515693 w598112
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => w515693 _ (w045529 hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => w598112 (Sum.inl l)
      have w846707 : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have w961853 : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero w846707), inv_inv] at h1
      have w993450 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (w598112 (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) w961853
      obtain ⟨u, i, hu, w204069, w861684, hD⟩ :=
        w600352 g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard w925897 hcodim O hk hx w993450
      have w625383 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have w492350 : Φ.D i (w904940 z w u) ∈ O := w598112 (Sum.inr (Sum.inr (⟨u, w625383⟩, i)))
      apply hD
      rcases w924395 z w u with h | h <;> rw [h] at w492350
      · exact w492350
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem w204069 2)) w492350
    have w346099 : ∀ j, w (z.val (w885804 j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, v939105 z (ht i) (hti i0), v122144 z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (w802658 i) (apply_nonneg w _)
      · exact w353612 w p
    have w456764 : w451606 (G (G^[6] g)) E.y z := fun a ha =>
      hz a (w077248 ((it 6).le.trans (w775873 (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' w885804 (t i0)⁻¹ w267212 w133916
      (w077248 (mono (by omega : 1 ≤ 6)) (w032802 i0)) w633072 F z w456764 w.1 (μ w) (ν w.1)
      (hμ1 w) (w563615 _) w346099 (fun a ha hA => w928787 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have w539228 : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← v122144 z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) w539228
      _ = _ := by
          rw [Real.log_mul (by linarith [w563615 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum w225198
  have w553721 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := w623494 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (w563615 _))
    linarith
  have w743545 : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (w522362 hG w743545.le (hγ.trans (w366172 7))).1
    exact (v312080 hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have w809468 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have w232503 : G g2 ≤ G^[9] g := (hG.1 w408049).trans (it 8).le
    have w052336 : G (G^[6] g) ≤ G^[9] g := w743545.le.trans (mono (by omega))
    have w728137 := (w522362 hG w052336 w232503).2
    exact (w522362 hG (w728137.trans (mono (by omega))) hC).1.trans (w775873 (by omega))
  have w211832 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have w003901 : g ≤ g + finrank ℚ F := by omega
    have w811978 : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (w877084 hG (g + finrank ℚ F) i).trans' (by omega)
    have w742565 := (w522362 hG (hC.trans (v312080 hG 11 w003901)) (w811978 11)).2
    have hs := (w522362 hG (w408049.trans (v312080 hG 8 w003901)) (w811978 8)).1
    have w391614 : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have w298972 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      w743545.le.trans (v322864 hG (by omega) w003901)
    have w285842 := (w522362 hG w298972 w391614).2
    exact (w522362 hG w742565 (w285842.trans (w496146 hG _ (by omega)))).1.trans
      (w967015 w513829 (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold w473788.w496685 at w853659 ⊢
  have hmid := add_le_add w553721 (mul_le_mul_of_nonneg_left w853659 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (w131251 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold w473788.w166049
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast w809468
  · exact_mod_cast w211832

end w387988.w430892
