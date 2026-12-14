module

public import P.M62262
public import P.M67440
public import P.M49423

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain w351061 w439130.V.w618655 w804548

variable {F : Type} [Field F]

private theorem w989047 [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {p : Polynomial F} (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) {x : F}
    (hx : v.valuation F x ≤ 1) :
    v.valuation F (p.eval x) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine (v.valuation F).map_sum_le fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hp k) (pow_le_one' hx k)

private theorem w128634 {d : ℕ} (f : w804548 F d) (β a : F) (s : ℕ) :
    (w754557 (f.w633258 β s)).eval a =
      (f.apply^[s] ![a, 1]) 0 - β * (f.apply^[s] ![a, 1]) 1 := by
  simp [w824592 F d f s, w761313, w633258]

private theorem w515639 {d : ℕ} (f : w804548 F d) (a : F) (s : ℕ) :
    (w754557 (f.w014778 s 1)).eval a = (f.apply^[s] ![a, 1]) 1 := by
  simp [w824592 F d f s, w761313]

private theorem w725005 {d : ℕ} (f : w804548 F d) (β : F) (i : ℕ)
    {P q a b : Polynomial F} (hq : w754557 (f.w633258 β i) = P * q)
    (hab : a * w754557 (f.w633258 β i) + b * w754557 (f.w014778 i 1) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (ha : ∀ k, v.valuation F (a.coeff k) ≤ 1)
    (hb : ∀ k, v.valuation F (b.coeff k) ≤ 1) (hqv : ∀ k, v.valuation F (q.coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    w472901 v β (f.apply^[i] ![x, 1]) := by
  have w933533 : v.valuation F ((w754557 (f.w633258 β i)).eval x) < 1 := by
    rw [hq, Polynomial.eval_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (w989047 hqv hx)).trans_lt hPx
  have w500740 : 1 ≤ v.valuation F ((w754557 (f.w014778 i 1)).eval x) := by
    have h1 := congrArg (fun p => v.valuation F (p.eval x)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, map_one] at h1
    have h2 := Valuation.map_add (v.valuation F) (a.eval x * (w754557 (f.w633258 β i)).eval x)
      (b.eval x * (w754557 (f.w014778 i 1)).eval x)
    rw [h1, le_max_iff, Valuation.map_mul, Valuation.map_mul] at h2
    rcases h2 with h | h
    · exact absurd h
        (not_le.2 ((mul_le_of_le_one_left' (w989047 ha hx)).trans_lt w933533))
    · exact h.trans (mul_le_of_le_one_left' (w989047 hb hx))
  rw [w472901, ← w128634, ← w515639]
  exact w933533.trans_le w500740

private theorem w571289 {d : ℕ} (f : w804548 F d) (β : F) (s : ℕ)
    {P u w : Polynomial F} (huw : u * P + w * w754557 (f.w633258 β s) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1)
    (hB : ∀ k, v.valuation F ((w754557 (f.w014778 s 1)).coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    ¬ w472901 v β (f.apply^[s] ![x, 1]) := by
  intro hm
  rw [w472901, ← w128634, ← w515639] at hm
  have hT := hm.trans_le (w989047 hB hx)
  have key : v.valuation F (u.eval x * P.eval x +
      w.eval x * (w754557 (f.w633258 β s)).eval x) < 1 :=
    (v.valuation F).map_add_lt
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (w989047 hu hx)).trans_lt hPx)
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (w989047 hw hx)).trans_lt hT)
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_add, huw,
    Polynomial.eval_one, map_one] at key
  exact lt_irrefl _ key

private theorem w112956 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    2 * ((3 * g + 3) * (G (G (G g)) + 1)) * G (G (G g)) ≤ G^[8] g := by
  have h3 : G (G (G g)) ≤ G^[3] g := le_rfl
  have hc : ∀ j, 2 ≤ j → 3 ≤ G^[j] g := fun j hj =>
    le_trans (by norm_num) (hG.up (hG.w397981 g) hj)
  have h4 : 3 * g ≤ G^[4] g := hG.v904578 (hc 3 (by norm_num)) (hG.w016201 3 g)
  have h5 : 3 * g + 3 ≤ G^[5] g := hG.v707039 h4 (hc 4 (by norm_num))
  have w095809 : G (G (G g)) + 1 ≤ G^[5] g :=
    hG.v707039 (hG.up h3 (by norm_num)) (le_trans (by norm_num) (hc 4 (by norm_num)))
  have h7 : 2 * ((3 * g + 3) * (G (G (G g)) + 1)) ≤ G^[7] g :=
    hG.v904578 (le_trans (by norm_num) (hc 6 (by norm_num))) (hG.v904578 h5 w095809)
  exact hG.v904578 h7 (hG.up h3 (by norm_num))

theorem w047469 : w177874 := by
  intro G G' hL w967068 hNe w982066 hDiv w482502 w316529 g F _ _ d f β i P hd hf hβ hi hP
  classical
  have hG := hL.1
  have w048693 : G g ≤ G (G g) := (hG.v269580 _).le
  have w691974 : G (G g) ≤ G (G (G g)) := (hG.v269580 _).le
  have hT : ∀ s ≤ i, w499515 (G g) (w754557 (f.w633258 β s)) ∧
      w499515 (G g) (w754557 (f.w014778 s 1)) := fun s hs =>
    w982066 g F d f β s hf hβ (hs.trans hi)
  have hPb : w499515 (G (G g)) P :=
    hDiv (G g) F _ P (hNe F d f β i hd) (hT i le_rfl).1 hP.1 hP.2.2.1
  obtain ⟨q, hq⟩ := hP.2.2.1
  have hqb : w499515 (G (G (G g))) q :=
    w316529 (G (G g)) F P q hP.1.ne_zero hPb (by rw [← hq]; exact (hT i le_rfl).1.mono w048693)
  obtain ⟨a, b, ha, hb, hab⟩ := w482502 (G g) F _ _ (hT i le_rfl).1 (hT i le_rfl).2
    (w514345 f β i)
  choose u w hu hw huw using fun s : Fin i =>
    w482502 (G (G g)) F P _ hPb ((hT s s.2.le).1.mono w048693) (hP.2.2.2 s s.2)
  let L : Finset (Polynomial F) := {q, a, b} ∪ Finset.univ.image u ∪ Finset.univ.image w ∪
    Finset.univ.image fun s : Fin i => w754557 (f.w014778 s 1)
  have w836084 : ∀ p ∈ L, w499515 (G (G (G g))) p := by
    intro p hp
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hp
    rcases hp with (((rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact hqb
    · exact ha.mono w691974
    · exact hb.mono w691974
    · exact hu s
    · exact hw s
    · exact (hT s s.2.le).2.mono (w048693.trans w691974)
  have w828206 : L.card ≤ 3 * g + 3 := by
    have himage {ι : Type} (e : Fin i → ι) [DecidableEq ι] :
        (Finset.univ.image e).card ≤ i :=
      Finset.card_image_le.trans (by simp)
    have h0 : ({q, a, b} : Finset (Polynomial F)).card ≤ 3 := Finset.card_le_three
    have h1 := himage u
    have h2 := himage w
    have h3 := himage fun s : Fin i => w754557 (f.w014778 s 1)
    calc L.card ≤ ({q, a, b} : Finset (Polynomial F)).card + (Finset.univ.image u).card +
          (Finset.univ.image w).card +
          (Finset.univ.image fun s : Fin i => w754557 (f.w014778 s 1)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ 3 * g + 3 := by omega
  set M := G (G (G g)) with hM
  let Y : Finset F := L.biUnion fun p => (Finset.range (M + 1)).image p.coeff
  have hY : ∀ y ∈ Y, ht y ≤ (M : ℝ) := by
    intro y hy
    obtain ⟨p, hp, k, -, rfl⟩ : ∃ p ∈ L, ∃ k ∈ Finset.range (M + 1), p.coeff k = y := by
      simpa [Y] using hy
    exact (w836084 p hp).2 k
  have w485231 : Y.card ≤ (3 * g + 3) * (M + 1) :=
    (Finset.card_biUnion_le_card_mul L _ (M + 1) fun p _ =>
      Finset.card_image_le.trans (Finset.card_range _).le).trans
      (Nat.mul_le_mul_right _ w828206)
  obtain ⟨S, hS, w970961⟩ := w967068 F Y M hY
  refine ⟨hPb.mono (hL.le (i := 2) le_rfl (by norm_num)), S, ?_, ?_⟩
  · have hN : 2 * Y.card * M ≤ G' g := hL.le
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 w485231)).trans (w112956 hG g))
      (by norm_num)
    exact hS.trans (by exact_mod_cast hN)
  intro v w573381 x hx hPx
  have hint : ∀ p ∈ L, ∀ k, v.valuation F (p.coeff k) ≤ 1 := by
    intro p hp k
    by_cases h0 : p.coeff k = 0
    · simp [h0]
    have hk : k ≤ M := (Polynomial.le_natDegree_of_ne_zero h0).trans (w836084 p hp).1
    refine (w970961 v w573381 _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩) h0).le
  refine ⟨w725005 f β i hq hab (hint a (by simp [L])) (hint b (by simp [L]))
    (hint q (by simp [L])) hx hPx, fun s hs => ?_⟩
  refine w571289 f β s (huw ⟨s, hs⟩) (hint _ ?_) (hint _ ?_) (hint _ ?_) hx hPx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)

end w387988.w206840
