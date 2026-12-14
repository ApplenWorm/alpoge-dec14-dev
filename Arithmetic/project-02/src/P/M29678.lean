module
public import P.M20906
public import P.M35508
public import P.M51870
public import P.M43223
import all P.M43223

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

namespace w194980

variable {g d c : ℕ} {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K}
  {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem w490956 (hG : w767388 G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (w794563 : k + l ≤ n) : w700619 X.F J e n (G^[i + 3] b)
      (w816767 e la 1 ^ k * w816767 e la 2 ^ l * w816767 e la 0 ^ (n - k - l)) := by
  have w745081 : ∀ j : Fin 3, w700619 X.F J e 1 c (w816767 e la j) := fun j =>
    w700619.v423472 (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((w745081 1).pow k).mul ((w745081 2).pow l)).mul ((w745081 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.v904578 ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.v904578 ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.v904578 ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.v707039 (hG.v707039 h1 h2) (hG.up h3 (by omega))

theorem w660208 (hG : w767388 G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (w438057 X.F J).w284285.size q ≤ G^[i] b) :
    w700619 X.F J e n (G^[i + 10] b) (w853463 n q (w816767 e la 0) (w816767 e la 1) (w816767 e la 2)) := by
  unfold w853463
  have w220495 : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      w700619 X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * w816767 e la 1 ^ k *
        w816767 e la 2 ^ l * w816767 e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := w490956 (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (w438057 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((w438057 X.F J).w940624 hG ((w438057 X.F J).v185148.w940624 hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.v707039 (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), w700619 X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * w816767 e la 1 ^ k *
        w816767 e la 2 ^ l * w816767 e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (w700619.v078602 (w220495 l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.v904578 (hG.up ((Nat.sub_le _ _).trans (hG.v749740 hn)) (by omega)) (hG.v749740 le_rfl)
  refine (w700619.v078602 hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.v904578 (hG.up (hG.v749740 hn) (by omega)) (hG.v749740 le_rfl)

variable (hG : w767388 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.v047965 J e)
  (hE : X.w889952 e la E)
include hG hg hgb hd hc he hE

theorem w889952.w152629 {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (w814094 : w856334 (8 * g - 8) q)
    (h : w700619 X.F J e (8 * g - 8) (G^[i] b)
      (w853463 (8 * g - 8) q (w816767 e la 0) (w816767 e la 1) (w816767 e la 2))) :
    (w438057 X.F J).w284285.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : w816767 e la 0 ≠ 0 := hE.v915263.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.v796781 (hG.v904578 (hG.v764192 (by norm_num)) (hG.up hgb (by omega)))
  have w887369 : Nat.card (Fin (w738265 g d)) ≤ G^[i + 6] b :=
    hG.w623132 (hG.up (hG.v904578 (hG.up (hG.v749740 hd) (show i + 1 ≤ i + 3 by omega))
      (hG.v904578 (hG.v764192 (by norm_num)) (hG.up (hG.v796781 hgb) (by omega)))) (by omega))
  have hcard : Nat.card (v167553 (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.v032767 _ (hG.up (hG.w375862 (hG.w623132 (hG.v749740 hnl))
      (hG.w623132 (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : v167553 (8 * g - 8), w700619 X.F J e (8 * g - 8) (G^[i + 6] b)
      (w816767 e la 1 ^ (p.1.1 : ℕ) * w816767 e la 2 ^ (p.1.2 : ℕ) *
        w816767 e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (w490956 hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := w400661 q (coeff_eq_zero_of_degree_lt hq) (w816767 e la)
  obtain ⟨cf, hcf, hsum⟩ := w839453.w121784 hG he.w520374 w887369 (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have w036682 := w990381 cf (w816767 e la) hs0
  have hq' := w814094.w442375 hs0 (w816767 e la 1) (w816767 e la 2)
  have heq : q = w103290 cf := by
    rw [← sub_eq_zero]
    refine hE.w342427.w135402 ?_ ?_
    · rw [hE.v416253 hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (w908394 cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [w125730, w949413] at w036682 ⊢
      rw [w036682, ← hsum, hq']
  have w639332 : ∀ k l, (w438057 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, w103290, finsetSum_coeff, finsetSum_coeff]
    refine (w438057 X.F J).v812981 hG (hG.w877672 (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (w438057 X.F J).v827238 hG
    · rw [coeff_zero]
      exact (w438057 X.F J).v827238 hG
  exact hG.up ((w438057 X.F J).w534881 hG w814094 (hG.up hnl (by omega)) w639332) (by omega)

end w194980

end w439130.w250134
