import P.M88220

section

noncomputable section

namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697

namespace w958969

open Polynomial

variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

def w737083 (p : F[X]) : Prop := ∀ n, w (p.coeff n) ≤ 1

variable {w}

theorem v812981 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, w (f i) ≤ x) : w (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans (sup_le (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w745503 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

theorem v796781 (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

theorem v335865 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) h

theorem w529158 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) : w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
              (fun i hi => hxy i (hs i hi))) (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul]
      calc w (x c - y c) * w (∏ i ∈ s, y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') (v335865 s y fun i hi => hy i (hs i hi)) (w.nonneg _) he
        _ = e := mul_one e

theorem w737083.mul (hw : IsNonarchimedean w) {p r : F[X]} (hp : w737083 w p)
    (hr : w737083 w r) : w737083 w (p * r) := by
  intro n
  rw [coeff_mul]
  refine v812981 hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem w737083.v121055 (hw : IsNonarchimedean w) {p r : F[X]} (hp : w737083 w p)
    (hr : w737083 w r) : w737083 w (p - r) := fun n => by
  rw [coeff_sub]
  exact (v796781 hw _ _).trans (sup_le (hp n) (hr n))

theorem w444415 {c : F} (hc : w c ≤ 1) : w737083 w (C c) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem w425193 : w737083 w (X : F[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem w621808 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (z : ι → F)
    (hz : ∀ a, w (z a) ≤ 1) : w737083 w (∏ a ∈ s, (X - C (z a))) := by
  refine Finset.prod_induction _ (w737083 w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => w425193.v121055 hw (w444415 (hz a))
  rw [← C_1]
  exact w444415 (by simp)

variable {d : ℕ}

def w895415 (z γ : Fin d → F) : F[X] := ∑ b, C (γ b) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))

theorem w827314 (z γ : Fin d → F) (i : Fin d) : w018697.w117464 z γ i = -(w895415 z γ).coeff i := by
  unfold w018697.w117464 w895415
  rw [coeff_neg]

theorem w915686 (z : Fin d → F) (b : Fin d) :
    (∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree = d - 1 := by
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)]
  simp [Finset.card_erase_of_mem]

theorem w875023 (z γ : Fin d → F) : (w895415 z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [w895415, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, ← w915686 z b,
    (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)).coeff_natDegree, mul_one]

theorem w614797 (z γ : Fin d → F) {n : ℕ} (hn : d ≤ n) :
    (w895415 z γ).coeff n = 0 := by
  rw [w895415, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := b.pos
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [w915686]; omega), mul_zero]

theorem w596567 {z γ : Fin d → F} (h : ∀ i, w (w018697.w117464 z γ i) ≤ 1) :
    w737083 w (w895415 z γ) := fun n => by
  by_cases hn : n < d
  · have := h ⟨n, hn⟩
    rwa [w827314, w.map_neg] at this
  · rw [w614797 z γ (not_lt.1 hn)]
    simp

theorem w356075 (z γ : Fin d → F) (c : F) :
    w895415 z (fun b => γ b * (z b - c)) =
      (X - C c) * w895415 z γ - C (∑ b, γ b) * ∏ a, (X - C (z a)) := by
  simp only [w895415, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

def w238596 (z β : Fin d → F) (U : Finset (Fin d)) (b : Fin d) : F := β b * ∏ c ∈ U, (z b - z c)

theorem w830645 (hw : IsNonarchimedean w) {z β : Fin d → F} (hz : ∀ a, w (z a) ≤ 1)
    (hβ : w737083 w (w895415 z β)) (U : Finset (Fin d)) :
    w737083 w (w895415 z (w238596 z β U)) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : w238596 z β ∅ = β := funext fun b => by simp [w238596]
    rw [e]
    exact hβ
  | insert c U hc ih =>
    have e : w238596 z β (insert c U) = fun b => w238596 z β U b * (z b - z c) := by
      funext b
      simp only [w238596, Finset.prod_insert hc]
      ring
    rw [e, w356075, ← w875023]
    exact ((w425193.v121055 hw (w444415 (hz c))).mul hw ih).v121055 hw
      ((w444415 (ih _)).mul hw (w621808 hw _ z hz))

theorem w436819 (hw : IsNonarchimedean w) {x y : F} {m : ℝ} (hx : w x = m) (hy : w y < m) :
    m ≤ w (x + y) := by
  have h := hw (x + y) (-y)
  rw [add_neg_cancel_right, w.map_neg, hx] at h
  rcases le_sup_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

end w958969

open w958969 in
theorem w205071 : w018697.w958969 := by
  intro F _ w d q z β hw hq hn hz hs hβ a
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have w190203 : 0 < q := one_pos.trans hq
  have w646646 : 0 < w (β a) := w190203.trans_le hM
  set U := Finset.univ.filter (fun c => ¬ w (z c - z a) < 1) with hU
  set N := Finset.univ.filter (fun b => w (z b - z a) < 1) with hN
  have hint : w (∑ b, w238596 z β U b) ≤ 1 := by
    rw [← w875023]
    exact w830645 hw hz (w596567 hs) U _
  have hsupp : ∑ b, w238596 z β U b = ∑ b ∈ N, w238596 z β U b := by
    rw [hN, Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((v796781 hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]
    exact not_lt.1 hc'
  have w032394 : ∀ b ∈ N, w (w238596 z β U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : w238596 z β U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [w238596]
      ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul]
      calc w (β b - β a) * w (∏ c ∈ U, (z b - z c)) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left (v335865 _ _ fun c _ =>
              (v796781 hw _ _).trans (sup_le (hz b) (hz c))) (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right w190203 hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        w529158 hw U _ _ (w.nonneg _)
          (fun c _ => (v796781 hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (v796781 hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' w646646
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [hN]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, w238596 z β U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (w238596 z β U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have w137697 : w (β a) ≤ w (∑ b, w238596 z β U b) := by
    rw [hsupp, hsplit]
    refine w436819 hw ?_ (w745503 hw _ _ w646646 w032394)
    rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
  linarith

end w403962.w179356.w018697
