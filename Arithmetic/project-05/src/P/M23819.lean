module
public import P.M68380
public import P.M35996
public import P.M96123

@[expose] public section

noncomputable section
namespace w439130.w056610

open NumberField Height Module w439130.V.w618655

namespace w322523

theorem w510000 {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem w147774 {G : ℕ → ℕ} (hG : w767388 G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, w005232, w004267, -⟩ := w174552 G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (w004267 g)
  have w233372 : 3 ^ b ≤ G^[4] g := (w005232 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have w682118 : 2 ^ d ≤ G^[4] g := (w005232 3 g d d (base hd) (base hd)).2.2.2.1
  have w700477 : b * d ≤ G^[4] g := (w005232 3 g b d (base hb) (base hd)).2.1
  have w240567 : 9 ^ (b * d) ≤ G^[5] g :=
    (w005232 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) w700477).2.2.1
  have w728137 : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (w005232 5 g _ _ (up w682118 (by norm_num)) w240567).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (w005232 6 g 2 _ (up (const (by norm_num)) (by norm_num)) w728137).2.1
  have w313712 : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (w005232 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have w110546 : d + 1 ≤ G^[8] g := up (w005232 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have w462571 : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (w005232 8 g _ _ w313712 w110546).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (w005232 9 g _ _ (up w233372 (by norm_num)) w462571).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (w005232 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (w005232 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (w005232 11 g _ _ hN hM1).2.2.1 (by norm_num)

end w322523

open w322523 in
theorem w838851 : w322523 := by
  intro G G' hGG' g M F _ _ w588167
  classical
  obtain ⟨T, hT, hcard⟩ := w793233 F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((w510000 y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((w147774 hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end w439130.w056610
