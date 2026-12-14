import P.M79878
import P.M54977

set_option autoImplicit false
noncomputable section
namespace w056784.L
open Matrix Complex w810138 w228282 w228282.w580425
open w228282.w642562 (w870640 ht w022064 w703009 w536022 v019152 w902915 w693447 w892880)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def w446653 : Prop := w656811 7 fun g r _ 𝔲 D R => ∀ p ∈ w982834 g r, ∀ d (t : ℝ), w574571 (w022064 (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ w299695.E 45 R ∧ ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w228282.w117227 (v482476 g 𝔲 ⊔ w902915 ⊥ T) N
theorem w640786 (G : w486896) (l : w326116) (b : w920562) (X : w205746.Ext) (h0 : v019152) (w656176 : w638137) (lc : w727173) : w446653 := by
  classical
  intro g M lv r 𝔲 D R ⟨w785716, hn, hα, sp⟩
  have hM : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have hR : w299695.w524132 R := le_trans (Nat.le_add_left _ g) ((w299695.w633640 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans w785716.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans w785716.2
  have w588463 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, w384715⟩ := w642562.w141235 G l b
    (w656176 g M ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, w811750⟩ := w556393.w653873 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R w785716
  have w595790 := le_refl R
  have w208379 := le_refl (w299695.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, w164545⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (w247873 g r M)) +
    Fintype.card (w247873 g r M × w247873 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, w910061, hc⟩ := ((((w868128.const C).mul w868128.v011996).pow (w299695.E 40 R)).add (w868128.const R)).v651521 (c' := w299695.E 45 R) (by
    rw [← w164545, ← eB]; exact (w299695.v791119 (k := 44) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))))
  have M0 := lv.1
  generalize w299695.E 40 R = c₁ at lc hc
  generalize w299695.E 45 R = c₂ at w910061
  clear w208379 be hR w785716 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, w534253, ⟨s, cc, hs, x0, x1⟩, -⟩ := w384715 p pm
  clear w384715
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T w534253.1)
  have t0 := (w552000 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : w247873 g r M → ℂ, ∀ k, w228282.co M T k = w228282.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, w228282.co M T k = w228282.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have w456816 : ∀ i, w228282.v454453 D.α (w228282.co M T) i = w228282.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [w228282.v454453, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, v974137.θ, ← w580425.w175206 ((D.sep p pm T w534253.1).2 ⟨1, one_mem _, T, w534253, (w228282.v834731 T).symm⟩), w022064, w456816, w456816,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ v246913 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := w554253 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, w265582, hβ⟩ := w069386 hs cc j
    obtain ⟨γ, f, w586492, hf⟩ := D.gen T w534253.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, w265582⟩, ⟨w265582.1.symm, fun S x => (w265582.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, w560602⟩ := w526563 (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (w811750 ι R A a x).2) w588463
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (w456816 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => w586492 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at w560602
    refine ⟨q, a1, a2, w560602 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [w560602]
    refine (w774128 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [w912336 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((w929707 h0 y _).trans hh) (w436419 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, w635076, w217705⟩ := w596772 k (x := fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (w527224.w456837.w064272 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := w086941 K
  have hU : ∀ j, v246913 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (w938261 h0 K (w217705 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (w217705 (some _)) (zpow_mem (w217705 (some _)) _)⟩)
    ⟨w534253.1, w217705 none, fun i => by rw [w022064, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, w534253, (w642562.w774020 l (w826661 ((w202625 X D.symm).2 R sp)) _ N
    (w642562.w519241 l w642562.w643279 w534253.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (w552000 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) w910061))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast w635076.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (w247873 g r M × w247873 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have w560602 := Finset.sum_le_card_nsmul Finset.univ (fun i : w247873 g r M × w247873 g r M => v246913 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (w713040 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (w217705 (some _))
      (zpow_mem (w217705 (some _)) _)).trans (by
      have := w912336 h0 K (x := u i.2) (w217705 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at w560602
  rw [w711638 h0]
  have w531508 := w560602.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 w531508
  change _ + ∑ i : w247873 g r M × w247873 g r M, v246913 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end w056784.L
