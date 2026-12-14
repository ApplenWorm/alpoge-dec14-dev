import P.M14286
import P.M74978
import P.M60792
import P.M45632
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w283529 (w900349 : w299695.w595886) : w230523.w218829 :=
  have h := w926195
  have c2 := h.w614425 h.hA1
  w230523.w484937 h.w819175 w230523.Z.w267543 w414233 w900349 (h.w238992 h.w118499 h.hR1) (w230523.w461227 (w230523.w448363 h.hA1 (h.w221389 h.hA1 (h.w427030 h.hA2)
    (h.w349498 h.hB1 h.w347809 h.w789047 h.w503436) h.w821773 c2 (h.w887311 h.w819175 c2) h.w813406) (h.w726338 h.hA1 (h.w133273 h.w848249)) (h.w522864 h.hA1)) h.w118499)
    (w230523.w728653 h.w118499 h.hR1)
theorem w381412 (f : Frame) (w900349 : w299695.w595886) : w364694 := by
  intro g M R₀ G
  have w924829 := f.w327293
  have w485162 := f.w590891
  have w307556 := w873806 f
  have d0 := w230523.v597811
  have d3 := w230523.D.v922245
  have g2 := v113116 f.w831488 f.w820179 w230523.w085608
  have w731638 := w731638 w485162 f.w850027 w307556
  have w002667 := w344072 f
  obtain ⟨hB₀, β⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, w898544, B, -⟩ := w299695.w222199 G
  have hM := G.w441847.1
  have g1 := w908668 f.w458759 w307556 (w230523.w512401 w230523.w039942) hM G.w441847.2.1 B G.w670872
  have w120277 := w394363 g M R₀ G
  rw [← w382967] at w120277 ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.w441847.2.1
  obtain ⟨κ, w704652, w393090⟩ := w023656 w924829 (w983441 f.w831488 w924829) g c c0 R₀ hB₀ β w898544
  obtain ⟨a, w113818, w574061⟩ := w283529 w900349 (w613553 g) _ (hB₀.E 1) (w299695.w079476 hB₀ β)
  rw [w299695.w579519] at w113818
  obtain ⟨c', w553221, c1, w886459⟩ := w614009 g c c0 R₀ hB₀ β w898544
  obtain ⟨C, w164545⟩ : ∃ C : ℝ, C = w299695.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, w995117, hn⟩ : ∃ n : ℕ, n ≤ w299695.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨w299695.E 4 R₀ + w299695.E 2 R₀,
    w299695.v791119 (k := 4) hB₀ ((w299695.Le.v570375 le_rfl).add (w299695.Le.v056575 le_rfl (by decide))), by
      rw [w164545, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl w553221⟩
  rw [← w164545] at w120277
  obtain ⟨e, w452664, he⟩ := w218171.v029958 (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact w228282.w218171.v011996 | apply w228282.w218171.const | apply w228282.w218171.add | apply w228282.w218171.mul | apply w228282.w218171.pow) | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))
  refine ⟨2 * e, (w299695.v791119 (k := 14) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))), ?_⟩
  clear β w898544 w704652 w113818 w553221 w995117 w452664 hB₀ w164545 w382967 G
  intro τ k η hr hk hh
  have w513829 := w120277 τ k η hr hk hh
  obtain ⟨w512593, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (w002667 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (w924829 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (w307556 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := w118667 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-w040329 τ) _ s s0).2.1 g (v720774 g τ hk.1)) hI w512593 (fun c => by
    have : (s • w645496.w309952 τ) (w230523.w755921 c) = s * w814753 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [w814753, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [w230523.w755921]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have w761428 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := w574061 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (w307556 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (w513829 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((w485162 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | w040329 τ ∈ w398963 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-w040329 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-w040329 τ) _ s s0).2.2 _ _ fun σ hσ N w314287 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have w269440 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (w731638 g σ τ u N mk w314287).1, fun ψ h i j => w269440.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((w731638 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => w269440.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (w145824 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have w295574 := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he w295574
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have w747348 : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have w583709 := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (w613553 g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2 by linarith) a
  have w462446 := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans w583709) 2) κ
  replace w513829 := fun i j => (w513829 i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans w747348)
  have w810668 : w893002 τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |w040329 τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((w886459 τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (w513829 (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have w042049 : 0 ≤ (x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a := by positivity
  have w182631 : 0 ≤ ((x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [w513829 i j], by linarith, w920146 S (by linarith), 𝔩, hl,
    w920146 ((w393090 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem w311688 (w560602 : w347176) (w079641 : v972529) (d : w514288) {g M : ℕ} (w113447 : w580425.w161820 g M) : ∀ (τ : w300491 g) k σ, w231743 M k τ →
    w409063 k σ → ∃ u, w180751 σ τ τ u ∧ w217070 (2 * M) (u (2 * M)) 1 := by
  have c2 := w230523.w512401 w230523.w039942
  obtain ⟨_, 𝒯, ⟨hM, w258653, -⟩, -, B, -, a1⟩ := w113447
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast w922891 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (w414807 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), w416358] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : w810138.w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, w269957, h⟩ := mk.val
  replace h : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [w540329] at p
    rw [w991726 d hk.1, w991726 d mk.tgt, ← w698239 d hk.1, h M _ (by positivity) dvd_rfl, w698239 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := w230523.w343131.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, w230523.v040221, w230523.v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 w744651 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * w814753 M τ c₀ / σ (w814753 M τ c₀), div_ne_zero (mul_ne_zero w269957 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [v455516, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have w545248 := (B.w602365 γ hγ).imp (w628060 (w258653.mul_left 2)) (w628060 (w258653.mul_left 2))
  have w485701 : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (w205267.1 (mk.w555095 _ _ (by positivity) w485701)).trans (w205267.1 (w628060 w485701 u1))
  have mk' := (w560602 g).1 σ _ _ _ _ _ _ mk ((w560602 g).2 γ τ' mk.tgt w545248)
  obtain h | h := B.w602365 γ hγ
  · exact ⟨_, mk', by simpa only [w205267, map_mul, u4, map_one, mul_one] using h⟩
  · have := (w560602 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(w079641 g).1 (-1), show v886128 (-1 : v460876 g ℤ) = -1 from (w230523.w269617 1).trans (congrArg _ w230523.w086039),
      ((w079641 g).2.2.1 _).2] at this
    exact ⟨_, (w560602 g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [w205267, map_mul, u4, map_one, mul_one, w205267.1 h, map_neg, neg_mul_neg]⟩
end w228282.w205746
end
section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w215510 : Ext → w371646 := by
  intro ⟨f, _, _, w222759, _, b, w670872⟩ g M w113447 w726247 R₀ hB₀ β β'
  have d := w873806 f
  have g1 := w311688 f.w458759 f.hL2 d w113447
  have g2 := w311688 f.w458759 f.hL2 d w726247
  obtain ⟨_, _, ⟨hM, w258653, -⟩, -, -, -, -⟩ := w113447
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := w726247
  obtain ⟨C, w704652, w748634⟩ := T.w868185 f.hL2 d (w230523.v414535 w230523.w468026) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498)))
  rw [w299695.w579519] at w704652
  refine ⟨8 * (M ^ 2) ^ 2 * C, (w299695.v791119 (k := 2) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))), fun τ k hk => ?_⟩
  clear β β' w704652 hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := w231087 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := w748634 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (w913766 · τ) w230523.w086039).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le w573381 σ hσ N w314287 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (w222759.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, w694113, w033666, -⟩ := w670872.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N w314287 n => w469839 b.2.1 mk (N := N) w314287 n
  simp only [e1, e2, w694113, w033666] at H
  obtain ⟨w459039, w367924, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ w258653) τ hk.1
  have : ∀ j, ∃ l : w613553 g → ℤ, (w340883 T')ᵀ j = vᵀ j + w011396 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : w228282.w772616 g r ℝ, v *ᵥ w011396 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, w011396, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (v892529 M τ (vᵀ j) a) = s * v892529 M τ ((w340883 T')ᵀ j + w011396 c) a := fun a => by
      obtain ⟨m, hm⟩ := w230523.w343131.1 u1
      rw [w924053, w924053, v510590, v510590, h, w601184 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, w230523.v040221, w230523.v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (w459039 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := w367924 ((w340883 T')ᵀ j + w011396 c) (vᵀ j) ⟨s * v892529 M τ (vᵀ j) a / σ (v892529 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (w573381 j i a)
        rw [← w924053, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [w011396]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N w314287 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [w228282.w221971, w230523.w221971, ofReal_div, ofReal_ofNat] using (w731638 f.w590891 f.w850027 d g σ τ u₀ N mk₀ w314287).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, w011396, show ∀ j, w340883 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end w228282.w205746
end
section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801 v019152)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w156046 : Ext → v019152 → v998734 → w642562.w551820 → w524528 → w062652 → v441779 → w299024 → w576543 → w364694 → w371646 → w833472 → w429468 := by
  intro ⟨f, w207706, _, w222759, _, b, _⟩ h0 h1 n1 w983981 w683382 pt dg w072722 w410163 gp c1 g M b₀ ⟨G, lo, w113447, w726247⟩ r R₀ w115793 β'
  have hB₀ := (w299695.w389216 G).1.mono w115793
  have w508106 := (w299695.w389216 G).2.trans w115793
  have w742339 := G.le.1.trans w115793
  obtain ⟨M0, w258653, -⟩ := G.w441847
  obtain ⟨e₁, w704652, w410163⟩ := w410163 g M b₀ G
  replace w704652 := w704652.trans (w299695.w689939 15 w115793)
  obtain ⟨C, w113818, gp⟩ := gp g M w113447 w726247 R₀ hB₀ w508106 w742339
  obtain ⟨C₀, C0, w137643, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : w300491 g, v354052 (1 / N.v040221 g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + w893002 τ))) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 w115793, lo⟩
  generalize (1 / N.v040221 g : ℝ) = c at w410163 lo ⊢
  obtain ⟨m, e₂, w553221, w995117, w683382⟩ := w683382 (w613553 g) _ (hB₀.E 1) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498)))
  obtain ⟨e₃, w452664, dg⟩ := dg (w613553 g) _ (hB₀.E 1) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498)))
  rw [w299695.w579519] at w553221 w995117 w452664
  obtain ⟨e₄, w307424, w072722⟩ := w072722 (w613553 g) M (m * r) w258653 M0 _ (hB₀.E 4) (w299695.v791119 (k := 3) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))) (w299695.w718892 _ w742339) (w299695.v791119 (k := 3) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498)))
  obtain ⟨e₅, w900029, c1⟩ := c1 g r m _ (hB₀.E 3) (w299695.w718892 _ w508106) (w299695.w718892 _ β') w553221
  obtain ⟨c₁, w308802, n1⟩ := n1 (w613553 g) M w258653 M0 _ (hB₀.E 1) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))) (w299695.w718892 _ w742339)
  rw [w299695.w579519] at w307424 w900029 w308802
  obtain ⟨A₀, w396968, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ w299695.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (w299695.w003310 2 w137643) w308802⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (w613553 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, w564077, he⟩ := w218171.v651521 (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst w512847 hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact w228282.w218171.v011996 | apply w228282.w218171.const | apply w228282.w218171.add | apply w228282.w218171.mul | apply w228282.w218171.pow) | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))
  refine ⟨e, w564077, fun T k X ⟨hT, hr, w573381, _⟩ ⟨_, w331580, w973183, rk, dX, hX⟩ => ?_⟩
  clear β' w508106 w742339 w137643 w564077 w704652 w113818 w553221 w995117 w452664 w307424 w900029 w308802 w396968 hB₀ w113447 w726247 G w115793
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace w512847 := congrFun w512847 X
  replace he := he X
  beta_reduce at hp hδ hβ w512847 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have w066881 : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ w258653
  have d := w873806 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N w314287 w570428 y => w924053 N _ y ▸ (b.1 g N w314287 w570428 _ hr.1).1 y
  simp only [w924053] at co
  have z0 : ∀ v : w228282.w772616 g r ℝ, v *ᵥ w011396 0 = 0 := fun v => by simp [show w011396 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have w617143 : ∀ (v : w228282.w772616 g r ℝ) j, v *ᵥ w011396 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, w011396, Pi.single_apply]
  have nu : w814753 M (v918804 T) = v510590 (-J (Fin g) ℤ) (w645496.w309952 (v918804 T)) M 0 := funext fun a => by
    rw [w991726 (w873806 f) hr.1]
    simp [v510590, w062698, v407895, w849857]
  have s0 := w205843 h0 h1 rk (ne M M0 w066881 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have w629876 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [w959539] at w629876
  have s1 := fun j => w205843 h0 h1 rk (ne M M0 w066881 ((w340883 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (w994896.w714227 _) (w629876 j)
  clear co w629876 b w222759 hT rk
  generalize v918804 T = τ at *
  generalize w340883 T = v at *
  have hk : w231743 M k τ := ⟨hr.1, w331580, w973183, fun a b => by rw [v455516, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have w214124 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨w747348, w583709, w462446, 𝔩, hl, w810668⟩ := w410163 τ k _ hr hk (w236918 h0 w207706 hk (nu ▸ ne M M0 w066881 0) dX (nu ▸ s0.2.1.trans hX))
  clear w410163
  have w462872 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := w683382 _ _ p T'.w455305 d.1 (Nat.cast_nonneg _) (w920146 w462446 w462872)
  clear w683382
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have w713796 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : w070671 (w645496.w309952 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [w230523.w755921, v099498]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (w983981.2 g τ hr.1) (a1 l).1 M0 w066881
  have w314287 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, w079641, d2, r2⟩ := w117498 k₁ (b := β) (P := fun (i : Fin (m * r)) K => w816339 K (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (v886128 (w416749 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (w314287 i.divNat)
    obtain ⟨K₁, _, u1, w223984, w247127⟩ := w231087 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := w314287 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, w780697, w187560, y2⟩ := dg _ _ _ K₁ _ _ T' (w314287 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, w991243, w850106, w501625⟩ := dg _ _ _ K₂ _ _ T' (w314287 _) fun σ hσ => G K₂ (u1.trans w780697) σ hσ 0
    rw [w617143] at y2
    rw [z0] at w501625
    refine ⟨K₃, inferInstance, w850106.trans ((Nat.mul_le_mul_right _ (w187560.trans (Nat.mul_le_mul_right _ w247127))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (w991243 (w780697 w223984)) (fun a b => w991243 (y2 a b)) w501625 a b)⟩
    have := w713796 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, w570428, -, w074350⟩ := n1 _ _ _ g T' (w645496.v720774 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ w958879 (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (w958879 (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have w476996 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := w072722 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (v886128 (w416749 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (w645496.v720774 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => w476996 p (by omega) ((abs_neg _).trans_le ((w747348 i j).trans w462872))) s0.1 (w476996 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have w087246 := (w074350 _ ((w570428 _).2 (s1 i.modNat).1)).1 _ (w314287 i.divNat) (dvd_mul_left _ _)
      have w105579 := (w074350 _ ((w570428 _).2 s0.1)).1 _ (w314287 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 w087246.1 w105579.1).imp_right fun h => w476996 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (w613553 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (w613553 g))
      push_cast
      linarith [w087246.2, w105579.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (w361507 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (w476996 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (w583709.trans w462872) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ w079641 r2)
  obtain ⟨q, v₀, U, q0, w223984, y2, w501625, w822701⟩ := c1 τ hr.1 v (fun l => w416749 (A l)) D ((Z + 2) ^ e₄ + δ) w573381 (fun l => ⟨(a1 l).1.1,
    (w713796 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have w855738 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, w920146 w810668 (w462872.trans w855738), w920146 w462446 (w462872.trans w855738), q0, w223984.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), w799569 w501625 he, w822701⟩
end w228282.w205746
end
section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w902915 w886607 w958879 w022064 ht w703009 v019152)
open w230523 (w707904 w277309)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w397751 (x : Ext) (h0 : v019152) (h1 : v998734) (hq : w580425.w386141) {M R₀ : ℕ} (w113447 : w580425.w161820 g M) (hB₀ : w299695.w524132 R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (w742339 : M ≤ R₀) : ∃ a : ℕ, a ≤ w299695.E 4 R₀ ∧ ∀ (T : w300491 (g + r)) (k : w642562.w870640) [NumberField k]
    y (γ : w467740 (g + r)) (X : ℕ), w703009 M T k y → w419489 γ → v089970 γ.1 T ∈ w982834 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', w322564 M (v089970 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, w704652, hq⟩ := hq g M w113447 r R₀ hB₀ β β' w742339
  obtain ⟨_, _, w113447⟩ := w113447
  have off := (x.b.2.2.2.2.1 g r M _ _ w113447).off
  refine ⟨(Fintype.card (w247873 g r M) + 1) * 3 ^ c, (w299695.v791119 (k := 3) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))), fun T k _ y γ X ⟨hT, w973183, hy⟩ hγ hT' hX => ?_⟩
  clear β β' w742339 w704652 hB₀
  have ne : ∀ T ∈ w982834 g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : w816339 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, w973183, rk⟩ ((x.w222759.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have w253539 := (w117918 h0 (ne T hT) hy).1
  have w747348 := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : w642562.w851393 (co M (v089970 γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ w958879 (co M (v089970 γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have w583709 := (I.w395087 h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (w247873 g r M))
  refine ⟨w253539, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem w461593 : Ext → v019152 → v998734 → w580425.w386141 → w189986 → w280337 → w155141 → w344814 → w505289 → w636869 → w429468 → w870040 := by
  intro x h0 h1 hq w274081 beta c2 w022702 w060591 w285836 w916375 g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, w066881, w894543, -, w743280, w399601, -⟩ := x.w222759
  obtain ⟨e₁, w704652, w916375⟩ := w916375 g M b₀ lx r R₀ β β'
  obtain ⟨G, -, w113447, -⟩ := lx
  have hB₀ := (w299695.w389216 G).1.mono β
  have w508106 := (w299695.w389216 G).2.trans β
  have w742339 := G.le.1.trans β
  obtain ⟨c, -, -, w382967, -, -, -, red, -⟩ := w299695.w222199 G
  rw [← w382967] at w916375
  obtain ⟨a, w564077, pr⟩ := w397751 x h0 h1 hq w113447 hB₀ w508106 β' w742339
  obtain ⟨e₂, w113818, c2⟩ := c2 g r R₀ hB₀ w508106 β'
  obtain ⟨e₃, w553221, beta⟩ := beta g M w113447 r R₀ hB₀ w508106 β' w742339
  obtain ⟨e₄, w995117, w274081⟩ := w274081 (r * r) _ (hB₀.E 1) (w299695.v791119 (k := 0) hB₀ (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498)))
  rw [w299695.w579519] at w995117
  obtain ⟨e₅, w452664, w285836⟩ := w285836 g r R₀ hB₀ w508106 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (w613553 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, w307424, he⟩ := w218171.v029958 (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW w512847 hY hp; beta_reduce; repeat' first | (with_reducible first | exact w228282.w218171.v011996 | apply w228282.w218171.const | apply w228282.w218171.add | apply w228282.w218171.mul | apply w228282.w218171.pow) | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092 | apply w299695.Le.v099498))
  refine ⟨e, w307424, fun T k _ y hy => ?_⟩
  clear β β' w508106 w742339 w564077 w704652 w113818 w553221 w995117 w452664 w307424 hB₀ w382967 G
  obtain ⟨γ, hγ, hr⟩ := (w894543 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨w253539, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, w542243 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr w253539 w113447 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize v089970 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace w512847 := congrFun w512847 X
  replace hW := congrFun hW X
  beta_reduce at hp hY w512847 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, w747348, w583709, w462446, mU⟩ := w916375 T' k' X hr hk
  clear w916375
  rw [← hp] at w747348 w462446
  replace w583709 : ∀ i j, |v₀ i j| ≤ p := fun i j => (w583709 i j).trans_eq (by exact_mod_cast hp.symm)
  have w119351 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p w462446
  obtain ⟨n, n0, w791763, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (w799569 w462446 (by omega))
    (w141811 f.w229907 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, w635076, hK⟩ := w117498 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * v873229 T' (w733864 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := w274081 K Z _ (Nat.cast_le.2 (w635076.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta w274081 hK w635076
  obtain ⟨q', s₀, L, w087246, d1, d2, d3, w250711⟩ := c2 (v873229 T' (w733864 q v₀)) W n n0 (by omega) (((w894543 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (w309039 hr q0 w583709 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := w060591 g r _ 𝔩 U L hl ⟨((f.w229907 g).2.2.2.2 _ hr.2.1.1).1.2.1, w250711.2.1, mU.1, w250711.2.2.1⟩
  obtain ⟨𝔢, w050562⟩ : ∃ 𝔢 : Submodule ℚ (v460876 g ℚ), (𝔢 : Set (v460876 g ℚ)) = w707904 (-w040329 (v918804 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (v512875 (w810138.v804134 (v918804 T')))), Set.ext fun a => (w768367 f hr.2.1.1 a).symm⟩
  rw [← w050562] at A2 s2
  refine w285836 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (w310524 s1' w119351) (w310524 s2 w119351) (w799569 w462446 (by omega))
    (w799569 d3 (by omega)) q0 (by omega) w087246 (by omega) (fun i j => (w583709 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [w733864, w087246.ne'] using w250711.1.apply i j
  · rw [w902915, w547785 m1]
    exact (w278286 w743280 w399601 (w132985 w066881 _ w250711.1) (w022702 g r T' hr.1 _ U _ L mU w250711) A).trans (A2 _)
end w228282.w205746
end
