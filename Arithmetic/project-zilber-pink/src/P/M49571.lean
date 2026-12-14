import P.M02963
import P.M10005
import P.M04322

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w873806 (f : Frame) : w514288 := w307556 f.w831488 f.w587991 (v560712 f.w831488)
theorem w583935 (f : Frame) : w979360 := v321794 f.w587991 f.w125240 f.w458759 (w873806 f) (w230523.w512401 w230523.w039942)
theorem w171989 (f : Frame) : w167404 := w393090 f.w327293 f.w523711 w230523.Z.w617143
theorem w344072 (f : Frame) : w914779 := T.w002667 f.w831488 f.w643367 f.w229907 f.w327293 f.w847376 f.w590891 f.w624923
theorem w295603 : w230523.w749787 := w230523.Z.w020316 w230523.v385814 w230523.Z.w617143
theorem w859484 : w230523.w248003 := w230523.w574061 w230523.w204557 w230523.Z.w617143 w295603 w230523.w292589 w230523.e2 (w230523.w694113 w266017 w230523.w531433) (w230523.w033666 w230523.w531433 w230523.v385814 w230523.v357555)

theorem w920146 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : w230523.v721114 U X) (le : X ≤ Y) : w230523.v721114 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem w635558 : w537250 := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have w924829 := f.w327293
  have w485162 := f.w590891
  have w307556 := w873806 f
  have d0 := w230523.v597811
  have d3 := w230523.D.v922245
  have g2 := v113116 f.w831488 f.w820179 w230523.w085608
  have w731638 := w731638 w485162 f.w850027 w307556
  have w002667 := w344072 f
  refine w188696 (w258983 (f.w587991 g c c0) (w583935 f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, w120277⟩ := w120277 f.w224482 (w230523.v725549 w230523.w468026) g _ c 𝒯 B c0
  obtain ⟨κ, w393090⟩ := w171989 f g c c0
  obtain ⟨a, w574061⟩ := w859484 (w613553 g)
  obtain ⟨c', c1, w886459⟩ := f.w224482 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := v505362.v029958 (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (w613553 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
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

theorem w457809 (base : w006228) (a1 : w496287) (w560602 : w347176) (w079641 : v972529) (d : w514288) (g : ℕ) : w143928 fun M => ∀ (τ : w300491 g) k σ, w231743 M k τ →
    w409063 k σ → ∃ u, w180751 σ τ τ u ∧ w217070 (2 * M) (u (2 * M)) 1 := by
  have c2 := w230523.w512401 w230523.w039942
  refine w188696 (w258983 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨w258653, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
