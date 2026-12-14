import P.M03261
import P.M22545
import P.M62156
import P.M45233
import P.M67687
import P.M04322

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem w791791 (w002667 : w914779) (w029795 : w206792) : w299695.w052837 := by
  intro g M R₀ hR hκ hM w126389 w596958 lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ w299695.w731930 (99 * r) R₀ ∧ ∀ (τ : w300491 g) k, w231743 M k τ → Module.finrank ℚ (v804134 τ) < r →
      ∃ N, w632472 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, w986238⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := w449691 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, w299695.w546623 hR (by
        rw [w986238]; have := w299695.w765902 (99 * r) R₀; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), fun τ k hk hr => ?_⟩
      clear β
      have e := (w002667 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, w951349, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := w596958 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((w002667 g τ hk.1).2.2.2.2 𝔫 w951349 nm nn) nm n0 nd
        obtain ⟨N₁, c1, w747348⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (w145824 (by positivity) (w379915 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast w747348).trans
          (w145824 (by positivity) (w379915 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((w145824 (by positivity)
          (w379915 p2 (w379915 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (v460876 g ℚ) + 1)
  replace β := β.trans (w299695.w313451 (w299695.w938564 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ w299695.E 3 R₀ := w299695.v791119 (k := 2) hR (by have := w299695.w718892 2 w126389; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, w614456⟩ := w029795.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (v804134 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (w002667 g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (w299695.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem w823818 (w079641 : v972529) (w924829 : w311857) (w485162 : w814132) (w307556 : w514288) (d2 : v601280) (d0 : w230523.w109557) (d3 : w230523.w033410) (w574061 : w230523.w218829)
    (w560602 : w347176) (c2 : w230523.w817818) (g2 : v511044) (w731638 : w792351) (w969539 : w172155) (w120277 : w299695.w329725) (w002667 : w914779) (w817409 : w065675) {g M R₀ : ℕ}
    (G : w299695.w767388 g M R₀) : ∃ e, e ≤ w299695.E 15 R₀ ∧ w299695.w988602 g M e := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, hcR, B, red, -⟩ := w299695.w222199 G
  have hM := G.w441847.1
  have g1 := w908668 w560602 w307556 c2 hM G.w441847.2.1 B G.w670872
  generalize w102747 g M = 𝒯 at B
  replace w120277 := w120277 g M R₀ G
  rw [← w382967] at w120277
  obtain ⟨m, rfl⟩ := G.w441847.2.1
  obtain ⟨C, w164545⟩ : ∃ C : ℝ, C = w299695.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, w704652, hn⟩ : ∃ n : ℕ, n ≤ w299695.E 5 R₀ ∧ |C| + (g + Fintype.card (w613553 g)) < 2 ^ n := ⟨_, le_rfl,
    w299695.w651855 (w299695.w117147 (k := 4) hR (by rw [w164545]; have := le_refl (w299695.E 4 R₀); have := w299695.up (k := 4) (w299695.w079476 hR hκ); have := w299695.w718892 4 hκ; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))⟩
  rw [← w164545] at w120277
  obtain ⟨κ, w113818, w817409⟩ := w817409 g c c0 R₀ hR hκ hcR
  obtain ⟨a, w553221, w574061⟩ := w574061 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w553221
  suffices h : ∀ (τ : w300491 g) k η, v354052 c τ → w231743 (4 * m) k τ → v489348 (4 * m) k τ η → ∃ N, w632472 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, w299695.v791119 (k := 14) hR (by have := w299695.up (k := 14) w704652; have := w299695.up (k := 14) w553221; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (w969539 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, w303234 w079641 γ hk.1 ▸ (w969539 g γ⁻¹ _).1 N cN, hN⟩
  clear w704652 w113818 w553221 w164545 w382967 hcR hκ hR G
  intro τ k η hr hk hh
  have w513829 := w120277 τ k η hr hk hh
  obtain ⟨w512593, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (w002667 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (w924829 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (w307556 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := w118667 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-w040329 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI w512593 (fun c => by
    have : (s • w309952 τ) (w230523.w755921 c) = s * w814753 (4 * m) τ fun i => ⟨c i * (2 * m), by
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
  obtain ⟨N', cN, hN'⟩ := w817409 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have w855738 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have w322294 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd w855738 w322294 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have w153357 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have w586492 : (0 : ℝ) ≤ g + Fintype.card (w613553 g) := by positivity
  refine w145824 (by positivity) (w379915 p2 (w145824 (by positivity) (w379915 p2 (w379915 p2
    (w379915 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact w379915 p2 w855738 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) w322294 x0 (by positivity)

theorem w135060 (w079641 : v972529) (w285968 : w129794) (w497427 : w973823) (w811016 : w753698) (w599009 : w997614) (w697152 : w299695.w568835) (w307556 : w514288) (w560602 : w347176)
    (c2 : w230523.w817818) (w020316 : w230523.w849656) (w969539 : w172155) (w393090 : w434455) (t1 : v999912) (t2 : w074002) (w823203 : w753392) (w748634 : w563075) (w874698 : v206540) {g M R₀ : ℕ}
    (G : w299695.w767388 g M R₀) : ∃ e, e ≤ w299695.E 16 R₀ ∧ w299695.w130663 g M e := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, -, -, w382967, c0, hcR, B, red, -⟩ := w299695.w222199 G
  have hM := G.w441847.1
  have g1 := w908668 w560602 w307556 c2 hM G.w441847.2.1 B G.w670872
  generalize w102747 g M = 𝒯 at B
  obtain ⟨C, A, w704652, hA, w697152⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ w299695.E 12 R₀ ∧ C ≤ A ∧ w299695.w509102 g c C :=
    ⟨_, _, le_rfl, le_rfl, w697152 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, w113818, w823203⟩ := w823203 g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, w553221, w748634⟩ := w748634 g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', w995117, w673434⟩ := T.w867740 w079641 w285968 w497427 w811016 w599009 w020316 w969539 w393090 c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (w613553 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', w299695.v791119 (k := 15) hR (by have := w299695.up (k := 15) w704652; have := w299695.up (k := 15) w553221; have := w299695.up (k := 15) w995117; have := w299695.up (k := 15) (w299695.w079476 hR hκ); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun τ₀ k w270203 X hk₀ w634972 w797214 w113656 w590193 => ?_⟩
  clear w704652 w113818 w553221 w995117 w382967 hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((w969539 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, w694113⟩ := w599009 g _ ((w079641 g).2.1 γ).1
  obtain ⟨𝔫, w391106⟩ := e1 w270203
  have cm := (e2 τ₀ hk₀.1).1
  have w109547 := ((w694113 _ _ w391106).2.2 τ₀ hk₀.1).2.1 w634972
  have de := (w694113 _ _ w391106).2.1 γ rfl X w590193
  have w357546 := (w694113 _ _ cm).1
  have fn := (w694113 _ _ w391106).1
  rw [← (w079641 g).1] at cm w109547 w357546
  have back := fun N h => w303234 w079641 γ hk₀.1 ▸ (w969539 g γ⁻¹ (v089970 γ.1 τ₀)).1 N h
  have w136914 : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (w973586 γ)
  have le : 𝔫 ≤ v804134 (v089970 γ.1 τ₀) := fun Y hY => by
    have e : v886128 γ.1 * (v886128 γ⁻¹.1 * Y * v886128 γ.1) * (v886128 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv w136914, ← mul_assoc, ← mul_assoc, w136914, one_mul, mul_assoc, w136914, mul_one]
    exact e ▸ (cm _).1 (w797214 ((w391106 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine w113656 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (v460876 g ℚ)
  generalize v089970 γ.1 τ₀ = τ at *
  obtain ⟨v, w573381, w165243⟩ := w697152 𝔫 τ X hr w109547.1 de
  obtain ⟨τ₁, w, w524655⟩ := t1 g 𝔫 τ X _ w109547.1 de.1 (w165243 _).1 (w165243 _).2
  obtain ⟨S, cS, hS⟩ := w823203 τ X (Fintype.card (w613553 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := w679518 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (w573381 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := w748634 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨w557982, t', τ', u', a1, a2, a3, w560602, w531508, w142267⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk w109547 de w w524655
    obtain ⟨δ, hδ⟩ := red τ' w560602.tgt
    exact ⟨τ', u', δ, w560602, hS w557982 t' τ' δ a1 a2 a3 w531508 (by rw [w142267]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((v728609 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), w357546 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (v804134 τ₁).toSubmodule) (t := (v804134 τ).toSubmodule) (w874698 g 𝔫 _ τ τ₁ w109547 le ne w w524655), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := w673434 𝔫 τ τ₁ X N₁ w109547.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem w394363 : w299695.w329725 := w757744 (w926195.w392273 w926195.w821773)

theorem w414233 : w230523.w849656 := w230523.Z.w045014 w926195.hR1

theorem w916709 (f : Frame) : w299695.w052837 := w791791 (w926195.w616420 f.w831488 f.w643367 f.w229907 f.w327293 f.w847376 f.w590891 f.w624923) w926195.w756733

theorem w638254 (f : Frame) (w900349 : w299695.w595886) : w299695.w961974 := fun g M R₀ G => by
  have h := w926195
  have c2 := h.w614425 h.hA1
  have d := h.w562538 f.w831488 f.w587991 (h.hD1 f.w831488)
  have w697152 := w983441 f.w831488 f.w327293
  have w969539 := h.w394784 f.hL2 f.w828501
  have w393090 := w023656 f.w327293 w697152
  have w002667 := h.w616420 f.w831488 f.w643367 f.w229907 f.w327293 f.w847376 f.w590891 f.w624923
  have P := w230523.w448363 h.hA1 (h.w221389 h.hA1 (h.w427030 h.hA2) (h.w349498 h.hB1 h.w347809 h.w789047 h.w503436) h.w821773 c2
    (h.w887311 h.w819175 c2) h.w813406) (h.w726338 h.hA1 (h.w133273 h.w848249)) (h.w522864 h.hA1)
  obtain ⟨a, a1, a2⟩ := w823818 f.hL2 f.w327293 f.w590891 d h.w750152 (h.hD0 h.hA1) h.w453659
    (w230523.w484937 h.w819175 w230523.Z.w267543 w414233 w900349 (h.w238992 h.w118499 h.hR1) (w230523.w461227 P h.w118499) (w230523.w728653 h.w118499 h.hR1)) f.w458759 c2
    (h.w688451 f.w831488 f.w820179 h.hF0) (h.w626430 f.w590891 f.w850027 d) w969539 w394363 w002667 (T.w524260 f.w229907 f.w624923 d w414233 w393090 w002667) G
  obtain ⟨b, w747348, w583709⟩ := w135060 f.hL2 f.w229907 f.w847376 f.w624923 f.w828501 w697152 d f.w458759 c2 w414233 w969539 w393090
    (h.w857782 f.w831488 f.w643367 f.w327293 f.w362824 f.w566668 f.w688367 f.w847376)
    (h.w944431 f.hL2 f.w643367 f.w327293 f.w590891 f.w828501 f.w820179 f.w850027 (h.hK0 h.hR1) h.hK1)
    (T.w212225 f.w831488 f.hL2 f.w643367 f.w229907 f.w327293 f.w847376 f.w590891 f.w828501 w697152 d w414233 w393090 (T.w264246 f.w831488 f.hL2 f.w327293 f.w578794)
      (h.w489200 f.w831488 f.w643367 f.w229907 f.w847376 f.w624923)) (T.w868185 f.hL2 d (h.w203289 h.w821773)) (h.w798747 f.w831488 f.w229907 f.w590891) G
  replace a1 := w299695.up (k := 30) a1
  replace w747348 := w299695.up (k := 30) w747348
  generalize w299695.E 30 R₀ = e at a1 w747348 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, w674330, w399631, w514551, w532452⟩ := w583709 τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, w674330, w399631.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) w747348)), w514551, fun N₁ h =>
      (w532452 N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) w747348)⟩⟩

theorem w528170 (f : Frame) (w293067 : N.w679189) : w365279 := fun g R₀ hR hκ => by
  have := N.w546157 g
  obtain ⟨κ, β, H⟩ := T.w867740 f.hL2 f.w229907 f.w847376 f.w624923 f.w828501 w414233 (w926195.w394784 f.hL2 f.w828501)
    (w023656 f.w327293 (w983441 f.w831488 f.w327293)) (c := 1 / N.v040221 g) (by positivity)
    (fun τ h => ((w293067 g).1 τ h).imp fun _ => (w293067 g).2 _) (hR.E 1) (w299695.w718892 1 hκ) (by
      rw [one_div, inv_inv, N.v040221]; exact Nat.cast_le.2 (w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
  rw [w299695.w579519] at β
  exact ⟨κ, w299695.up β, H⟩

end w810138.w645496
