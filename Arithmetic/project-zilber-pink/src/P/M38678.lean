import P.M79855

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273.S MvPolynomial
open w175273 hiding w529675
open w810138 (w300491 w529675 w613553 w499241 w814753 w816164 w102747)
open w228282 (co w982834 w833695 v918804 w247873 w570889)
open w299695 (E Le w524132 v791119 w938564 w718892)
open w399838.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (w529675 g M))}

theorem v762676 (lv : F.w249175) (go : w056784.w638137) (w321856 : w962713) (sp : w775030) (w022695 : w510500) (mu : w512818) : w283504 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal w234606
  have G := (go g' M (w234606.mono (by norm_num) le_add_self)).good
  have l := G.w441847
  obtain ⟨w595790, w942729, -⟩ : w399838.w224615 B.D R := w302158.2.2.1.1
  replace w595790 : w524132 R := w595790
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have w962180 : w623087 B.D (R + R') := ⟨w595790.mono le_self_add, ⟨w942729.1.trans le_self_add, fun i j k => (w942729.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := w321856 B.D g' m c _ w962180 ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => w942054 (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => w942054 (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal w384715
  obtain ⟨y, u, tr, -⟩ := sp _ _ w962180
  obtain ⟨𝒥, w456816⟩ := w022695 _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (w384715 y u).1.1
  obtain ⟨C, C0, hC⟩ := w713648 w456816 ms
  have w747348 := w208379 (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have w841755 := (mu g' M _ l).1
  have M0 := w234606.1
  have w277002 : 0 < 8 * M ^ 2 * (Fintype.card (w529675 g' M)).factorial := by positivity
  have w779527 : Even (8 * M ^ 2 * (Fintype.card (w529675 g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (w529675 g' M)).factorial = b at w747348 w841755 w277002 w779527
  replace w595790 := w595790.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * w964983.v376252 B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, w938564 w595790 (.mul .v952775 w747348.mono), 2 * q * b, w938564 w595790 (.mul (.mul .v952775 (.v570375 (w735801.trans le_self_add))) w747348.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (v568754.w499379 _).pow_mem w456816.w499379.1 b, fun i => w413931 w456816 ms (u := (w814753 M · i)) (G.base.w499379 i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨v568754.v905798 lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((w810138.w146316 _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (w814753 M) (t.2 y u)).trans hs, w498757 w456816 ms l (w234606.v177035 (by norm_num) (w718892 9 (by omega))) w779527 w841755 v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := v818318 l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.w344779 _ (ms _ u₁)
    refine ⟨_, w938564 w595790 (.pow .v952775 (.v570375 (cs.1.trans le_self_add))), _, v805736.w190024.w338197 l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (w030417 l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end w837530.v821721
