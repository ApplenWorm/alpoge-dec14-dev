import P.M25843
import P.M82020
import P.M35156

set_option autoImplicit false
noncomputable section
namespace w175273.v528738
open Matrix Module w581521 w581521.L w581521.w063846 w581521.w234091
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852 w930260 v019152)
open w566471 (w379915 w145824)

open IntermediateField in
theorem w402393 : w655785 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, w314287, h⟩ := w228282.w642562.v930162.w402393 ℚ⟮ζ⟯
  exact ⟨N, w314287, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem w452469 (wt : w930260) (h0 : v019152) (f1 : w230523.w459039) (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) : w954703 := by
  intro re w222901 w391106 m0 hK pt t1 t2 w823203 w748634 _ _ w482155 w845117 S w570589 sz D
  obtain ⟨κ, R, hR, w153357⟩ := w524655 re w222901 m0 pt t1 t2 w823203 (S.C D)
  obtain ⟨c₁, w570589⟩ := w570589 D
  obtain ⟨W, la⟩ := v761359 wt h0 f1 w402393 w391106 m0 hK w482155 w845117 sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : w870640) [NumberField k₀] [NumberField k],
      (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → ∀ b (N : ℕ), D.v970510 b y → b ≤ D.v804134 y → D.v699124 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (w295602 D.n ℚ) < finrank ℚ b + j → w219439 D (A ^ c) y y' ∨
        w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ w219224 i' b N tb lb w271599 hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, w430135, hQ⟩ := w153357 y hy b N tb w271599
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases w942729 : H.v721114 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, w410407, w013148, w116464, hN'⟩ := w942729
        obtain ⟨s1, s2, w624511, w886459⟩ := v791119 w924829 w485162 w883369 tb lb w p w410407 w013148 ne w271599 w116464
        refine (ih A A2 y hy y' k₀ k i₀ w219224 i' _ _ s1 s2 w886459 ?_ (by have := Submodule.finrank_lt_finrank_of_lt w624511; omega)).imp
          (fun ⟨V, M, a1, a2, a3, w560602, w531508⟩ => ⟨V, M, a1, a2, a3, w560602.trans (pow_le_pow_right₀ A1 (by omega)), w531508⟩)
          fun h => w322135 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have w362677 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ w219224 i' (((w485162 D b y).2 tb).1 x w)
        (v286093.w898133 w.2 ▸ v286093.w529582 tb.1.1) hQ (fun x' E _ ξ h h' => (w570589 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left w942729)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, w271599, hN.trans (pow_le_pow_right₀ A1 (by omega)), v286093.w898133 w.2 ▸ h⟩)
          fun h => w322135 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ w379915 A2 (le_trans (by exact_mod_cast w430135) (w145824 (by positivity)
          (w379915 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := w362677 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (w362677 _ p2) (by gcongr) (by positivity) (by positivity)) (w379915 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (w145824 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (w295602 D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ w219224 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (w748634 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ w219224 i' ⊥ 1 ⟨v286093.w536226 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(w041353 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := w467416 lv w599009 (inv_mem hγ) h
  rwa [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this

theorem v005202 (a : w481439) : w970778 := w438353 a.G.f.w464591
theorem w251239 (a : w481439) (x : w037870) (y : w281848) (f1 : w230523.w459039) : w954703 := w452469 a.wt a.h0 f1 x.lv x.w924829 x.w485162 x.w599009 y.w883369
end w175273.v528738
