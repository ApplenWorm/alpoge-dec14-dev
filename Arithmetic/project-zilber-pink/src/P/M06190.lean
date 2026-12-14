import P.M77201
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace w581521.w608183
open Matrix
section w277144
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end w277144
section w167904
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end w167904
section w417914
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {x : w295602 n K} {π : ℤ → w427199 n K}
end w417914
section w894522
variable {l : ℕ} [Fact l.Prime]
end w894522
section w020371
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}
end w020371
section w591961
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]
end w591961
section w293729
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}
end w293729
section w541292
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]
end w541292
section w088893
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}
end w088893
section w501380
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]
variable [CharZero K]
end w501380
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 ((w929030 + 1) * w685684 + ((w929030 + 1) * w685684 + (w929030 + 1)))) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w008407 w929030 w685684)) i := w718927 (b := (w929030 + 1) * w685684 + ((w929030 + 1) * w685684 + (w929030 + 1))) le_rfl
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w661683 w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 ((w661683 + (w929030 + 1)) * w685684 + (w661683 + (w929030 + 1)))) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w695599 w661683 w929030 w685684)) i := w718927 (b := (w661683 + (w929030 + 1)) * w685684 + (w661683 + (w929030 + 1))) le_rfl
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w661683 w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 (w008407 w929030 w685684 + (w695599 w661683 w929030 w685684 + 1))) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w089912 w661683 w929030 w685684)) i := w718927 (b := w008407 w929030 w685684 + (w695599 w661683 w929030 w685684 + 1)) le_rfl
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w661683 w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 (w089912 w661683 w929030 w685684 * w685684 + w089912 w661683 w929030 w685684)) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w872396 w661683 w929030 w685684)) i := w718927 (b := w089912 w661683 w929030 w685684 * w685684 + w089912 w661683 w929030 w685684) le_rfl
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w661683 w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 (w872396 w661683 w929030 w685684 * w685684 + w872396 w661683 w929030 w685684)) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w301246 w661683 w929030 w685684)) i := w718927 (b := w872396 w661683 w929030 w685684 * w685684 + w872396 w661683 w929030 w685684) le_rfl
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (w661683 w929030 w685684 : ℕ) [w399838.T.w488775 S (w399838.T.w943200 (w301246 w661683 w929030 w685684 + w695599 w661683 w929030 w685684 + w008407 w929030 w685684)) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w773690 w661683 w929030 w685684)) i := w718927 (b := w301246 w661683 w929030 w685684 + w695599 w661683 w929030 w685684 + w008407 w929030 w685684) le_rfl
theorem w519420 [w399838.T.Sc] (w454723 : T.w681509) (fb : w581521.w608183.T.w920562) (w663158 : w581521.w608183.T.w981869) (w217802 : w581521.w608183.T.w643235) : w581521.w608183.T.w851379 := by
  intro c
  obtain ⟨w661683, w868705⟩ := w454723 c
  obtain ⟨w929030, hCF⟩ := fb c
  obtain ⟨w685684, w768911⟩ := w663158 c
  obtain ⟨w110973, hCE⟩ := w217802 c
  refine ⟨0, fun C _ => ⟨4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg w112245 hκ
  obtain ⟨T, w416322⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, w416322] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← w416322]; exact d.tt.2.2
  have w449538 : T ∈ G L ℚ_[l] := by rw [← w416322, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, w700477⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have w112801 : v364617 L (w972854 l) c b := by rw [← w700477]; exact d.ok.1
  have hb1 : 1 ≤ b := w812994 L (w972854 l) w112801
  have w055743 : 0 ≤ b := zero_le_one.trans hb1
  have w239942 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.w319400.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.w084346
  have w009678 : 2 ≤ c := by have := w112801.1; omega
  have hZc : w873665 L c d.x := w187171 hZ2 w009678
  have hxb : v080436 (w972854 l) b d.x := by rw [← w700477]; exact d.w236842.1 d.x (by simp)
  have w329088 : ∀ j : ℤ, ∃ π : w427199 n ℚ_[l], w779333 (w972854 l) (b ^ w661683) π ∧
      ∀ i (y : w295602 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, w146873, hπ⟩ := w868705 n L ℚ_[l] (w972854 l) b w112801 d.x hZc hxb {j}
    refine ⟨π, w146873, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π w429795 hπ using w329088
  have hB0 : 0 ≤ b ^ w661683 := pow_nonneg w055743 w661683
  have hx0 : d.x ∈ wt L d.x 0 := by rw [w188363, w581521.L.w567354]; simp
  have w318454 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have w323643 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← w318454]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have w859001 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.w319400.2.2 d.x hex).1
  have w706548 : d.e * T.1 = T.1 * d.e := w508520 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (w275695 w859001 hy)]
  have w109140 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right w706548).eq
  have w307727 : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have w009056 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w307727).1
  obtain ⟨⟨w578897, w370123⟩, ⟨w215903, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 w307727).2
  have w860707 : (k : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have w759457 : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 w860707 _ (by simp)
  have w958288 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right w759457).eq
  have w121855 : w581521.L.w954675 L k.1 := w009056.1.1
  have w607868 : w581521.L.w954675 L (k⁻¹).1 := w009056.1.2
  have w010802 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w678097)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, w112245]
  have w213021 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (w680626 w759457 (w680626 w706548 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨w169478, -⟩, ⟨w153385, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, w165578⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have w108657 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← w165578]; exact w648229 he
  have hVs : Lie.Sub L V := by rw [← w165578]; exact w238622 he fun a ha => (ty.w319400.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← w165578]; exact w543856 he fun a ha => (ty.w319400.2.2 a ha).2
  have hxV : d.x ∈ V := (w108657 _).2 hex
  by_cases w387345 : a ≤ (w929030 + 2 * w661683) * β
  · have hs := w515442 hZ2 hπ hB0 w429795 hT w578897 w215903
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683) ≤
        (l : ℝ) ^ ((4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684) * β) := by
      rw [hz, ← w700477, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ w678097 (by nlinarith [w387345, Nat.zero_le (w773690 w661683 w929030 w685684 * β)])
    exact ⟨w118238 hs.1 hle, w118238 hs.2 hle⟩
  have hlg : (w929030 + 2 * w661683) * β < a := not_le.1 w387345
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ w661683 * b ^ w661683) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have w917417 : b ^ w929030 * (b ^ w661683 * b ^ w661683) = (l : ℝ) ^ ((w929030 + 2 * w661683) * β) := by
    rw [← w700477, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ w929030 * r < 1 := by
    have e1 : b ^ w929030 * r = (l : ℝ) ^ ((w929030 + 2 * w661683) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← w917417, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ w239942 hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have w184298 : k.1 *ᵥ d.x ∈ V := (w108657 _).2 (w680626 w759457 hex)
  have w806963 : w873665 L c (k.1 *ᵥ d.x) := w661008 w121855 hZc
  have w601319 : v080436 (w972854 l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := w370123.v821038 hxb (abs_nonneg _) w055743
    rw [sub_mulVec, one_mulVec] at h1
    exact w160569 h1 (mul_le_of_le_one_left w055743 w010802)
  have w058584 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [w213021 _ (w680626 w109140 ((w108657 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have w774620 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (w108657 _).2 (w680626 w958288 ((w108657 z).1 hz))
  have w005740 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := w656934 w607868 hz; rwa [w005740] at this
  have w752278 : ∀ i, w623087 (w972854 l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, w068985 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(w108657 _).2 (w680626 w759457 ((w108657 y).1 (Submodule.mem_inf.1 hy).1)), w656934 w121855 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := w983428 hZ2 hπ hB0 w429795 hT w169478 w058584 w215903 w774620 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (w972854 l) b w112801 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc w806963 w184298 w601319 hρ w752278
  have w489760 : b ≤ b ^ (w929030 + 1) := le_self_pow₀ hb1 (by omega)
  have w401770 : 0 ≤ b ^ w929030 * r := mul_nonneg (pow_nonneg w055743 _) hr0
  have w833284 : b ^ w929030 * r ≤ b ^ (w929030 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have w104329 : w873665 L c (-d.x) := w035298 hZc
  have w564954 : v080436 (w972854 l) b (-d.x) := w789418 hxb
  have w932758 : -d.x ∈ V := V.neg_mem hxV
  have w721042 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w929030 + 1)) (w848465 w112801 w489760) V d.x (b ^ w929030 * r) hZc
    (w160569 hxb w489760) hVs hxV w401770 w833284).2
  obtain ⟨w933080, w108786, w457044, huV, w908263, -⟩ := w721042 u hu
  obtain ⟨-, w122337, -, -, -, -⟩ := w721042 u⁻¹ w457044
  rw [← pow_succ] at hu'
  have w525757 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w929030 + 1)) (w848465 w112801 w489760) V (-d.x) (b ^ (w929030 + 1)) w104329
    (w160569 w564954 w489760) hVs w932758 (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨w280512, w601233, w014532, w486781, -, -⟩ := w525757 u' hu'
  obtain ⟨-, w226684, -, -, -, -⟩ := w525757 u'⁻¹ w014532
  have hu1 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684)) u.1 := w385227 (w118238 w108786 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg w055743 _) _) hρ.le)) (one_le_pow₀ hb1)
  have w826580 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684)) (u⁻¹).1 := w385227 (w118238 w122337 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg w055743 _) _) hρ.le)) (one_le_pow₀ hb1)
  have w257856 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684 + (w929030 + 1))) u'.1 :=
    w385227 (by rw [← w987680 b (w929030 + 1) w685684]; exact w601233) (one_le_pow₀ hb1)
  have w659369 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684 + (w929030 + 1))) (u'⁻¹).1 :=
    w385227 (by rw [← w987680 b (w929030 + 1) w685684]; exact w226684) (one_le_pow₀ hb1)
  have w532320 : w779333 (w972854 l) (b ^ 0) k.1 := by rw [pow_zero]; exact w578897
  have w037248 : w779333 (w972854 l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact w215903
  obtain ⟨m, w424745⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have w690464 := (hCE n L ℚ_[l] (w972854 l) b w112801).1
  have w763151 : m ∈ G L ℚ_[l] := by rw [w424745]; exact mul_mem (inv_mem (mul_mem (w690464 w933080) (w690464 w280512))) w009056
  have w701725 : w581521.L.w954675 L m.1 := w763151.1.1
  have w978027 : m.1 *ᵥ d.x = d.x := by
    rw [w424745, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (w508520 hZ2 fun i _ y hy => by
    have w508645 : m.1 *ᵥ y ∈ wt L d.x i := by have := w176686 w701725 hy; rwa [w978027] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ w508645, mulVec_smul])
  have hk' : k = u * u' * m := by rw [w424745, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [w424745]; group
  have hm1 : w779333 (w972854 l) (b ^ w008407 w929030 w685684) m.1 := by
    rw [w424745, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w008407; ring))
      (w849885 w055743 (w849885 w055743 w659369 w826580) w532320)
  have w793040 : w779333 (w972854 l) (b ^ w008407 w929030 w685684) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w008407; ring))
      (w849885 w055743 w037248 (w849885 w055743 hu1 w257856))
  have w676805 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact w774620 _ (w108851 huV (w108851 w486781 hy))
  have w647923 := (hCE n L ℚ_[l] (w972854 l) b w112801).2.1
  have w731784 : w581521.L.w954675 L (T⁻¹).1 := w449538.1.2
  have w998656 : ∀ (h : w295602 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(w108657 _).2 (w680626 w109140 ((w108657 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := w656934 w731784 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have w057820 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, w323643]
  have hU' : w265173 L (w972854 l) c V (-d.x) (b ^ (w661683 + (w929030 + 1))) (T⁻¹ * u' * T) := by
    have := w966234 (P := T⁻¹) (r' := b ^ (w661683 + (w929030 + 1))) w647923 w731784 (by rw [neg_neg]; exact w998656 d.x (-1) w323643)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact w090629 hZ2 hπ hB0 w429795 hT
          (w759414 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg w055743 _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have w802162 := w763077 hZ2 hπ hB0 w429795 hT
  have hU : w265173 L (w972854 l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * (b ^ w929030 * r)) (T⁻¹ * u * T) := by
    have := w966234 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * (b ^ w929030 * r)) w647923 w731784 (w998656 (-d.x) (-1) w057820)
      (fun y _ hyr => w802162.2.v821038 hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) w401770) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (w661683 + (w929030 + 1)) := le_self_pow₀ hb1 (by omega)
  have w315701 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w661683 + (w929030 + 1))) (w848465 w112801 hb2) V (-d.x) (b ^ (w661683 + (w929030 + 1))) w104329
    (w160569 w564954 hb2) hVs w932758 (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨-, w621273, w820639, -, -, -⟩ := w315701 _ hU'
  obtain ⟨-, w624094, -, w873185, -, -⟩ := w315701 _ w820639
  have hV1 : w779333 (w972854 l) (b ^ w695599 w661683 w929030 w685684) (T⁻¹ * u' * T).1 :=
    w385227 (by rw [w695599, ← w987680]; exact w621273) (one_le_pow₀ hb1)
  have hV1' : w779333 (w972854 l) (b ^ w695599 w661683 w929030 w685684) (T⁻¹ * u' * T)⁻¹.1 :=
    w385227 (by rw [w695599, ← w987680]; exact w624094) (one_le_pow₀ hb1)
  obtain ⟨w454046, w721472⟩ : ∃ w454046, w454046 = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) w454046 := by
    rw [w721472]; exact w391011 w055743 w793040 (w391011 w055743 hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ w454046 = w454046 := (w108657 _).1 (by rw [w721472]; exact w676805 _ (w108851 w873185 hxV))
  have w494636 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ w454046 := by
    rw [w213021 w454046 hwV, w721472]
    conv_lhs => rw [w494636]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have w457901 : b ≤ b ^ w089912 w661683 w929030 w685684 := le_self_pow₀ hb1 (by unfold w089912; positivity)
  have w027313 : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := w169478.v821038 hwb zero_le_one (pow_nonneg w055743 _); rwa [one_mul] at this
  have w849155 : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    w266556 w027313 (w160569 hxb w457901)
  have w024270 : d.x ∈ lo L (-d.x) 0 := w013866 le_rfl (by simpa using w105574 hx0)
  have w270048 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, w323643]; simp only [Units.val_mul, ← mulVec_mulVec, w318454]
  have w404960 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [w270048]
    refine w998656 (-d.x) (-1) w057820 _ (Submodule.mem_inf.2 ⟨V.sub_mem (w108851 huV hxV) hxV, ?_⟩)
    have := w908263 0 d.x w024270; rwa [zero_sub] at this
  have w015004 := w768911 n L ℚ_[l] (w972854 l) (b ^ w089912 w661683 w929030 w685684) (w848465 w112801 w457901) V d.x (b ^ w089912 w661683 w929030 w685684) hZc
    (w160569 hxb w457901) hVs hxV (pow_nonneg w055743 _) le_rfl
  obtain ⟨ũ, w295161, w129813⟩ := w015004.1 _ w404960 w849155
  rw [w987680] at w295161
  have w604278 : b ≤ b ^ w872396 w661683 w929030 w685684 :=
    w457901.trans (pow_le_pow_right₀ hb1 (by unfold w872396; exact Nat.le_add_left _ _))
  have w531711 := (w768911 n L ℚ_[l] (w972854 l) (b ^ w872396 w661683 w929030 w685684) (w848465 w112801 w604278) V d.x (b ^ w872396 w661683 w929030 w685684) hZc
    (w160569 hxb w604278) hVs hxV (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨-, w298839, w483257, -, -, w975298⟩ := w531711 ũ w295161
  obtain ⟨-, w253703, -, -, -, -⟩ := w531711 ũ⁻¹ w483257
  have w589945 : ũ = T⁻¹ * u * T := w975298 _ _ hU (by rw [w129813, add_sub_cancel])
  have w492985 : w779333 (w972854 l) (b ^ w301246 w661683 w929030 w685684) (T⁻¹ * u * T).1 :=
    w385227 (by rw [← w589945, w301246, ← w987680]; exact w298839) (one_le_pow₀ hb1)
  have hUU' : w779333 (w972854 l) (b ^ w301246 w661683 w929030 w685684) (T⁻¹ * u * T)⁻¹.1 :=
    w385227 (by rw [← w589945, w301246, ← w987680]; exact w253703) (one_le_pow₀ hb1)
  have hfin : b ^ w773690 w661683 w929030 w685684 ≤ (l : ℝ) ^ ((4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684) * β) := by
    rw [← w700477, ← pow_mul]
    exact pow_le_pow_right₀ w678097 (by nlinarith [Nat.zero_le ((4 * (w929030 + 2 * w661683) + 2 * w661683) * β)])
  rw [heq]
  refine ⟨w118238 ?_ hfin, w118238 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact w849885 w055743 (w849885 w055743 w492985 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w773690; ring)) (w849885 w055743 (w849885 w055743 w793040 hV1') hUU')
end w581521.w608183
