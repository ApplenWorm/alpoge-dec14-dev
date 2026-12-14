module
public import P.M21162

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open w387988.w318623
open scoped MatrixGroups ModularForm

theorem w038517 : w497738 := by
  classical
  intro hMod hInt w044080 w720662 w819823 w842082 w328260 w208019 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ w841186 hlead hj hx hy w937357 w683248 hxw hyw w579418
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have w646646 : M ≠ 0 := by positivity
  obtain ⟨L, v, w573381, w330347, w283896, hint, w107972⟩ := w842082 F φ w M (Nat.one_le_iff_ne_zero.mpr w646646)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have w670613 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M w646646
  have w901455 : ζ ∈ L := w283896 ζ w670613.pow_eq_one
  set w034203 : L := ⟨ζ, w901455⟩
  have w115284 : IsPrimitiveRoot w034203 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp w670613
  have w271428 : v w034203 = 1 := w718502 v w646646 w115284.pow_eq_one
  have w301837 : w034203 ≠ 0 := w115284.ne_zero w646646
  have hvp : v (p : L) = 1 := (w107972 (p : F) (p : L) (by simp)).2 w683248
  have w230514 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have w637320 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have w959614 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply w283896
    rw [hM, pow_succ', pow_mul, w637320, one_pow]
  have w515327 : ∀ b : w012249 p, (b : ℂ) ∈ L := by
    have hle : w012249 p ≤ L.toSubring := by
      unfold w012249
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr w959614)
    exact fun b => hle b.2
  have w393886 : ∀ b : w012249 p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [w637320]; exact isIntegral_one)
    have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold w012249
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := w468873 v w573381 with hB
  have w037827 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have w485603 : ∀ b : w012249 p, (⟨b, w515327 b⟩ : L) ∈ B := fun b => hint _ (w393886 b)
  have w415921 : ∀ i : ℕ, w034203 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, w271428, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := w208019 p L v w573381 w515327 hint
  have w018146 : χ (p : w012249 p) ≠ 0 := by
    intro h
    rw [hχ (p : w012249 p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose w040329 hc1 w009678 hc3 w148024 using fun γ : SL(2, ZMod p) => w720662 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let w809109 : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * w040329 γ m z, w515327 ⟨_, w009678 γ m z⟩⟩
  have w916902 : ∀ γ m z, ((w809109 γ m z : L) : ℂ) = w040329 γ m z := by
    intro γ m z
    simp only [w809109]
    push_cast
    field_simp
  have w135967 : ∀ γ m z, w809109 γ m z ∈ B := fun γ m z => B.mul_mem (w037827 6) (w485603 ⟨_, w009678 γ m z⟩)
  let w007839 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have w413434 : ∀ i : w007839, ∃ z, v (w809109 i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * w040329 i.1 t z, w009678 i.1 t z⟩) w018146
      (fun z => by
        change (p : ℂ) ^ 6 * w040329 i.1 t z = _
        rw [w148024 i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * w040329 i.1 t z, w515327 ⟨_, w009678 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (w393886 ⟨_, w009678 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [w809109, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have w883983 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have w568529 : Fintype.card w007839 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans w883983)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := w328260 L v w007839 (Fin 3 → ZMod p) (fun i z => w809109 i.1 t z) M w034203 w573381 w115284 w230514
    w568529 (fun i z => w135967 i.1 t z) w413434
  let w339031 : SL(2, ZMod p) → L := fun γ => ∑ z, w034203 ^ e z * w809109 γ t z
  have w884428 : ∀ γ, w339031 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (w415921 _) (w135967 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, w376869, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have w710418 : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have w160491 : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let w229205 : L := ⟨φ x, w330347 x⟩
  let w289135 : L := ⟨φ j, w330347 j⟩
  have w361038 : 1 < v w289135 := (w107972 j w289135 rfl).1 w937357
  have w603990 : w289135 ≠ 0 := fun h => by rw [h, map_zero] at w361038; linarith
  have hvx : v w229205 < 1 := by
    by_cases hx0 : x = 0
    · have : w229205 = 0 := by ext; simp [w229205, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (w107972 x⁻¹ w229205⁻¹ (by simp [w229205])).1 hinv
      have w908370 : w229205 ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos w908370)).mp h1
  let w041028 : L := w229205 / w289135 ^ (p - 1)
  have hvs : v w041028 < 1 := by
    have h1 : 1 ≤ v w289135 ^ (p - 1) := one_le_pow₀ w361038.le
    calc v w041028 = v w229205 / v w289135 ^ (p - 1) := by simp [w041028, map_div₀, map_pow]
      _ ≤ v w229205 := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have w785660 : w041028 ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have w072887 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [w037827 12, B.zero_mem])
      (by split_ifs; exacts [w037827 12, B.zero_mem])
  have w079771 : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have w373821 : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ w754179
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have w022294 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have w713276 := w079771 γ
    obtain ⟨h1, h2⟩ := w653195 (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (w713276 a ha)
      (w713276 b hb) (w022294 a c haJ) (w022294 b (-c) w841186)
    rcases h2 w754179 with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let w128942 : SL(2, ZMod p) → Fin 2 → L := fun γ => ![w339031 γ ^ (12 * p), constL γ - w041028]
  have w293223 : ∀ γ i, v (w128942 γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (w884428 γ) _
    · exact B.sub_mem (w072887 γ) w785660
  have w197941 : ∀ γ, ∃ i, v (w128942 γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (w339031 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - w041028) = 1
      have w660710 : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [w373821 γ (not_not.mp hg), w073555 v w573381 (by rw [w660710]; exact hvs), w660710]
  have w132578 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ w883983
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := w328260 L v SL(2, ZMod p) (Fin 2) w128942 M w034203 w573381 w115284 w230514 w132578 w293223 w197941
  let w884424 : L := w034203 ^ f2 1 * (w034203 ^ f2 0)⁻¹
  have w453513 : w884424 ∈ B := B.mul_mem (w415921 _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, w271428, one_pow, inv_one])
  have w605702 : ∀ γ, v (w339031 γ ^ (12 * p) + w884424 * (constL γ - w041028)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : w339031 γ ^ (12 * p) + w884424 * (constL γ - w041028) =
        (w034203 ^ f2 0)⁻¹ * (w034203 ^ f2 0 * w128942 γ 0 + w034203 ^ f2 1 * w128942 γ 1) := by
      simp only [w128942, w884424, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, w271428, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, w849359 ρ (h * red γ) (w349535 κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * w040329 (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have w267011 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, w349535 κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        w849359 ρ (red δ) (w349535 κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← w917472]
    simp only [hθ]
    rw [w804761]
    simp [red, map_mul, mul_assoc]
  have w719934 : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, w003952⟩ := w819823 p (k : ℤ) f c' hp1.le hsum w267011 w719934
  obtain ⟨w160708, w146807, w920040, w641350, w800481⟩ := w044080 p (by omega)
  obtain ⟨P, w176595, w081837, w685455, w972731⟩ := w817484 w819823 p r (3 * m') hp1.le
  obtain ⟨Q, w811617, w327008, w861506, w775879⟩ :=
    w817484 w819823 p r (3 * (p - 1) + 3 * m') hp1.le
  have w996894 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have w541321 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have w629249 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases w996894 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have w052109 : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases w996894 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have w325611 : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [w629249]; push_cast; ring
  have w447747 : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [w052109]; push_cast; ring
  set lam : ℂ := (w884424 : ℂ) with w821520
  set w782478 : ℂ := (w041028 : ℂ) with w521845
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast w541321.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast w325611.symm (P.mul (w160708 a + w160708 b)) +
      (-(lam * w782478)) • ModularForm.mcast w447747.symm Q
  have w307373 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(w160708 a) + ⇑(w160708 b))) +
      (-(lam * w782478)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have w371911 : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(w160708 (a ᵥ* (red γ).1)) + ⇑(w160708 (b ᵥ* (red γ).1)))) +
        (-(lam * w782478)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [w541321]
      exact w639555 _ _ _ _
    have h2 : (⇑P * (⇑(w160708 a) + ⇑(w160708 b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(w160708 (a ᵥ* (red γ).1)) + ⇑(w160708 (b ᵥ* (red γ).1))) := by
      rw [w325611, ModularForm.mul_slash_SL2, SlashAction.add_slash, w920040 a γ ha, w920040 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [w447747]
    rw [w307373, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(w160708 u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (w160708 u) (by exact_mod_cast hp0) (by simp)
  have w810897 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * w176595) *
          (qExpansion p ⇑(w160708 (a ᵥ* (red γ).1)) + qExpansion p ⇑(w160708 (b ᵥ* (red γ).1)))) +
        (-(lam * w782478)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * w811617) := by
    intro γ
    obtain ⟨w292498, w305340⟩ := w003952 γ
    obtain ⟨hPa, w158248⟩ := w972731 γ
    obtain ⟨hQa, hQq⟩ := w775879 γ
    have w462571 := w600594 p _ w292498 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at w462571
    have w686179 := w005145 (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have w647901 := w353785 hPa w686179
    rw [w371911, qExpansion_add (w005145 w462571.1
        (w565486 _ w647901)) (w565486 _ hQa),
      qExpansion_add w462571.1 (w565486 _ w647901), qExpansion_smul w647901,
      qExpansion_smul hQa, qExpansion_mul hPa w686179, qExpansion_add (hper _) (hper _), w462571.2, w305340,
      w158248, hQq]
  let R : Subring ℂ := B.map L.subtype
  have w333706 : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (v467320 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have w007513 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (v467320 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have w011777 : ∀ γ m, c' γ m = ((∑ z, w034203 ^ e z * w809109 (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', w916902]
    rfl
  have w601939 : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [w011777]
    exact w333706 _ (B.sum_mem fun z _ => B.mul_mem (w415921 _) (w135967 _ _ _))
  have w627135 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(w160708 u)).coeff i ∈ R := by
    intro u i hu
    have h := w333706 (((p : L) ^ 12)⁻¹ * ⟨_, w515327 ⟨_, w641350 u i hu⟩⟩)
      (B.mul_mem (w037827 12) (w485603 ⟨_, w641350 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have w885669 : lam ∈ R := w333706 _ w453513
  have w048101 : w782478 ∈ R := w333706 _ w785660
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [w810897 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((v467320 R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact w601939 γ m) _)
      (Subring.mul_mem _ (hSC _ w885669) (Subring.mul_mem _ (w007513 _) (Subring.add_mem _
        ((v467320 R _).mpr fun m => w627135 _ m (w079771 _ a ha))
        ((v467320 R _).mpr fun m => w627135 _ m (w079771 _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem w885669 w048101))) (w007513 _)
  have w639332 : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, w219420⟩ := Subring.mem_map.mp ((v467320 R _).mp (hmem γ) i)
    exact ⟨u, w219420.symm, hu⟩
  have w935742 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [w710418, hrq]; ring
  have w086926 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((w339031 (red γ) ^ (12 * p) + w884424 * (constL (red γ) - w041028) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨w911673, w800715⟩ := w841844 (c' γ) t (12 * p) (w935742 γ)
    rw [hidx] at w911673 w800715
    have w510442 : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(w160708 (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(w160708 (b ᵥ* (red γ).1))).coeff 0 := by
      rw [w800481 _ (w079771 _ a ha), w800481 _ (w079771 _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have w625909 : w176595.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, w685455]
    have w720049 : w811617.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, w861506]
    have w329734 : c' γ t = ((w339031 (red γ) : L) : ℂ) := w011777 γ t
    rw [w810897 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, w911673,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, w527871, PowerSeries.coeff_map, map_add, w625909, w720049, ← w510442,
        w329734]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [w821520, w521845]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, w800715 i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have w151679 : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, w605702 (red γ), (w086926 γ).1, (w086926 γ).2⟩
  have hθ : w349535 κ s τ =
      (fun y : Fin 3 → ZMod p => w453003 κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun w579418 z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, w849359 ρ (h * red 1) (w349535 κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, w917472]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have w591876 : φ j ≠ 0 := fun h => w603990 (by ext; simp [w289135, h])
  have w036682 : w782478 * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : w782478 = φ x / φ j ^ (p - 1) := by simp [w782478, w041028, w229205, w289135]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have w627554 : Φ τ = 0 := by
    have h := congrFun w307373 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, w081837, w327008, w146807 a τ ha, w146807 b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * w036682 +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have w047986 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at w047986
    exact (inv_ne_zero hΔ) w047986.symm
  have hjc : (w289135 : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [w047986, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [w047986, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ w289135 1 hp1.le w573381 hμ0 hjc hDL w639332).2
    (by rw [AbsoluteValue.map_one]; exact w361038) w151679 w627554

end w387988
