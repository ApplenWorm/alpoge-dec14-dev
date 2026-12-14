module

public import P.M60486
public import P.M69735

@[expose] public section

open Finset

namespace w357961

namespace w080086.w851393

section w626514
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem w661626 (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem w289726 (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have w735262 : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← w661626, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [w735262]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end w626514

theorem w277124 (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev v968609 (g k j : ℕ) := Fin j → w379801 g → Fin k → Fin 3

abbrev v010796 (g k j : ℕ) := Fin j × w379801 g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem v598649 : Fintype.card (v010796 g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : v968609 g k j ≃ (v010796 g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def v952775 (ω : v968609 g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem w488365 (ω : v968609 g k j) (c : Fin 3) : v952775 ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [v952775, card_filter, Fintype.sum_prod_type]
  rfl

def w852761 (ω : v968609 g k j) (i : Fin j) : w624524 g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem w262123 (ω : v968609 g k j) (A A' : ℕ) :
    w852761 ω ∈ w403448 g k j A A' ↔ v952775 ω 2 < A ∧ v952775 ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [w403448, w852761, w488365, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ)

def v080867 (ω : v968609 g k j) (x : v879065 g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, v923275 (fun s => v333374 L (ω i s)) fun e => x e i

theorem w141760 (h : L 0 + L 1 + L 2 = w412903 Q) (x : v879065 g → Fin j → Fin k → Q) :
    w857491 j (v094498 g (Fin k → Q)) x = ∑ ω : v968609 g k j, v080867 L ω x := by
  rw [← w657237, w996142 L h, w542284]
  simp only [w857491, Finset.sum_apply, Fintype.prod_sum, v080867]

theorem w300903 (τ : w624524 g k) : v108763 L τ = ∑ w : w379801 g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then v923275 fun s => v333374 L (w s) else 0 := by
  simp only [v108763, w982233]
  rw [w542284]
  refine sum_congr rfl fun w _ => ?_
  rw [w054119]

theorem w560815 (τ : Fin j → w624524 g k) (x : v879065 g → Fin j → Fin k → Q) :
    w127807 (X := fun _ _ => Fin k → Q) (fun i => v108763 L (τ i)) x =
      ∑ ω : v968609 g k j, if w852761 ω = τ then v080867 L ω x else 0 := by
  simp only [w127807, w300903, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, v080867]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, w852761, Fin.ext_iff]

theorem w971891 (A A' : ℕ) (x : v879065 g → Fin j → Fin k → Q) :
    ∑ τ ∈ w403448 g k j A A', w127807 (X := fun _ _ => Fin k → Q) (fun i => v108763 L (τ i)) x =
      ∑ ω : v968609 g k j, if v952775 ω 2 < A ∧ v952775 ω 1 < A' then v080867 L ω x else 0 := by
  simp only [w560815]
  rw [sum_comm]
  simp only [sum_ite_eq, w262123]

theorem w164313 (ω : v968609 g k j) (x : v879065 g → Fin j → Fin k → Q) :
    v080867 L ω x = ∑ E : Fin j → w552288 g → Fin k → Q, if ∀ i p, E i (v614483 p) = x p i then
      ∏ p : v010796 g k j, L (flat ω p) (fun l => E p.1 (w544040 p.2.1 l) p.2.2) else 0 := by
  simp only [v080867, v923275, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, v333374]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem w663541 (h : v265048 L e b) (A : ℕ) (x : v879065 g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : v968609 g k j, (if A ≤ v952775 ω 2 then v080867 L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [w412903]
    split_ifs <;> simp
  suffices H : ∑ ω : v968609 g k j, (if A ≤ v952775 ω 2 then v080867 L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : v968609 g k j, (if A ≤ v952775 ω 2 then v080867 L ω x else 0) =
      ∑ E : Fin j → w552288 g → Fin k → Q, if ∀ i p, E i (v614483 p) = x p i then
        ∑ w : v010796 g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : v010796 g k j, L (w p) (fun l => E p.1 (w544040 p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [w164313, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [v952775, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact w289726 (fun (p : v010796 g k j) c => L c fun l => E p.1 (w544040 p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem v265048.v479103 (h : v265048 L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem w731991 (h : v265048 L e b) {A' : ℕ} {ω : v968609 g k j} (hω : A' ≤ v952775 ω 1)
    (x : v879065 g → Fin j → Fin k → Q) : |(v080867 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := v265048.v479103 h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(v080867 L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(v333374 L (ω i s) z : ℝ)| := by
        rw [v080867, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => w807493 _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [w244625, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← v598649, ← card_compl]
        congr 3
        ext p
        simp

theorem w005764 (h : v265048 L e b) (A A' : ℕ) (x : v879065 g → Fin j → Fin k → Q) :
    |((∑ ω : v968609 g k j, if v952775 ω 2 < A ∧ A' ≤ v952775 ω 1 then v080867 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := v265048.v479103 h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (v968609 g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, v598649]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact w731991 h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem v891008 (h : v265048 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (v879065 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * w857491 j (v094498 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ w403448 g k j A A', (w127807 (X := fun _ _ => Fin k → Q) (fun i => v108763 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, w846707, w038255, hθ⟩ := w277124 θ A
  choose n hn using fun x : v879065 g → Fin j → Fin k → Q => w663541 h A x
  have hu : ∀ x : v879065 g → Fin j → Fin k → Q, ∃ u : ℤ, w857491 j (v094498 g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [w268910]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have w551031 := w005764 h A A' x
  rw [← Rat.cast_sum, w971891]
  set w374330 := ∑ ω : v968609 g k j, if v952775 ω 2 < A ∧ v952775 ω 1 < A' then v080867 L ω x else 0 with hkp
  set w726233 := ∑ ω : v968609 g k j, if v952775 ω 2 < A ∧ A' ≤ v952775 ω 1 then v080867 L ω x else 0 with hdr
  have w264725 : (u x : ℚ) = 2 ^ A * n x + w374330 + w726233 := by
    rw [← hu, w141760 L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ v952775 ω 2 <;> by_cases h1 : A' ≤ v952775 ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have w896373 : (w374330 : ℝ) = u x - 2 ^ A * n x - w726233 := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + w374330 + w726233 : ℚ) : ℝ) := congrArg _ w264725
    push_cast at this
    linarith
  have w759487 : θ * ((w857491 j (v094498 g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (w374330 : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * w726233 := by
    rw [hu, w896373]
    push_cast
    field_simp
    ring
  rw [w759487]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg w846707]
    exact (mul_le_of_le_one_left (abs_nonneg _) w038255).trans w551031

end w080086.w851393

end w357961
