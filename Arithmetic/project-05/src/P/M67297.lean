module
public import P.M61311

public section

noncomputable section

namespace w387988

open Polynomial Finset

open scoped Classical

variable {n : ℕ}

private theorem w202258 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

private theorem w758101 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

private theorem w544174 (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem w351443 {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem w376017 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem w813571 (G : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∃ (A : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ X : ℝ, M ≤ X → ∀ y : Fin n → ℤ, (∀ i, |(y i : ℝ)| ≤ X) →
      ∀ j, |(MvPolynomial.eval y (G.coeff j) : ℝ)| ≤ X ^ A := by
  have hS : ∀ j, 0 ≤ ∑ m ∈ (G.coeff j).support, |((G.coeff j).coeff m : ℝ)| :=
    fun j => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ j ∈ range (G.natDegree + 1), (G.coeff j).totalDegree) + 1,
    1 + ∑ j ∈ range (G.natDegree + 1), ∑ m ∈ (G.coeff j).support, |((G.coeff j).coeff m : ℝ)|,
    le_add_of_nonneg_right (sum_nonneg fun j _ => hS j), fun X hX y hy j => ?_⟩
  have hX1 : 1 ≤ X := (le_add_of_nonneg_right (sum_nonneg fun j _ => hS j)).trans hX
  by_cases hj : j ≤ G.natDegree
  · have w693883 : j ∈ range (G.natDegree + 1) := mem_range.2 (Nat.lt_succ_of_le hj)
    rw [pow_succ']
    refine (w376017 _ _ hX1 hy).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact ((single_le_sum (fun j _ => hS j) w693883).trans (le_add_of_nonneg_left zero_le_one)).trans
        hX
    · exact pow_le_pow_right₀ hX1 (single_le_sum (f := fun j => (G.coeff j).totalDegree)
      (fun j _ => Nat.zero_le _) w693883)
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero, Int.cast_zero, abs_zero]
    positivity

theorem w816371 : w513999 := by
  intro w745520 w254330 w321015 w143018 n w213212 F hF η hη δ hδ
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim⟩ := w321015 n F hF
  obtain ⟨U, V, D, -, hUV, hDF⟩ := w143018 n F₁ hF₁ hprim
  have w804162 : 0 < δ / 4 := by positivity
  obtain ⟨z₁, X₁, h₁⟩ := w213212 c hc η hη (δ / 4) w804162
  obtain ⟨C₂, h₂⟩ := w745520 (n + 1) 2 _ hcF η hη
  obtain ⟨C₃, h₃⟩ := w745520 (n + 1) 2 _ hDF η hη
  obtain ⟨A, M, hM, hcoeff⟩ := w813571 (MvPolynomial.finSuccEquiv ℤ n F₁)
  obtain ⟨z₀, h₀⟩ := w254330 (MvPolynomial.finSuccEquiv ℤ n F₁).natDegree A (η / 2) (δ / 4)
    (by positivity) w804162
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = max (max z₁ z₀) (⌈4 * (|C₂| + |C₃|) / δ⌉₊ + 1) := ⟨_, rfl⟩
  have hz₁ : z₁ ≤ z := hz ▸ le_max_of_le_left (le_max_left _ _)
  have hz₀ : z₀ ≤ z := hz ▸ le_max_of_le_left (le_max_right _ _)
  have w922698 : 1 ≤ z := hz ▸ le_max_of_le_right (Nat.le_add_left _ _)
  have hzC : 4 * (|C₂| + |C₃|) / δ ≤ z := by
    have : ⌈4 * (|C₂| + |C₃|) / δ⌉₊ ≤ z := hz ▸ le_max_of_le_right (Nat.le_succ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hzpos : (0 : ℝ) < z := by exact_mod_cast w922698
  have w188328 : 4 * (|C₂| + |C₃|) ≤ z * δ := (div_le_iff₀ hδ).1 hzC
  have hC₂ : C₂ / z ≤ δ / 4 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    nlinarith [le_abs_self C₂, abs_nonneg C₃]
  have w512983 : C₃ / z ≤ δ / 4 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    nlinarith [le_abs_self C₃, abs_nonneg C₂]
  obtain ⟨X₂, h₂'⟩ := h₂ z w922698
  obtain ⟨X₃, h₃'⟩ := h₃ z w922698
  obtain ⟨X₀, h₀'⟩ := h₀ z hz₀
  refine ⟨z, max (max X₁ X₂) (max (max X₃ X₀) (max M 2)), fun X hX a b hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hX
  obtain ⟨⟨hX₁, hX₂⟩, ⟨hX₃, w640087⟩, w540962, hX2⟩ := hX
  have hBc : (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
    exact_mod_cast w202258 a b
  have hBt : w915541 X η (Fin.tail a) (Fin.tail b) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤ δ / 4 * #(Icc a b) := by
    have h := h₁ X hX₁ _ _ hBt
    have hmono : #{y ∈ Icc (Fin.tail a) (Fin.tail b) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤ w384475 c z₁ (Fin.tail a) (Fin.tail b) := by
      unfold w384475
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, w042980, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (w544174 a b (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (a 0) (b 0)) * (δ / 4 * #(Icc (Fin.tail a) (Fin.tail b))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = δ / 4 * #(Icc a b) := by rw [hBc]; ring
  have w706694 : ∀ y ∈ Icc (Fin.tail a) (Fin.tail b), (#{t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
      z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        δ / 4 * #(Icc (a 0) (b 0)) := by
    intro y hy
    rw [mem_Icc] at hy
    have w793224 : ∀ i, |(y i : ℝ)| ≤ X + 1 := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (a i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ b i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have w900666 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have w029106 : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at w900666
      exact hlc w900666.symm
    have w759487 : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have w000881 : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, w055743, hw0⟩ := hB 0
    have w081591 : (0 : ℝ) ≤ X ^ η := Real.rpow_nonneg (by linarith) _
    have hab : a 0 ≤ b 0 := by
      have : (0 : ℝ) ≤ ((b 0 - a 0 : ℤ) : ℝ) := w081591.trans hw0
      have : (0 : ℤ) ≤ b 0 - a 0 := by exact_mod_cast this
      omega
    obtain ⟨H, w736681⟩ : ∃ H : ℕ, #(Icc (a 0) (b 0)) = H := ⟨_, rfl⟩
    have hH : (H : ℤ) = b 0 - a 0 + 1 := by
      rw [← w736681, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have w091241 : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have w581741 : Icc (a 0) (b 0) = Ioc (a 0 - 1) (a 0 - 1 + H) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have w462571 : (X + 1) ^ (η / 2) ≤ (H : ℝ) := by
      calc (X + 1) ^ (η / 2) ≤ (X ^ 2) ^ (η / 2) :=
            Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
        _ = X ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            push_cast
            ring
        _ ≤ ((b 0 - a 0 : ℤ) : ℝ) := hw0
        _ ≤ H := by
            rw [w091241]
            push_cast
            linarith
    have key := h₀' (X + 1) (by linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (a 0 - 1) H w029106 natDegree_map_le
      (fun i => by
        rw [Polynomial.coeff_map, Real.rpow_natCast]
        exact hcoeff (X + 1) (by linarith) y w793224 i)
      w759487 (by push_cast; linarith) (by rw [w091241]; push_cast; linarith) w462571
    rw [w736681]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [w581741]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, w042980, hnd, hd⟩
      refine ⟨ht, p, hp, w042980, by rwa [w900666], ?_⟩
      rwa [w000881])
  have w501735 : (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        δ / 4 * #(Icc a b) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (w758101 a b (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), δ / 4 * (#(Icc (a 0) (b 0)) : ℝ) := by
          push_cast
          exact sum_le_sum w706694
      _ = δ / 4 * #(Icc a b) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := w351443 (Icc a b)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, w042980, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have w288570 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases w675870 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, w042980, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using w675870
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, w042980, hp'.pow_dvd_of_dvd_mul_right 2 w675870 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases w105227 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, w042980, ?_⟩)
          intro i
          fin_cases i
          · show (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [w288570]
            exact w105227
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, w042980, w105227, ?_⟩
          rwa [Fin.cons_self_tail])
  have hS₂ := h₂' X hX₂ a b hB
  have w716014 := h₃' X hX₃ a b hB
  unfold w505408 at hS₂ w716014
  unfold w384475
  have hB0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  have w287894 := mul_le_mul_of_nonneg_right hC₂ hB0
  have w298661 := mul_le_mul_of_nonneg_right w512983 hB0
  have w348997 := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at w348997
  linarith

end w387988
