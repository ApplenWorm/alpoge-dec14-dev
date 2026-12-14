module
public import P.M49717

@[expose] public section

namespace w387988.w703637

open Finset

variable {n : ℕ} {P : (Fin n → ℤ) → Prop} {Q : ℕ}

private lemma w764944
    (hP : ∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x)
    (i : Fin n) (k : ℤ) (x : Fin n → ℤ) : P (x + Pi.single i (k * Q)) ↔ P x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    have h : x + Pi.single i (((k : ℤ) + 1) * (Q : ℤ)) =
        x + Pi.single i ((k : ℤ) * Q) + Pi.single i Q := by
      rw [add_mul, one_mul, Pi.single_add, add_assoc]
    rw [h, hP, ih]
  | pred k ih =>
    have h : x + Pi.single i ((-k - 1) * (Q : ℤ)) + Pi.single i Q =
        x + Pi.single i (-k * (Q : ℤ)) := by
      rw [add_assoc, ← Pi.single_add]
      congr 2
      ring
    rw [← hP, h, ih]

private lemma w708691
    (hP : ∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x)
    (x v : Fin n → ℤ) : P (x + (Q : ℤ) • v) ↔ P x := by
  have key : ∀ (S : Finset (Fin n)) (y : Fin n → ℤ),
      P (y + ∑ i ∈ S, Pi.single i (v i * Q)) ↔ P y := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      intro y
      rw [sum_insert hj, ← add_assoc, add_right_comm, w764944 hP, ih]
  have w573381 : (Q : ℤ) • v = ∑ i, Pi.single i (v i * Q) := by
    conv_lhs => rw [← Finset.univ_sum_single ((Q : ℤ) • v)]
    refine sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [w573381, key]

private lemma w263448
    (hP : ∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x)
    (y : Fin n → ℤ) : P (fun i => y i % Q) ↔ P y := by
  have h : y = (fun i => y i % (Q : ℤ)) + (Q : ℤ) • fun i => y i / (Q : ℤ) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.emod_def]
    ring
  conv_rhs => rw [h]
  exact (w708691 hP _ _).symm

private lemma w226348 {s : Fin n → ℤ} :
    s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) ↔ ∀ i, 0 ≤ s i ∧ s i < Q := by
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨h0, h1⟩ i
    exact ⟨h0 i, by linarith [h1 i]⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => by linarith [(h i).2]⟩

private lemma w560117 [DecidablePred P] (hQ : 0 < Q)
    (hP : ∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) (x : Fin n → ℤ) :
    #{s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P (x + s)} =
      #{s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P s} := by
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have red : ∀ z : ℤ, 0 ≤ z % (Q : ℤ) ∧ z % (Q : ℤ) < Q := fun z =>
    ⟨Int.emod_nonneg _ hQ'.ne', Int.emod_lt_of_pos _ hQ'⟩
  refine card_nbij' (fun s i => (x i + s i) % (Q : ℤ)) (fun t i => (t i - x i) % (Q : ℤ))
    ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_coe, mem_filter, w226348] at hs ⊢
    refine ⟨fun i => red _, ?_⟩
    exact (w263448 hP (x + s)).2 hs.2
  · intro t ht
    simp only [mem_coe, mem_filter, w226348] at ht ⊢
    refine ⟨fun i => red _, ?_⟩
    have e : (fun i => (x + fun i => (t i - x i) % (Q : ℤ)) i % (Q : ℤ)) = t := by
      funext i
      have := (Int.mod_modEq (t i - x i) Q).add_left (x i)
      rw [add_sub_cancel] at this
      have h2 : (x i + (t i - x i) % (Q : ℤ)) % (Q : ℤ) = t i % (Q : ℤ) := this
      rw [Pi.add_apply, h2, Int.emod_eq_of_lt (ht.1 i).1 (ht.1 i).2]
    rw [← w263448 hP, e]
    exact ht.2
  · intro s hs
    simp only [mem_coe, mem_filter, w226348] at hs
    funext i
    have := (Int.mod_modEq (x i + s i) Q).sub_right (x i)
    rw [add_sub_cancel_left] at this
    have h2 : ((x i + s i) % (Q : ℤ) - x i) % (Q : ℤ) = s i % (Q : ℤ) := this
    show ((x i + s i) % (Q : ℤ) - x i) % (Q : ℤ) = s i
    rw [h2, Int.emod_eq_of_lt (hs.1 i).1 (hs.1 i).2]
  · intro t ht
    simp only [mem_coe, mem_filter, w226348] at ht
    funext i
    have := (Int.mod_modEq (t i - x i) Q).add_left (x i)
    rw [add_sub_cancel] at this
    have h2 : (x i + (t i - x i) % (Q : ℤ)) % (Q : ℤ) = t i % (Q : ℤ) := this
    show (x i + (t i - x i) % (Q : ℤ)) % (Q : ℤ) = t i
    rw [h2, Int.emod_eq_of_lt (ht.1 i).1 (ht.1 i).2]

private lemma w129994 [DecidablePred P] (hQ : 0 < Q)
    (hP : ∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x)
    (B : Finset (Fin n → ℤ)) :
    ∑ s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1), #{x ∈ B | P (x + s)} =
      #B * #{s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P s} := by
  set S := Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1)
  calc ∑ s ∈ S, #{x ∈ B | P (x + s)}
      = ∑ s ∈ S, ∑ x ∈ B, if P (x + s) then 1 else 0 := by simp only [card_filter]
    _ = ∑ x ∈ B, ∑ s ∈ S, if P (x + s) then 1 else 0 := sum_comm
    _ = ∑ x ∈ B, #{s ∈ S | P (x + s)} := by simp only [card_filter]
    _ = ∑ x ∈ B, #{s ∈ S | P s} := sum_congr rfl fun x _ => w560117 hQ hP x
    _ = #B * #{s ∈ S | P s} := by rw [sum_const, smul_eq_mul]

private lemma w135825 {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {A A' : Finset α} (h : #A = #A') :
    |(#{x ∈ A | p x} : ℝ) - #{x ∈ A' | p x}| ≤ #(A \ A') := by
  have h1 : #{x ∈ A | p x} ≤ #{x ∈ A' | p x} + #(A \ A') := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_sdiff] at hx ⊢
    by_cases hx' : x ∈ A' <;> tauto
  have h2 : #{x ∈ A' | p x} ≤ #{x ∈ A | p x} + #(A' \ A) := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_sdiff] at hx ⊢
    by_cases hx' : x ∈ A <;> tauto
  have h3 : #(A' \ A) = #(A \ A') := by
    have e1 := card_sdiff_add_card_inter A A'
    have e2 := card_sdiff_add_card_inter A' A
    rw [inter_comm] at e2
    omega
  rw [abs_sub_le_iff]
  constructor
  · have : (#{x ∈ A | p x} : ℝ) ≤ #{x ∈ A' | p x} + #(A \ A') := by exact_mod_cast h1
    linarith
  · have : (#{x ∈ A' | p x} : ℝ) ≤ #{x ∈ A | p x} + #(A \ A') := by
      rw [← h3]
      exact_mod_cast h2
    linarith

private lemma w002032 (a b : Fin n → ℤ) (i : Fin n) (t : ℤ) :
    #{x ∈ Icc a b | x i < a i + t} * #(Icc (a i) (b i)) ≤ t.toNat * #(Icc a b) := by
  classical
  set T : Fin n → Finset ℤ := fun j => Icc (a j) (b j)
  have hsub : {x ∈ Icc a b | x i < a i + t} ⊆
      Fintype.piFinset (Function.update T i (Ico (a i) (a i + t))) := by
    intro x hx
    simp only [mem_filter, Pi.Icc_eq, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, mem_Ico]
      exact ⟨(mem_Icc.1 (hx.1 j)).1, hx.2⟩
    · rw [Function.update_of_ne hj]
      exact hx.1 j
  have w728137 : ∀ X : Finset ℤ, ∏ j, #(Function.update T i X j) =
      #X * ∏ j ∈ univ.erase i, #(T j) := by
    intro X
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hB : #(Icc a b) = #(T i) * ∏ j ∈ univ.erase i, #(T j) := by
    rw [Pi.card_Icc, ← mul_prod_erase univ _ (mem_univ i)]
  calc #{x ∈ Icc a b | x i < a i + t} * #(Icc (a i) (b i))
      ≤ #(Fintype.piFinset (Function.update T i (Ico (a i) (a i + t)))) * #(T i) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = t.toNat * #(Icc a b) := by
        rw [Fintype.card_piFinset, w728137, hB, Int.card_Ico, add_sub_cancel_left]
        ring

private lemma w028039 (a b s : Fin n → ℤ) (hs : 0 ≤ s) :
    #(Icc a b \ (Icc a b).image (· + s)) ≤ ∑ i, #{x ∈ Icc a b | x i < a i + s i} := by
  classical
  refine (card_le_card fun x hx => ?_).trans card_biUnion_le
  simp only [mem_sdiff, mem_image, not_exists, not_and] at hx
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hx' := mem_Icc.1 hx.1
  refine hx.2 (x - s) ?_ (sub_add_cancel x s)
  rw [mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro i
    have := hcon i hx.1
    simp only [Pi.sub_apply]
    linarith
  · intro i
    have := hs i
    have := hx'.2 i
    simp only [Pi.sub_apply, Pi.zero_apply] at *
    linarith

private lemma w641830 [DecidablePred P] (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L)
    (hab : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) (s : Fin n → ℤ)
    (hs : s ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1)) :
    |(#{x ∈ Icc a b | P x} : ℝ) - #{x ∈ Icc a b | P (x + s)}| ≤ n * Q / L * #(Icc a b) := by
  classical
  have hs' := w226348.1 hs
  have himage : #{x ∈ Icc a b | P (x + s)} = #{y ∈ (Icc a b).image (· + s) | P y} := by
    rw [filter_image, card_image_of_injective _ (add_left_injective s)]
  have hcard : #(Icc a b) = #((Icc a b).image (· + s)) :=
    (card_image_of_injective _ (add_left_injective s)).symm
  rw [himage]
  refine (w135825 P hcard).trans ?_
  have w040236 : ∀ i, (#{x ∈ Icc a b | x i < a i + s i} : ℝ) ≤ Q / L * #(Icc a b) := by
    intro i
    have h1 := w002032 a b i (s i)
    have w910240 : (#(Icc (a i) (b i)) : ℝ) = ((b i - a i : ℤ) : ℝ) + 1 := by
      have hle : a i ≤ b i + 1 := by
        have : (0 : ℝ) < ((b i - a i : ℤ) : ℝ) := hL.trans_le (hab i)
        have : (0 : ℤ) < b i - a i := by exact_mod_cast this
        omega
      have := Int.card_Icc_of_le (a i) (b i) hle
      have : ((#(Icc (a i) (b i)) : ℤ) : ℝ) = ((b i + 1 - a i : ℤ) : ℝ) := by rw [this]
      push_cast at this ⊢
      linarith
    have w351318 : ((s i).toNat : ℝ) ≤ Q := by
      have : (s i).toNat ≤ Q := by
        have := (hs' i).2
        omega
      exact_mod_cast this
    have w860464 : (#{x ∈ Icc a b | x i < a i + s i} : ℝ) * #(Icc (a i) (b i)) ≤
        (s i).toNat * #(Icc a b) := by exact_mod_cast h1
    rw [w910240] at w860464
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    have hc : (0 : ℝ) ≤ #{x ∈ Icc a b | x i < a i + s i} := Nat.cast_nonneg _
    have hB : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
    nlinarith [hab i]
  calc (#(Icc a b \ (Icc a b).image (· + s)) : ℝ)
      ≤ ∑ i, (#{x ∈ Icc a b | x i < a i + s i} : ℝ) := by
        exact_mod_cast w028039 a b s (fun i => (hs' i).1)
    _ ≤ ∑ _i : Fin n, (Q : ℝ) / L * #(Icc a b) := sum_le_sum fun i _ => w040236 i
    _ = n * Q / L * #(Icc a b) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem w861326 : w911348 := by
  classical
  intro n P Q hQ hP a b L hL hab
  have w890153 := w129994 hQ hP (Icc a b)
  set S := Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1)
  set N : ℝ := ((#(Icc a b) : ℕ) : ℝ)
  set c : ℝ := ((#{x ∈ S | P x} : ℕ) : ℝ)
  set D : ℝ := n * Q / L * N
  have hS : (#S : ℝ) = (Q : ℝ) ^ n := by
    simp [S, Pi.card_Icc, Int.card_Icc]
  have w398051 : (0 : ℝ) < (Q : ℝ) ^ n := by positivity
  have hD : 0 ≤ D := by positivity
  have hsum : ∑ s ∈ S, ((#{x ∈ Icc a b | P x} : ℝ) - #{x ∈ Icc a b | P (x + s)}) =
      (Q : ℝ) ^ n * #{x ∈ Icc a b | P x} - N * c := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hS]
    congr 1
    rw [← Nat.cast_sum, w890153, Nat.cast_mul]
  have hbound : |(Q : ℝ) ^ n * #{x ∈ Icc a b | P x} - N * c| ≤ (Q : ℝ) ^ n * D := by
    rw [← hsum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun s hs => w641830 a b L hL hab s hs).trans ?_
    rw [sum_const, nsmul_eq_mul, hS]
  have key : |(#{x ∈ Icc a b | P x} : ℝ) - N * c / (Q : ℝ) ^ n| ≤ D := by
    have e : (#{x ∈ Icc a b | P x} : ℝ) - N * c / (Q : ℝ) ^ n =
        ((Q : ℝ) ^ n * #{x ∈ Icc a b | P x} - N * c) / (Q : ℝ) ^ n := by
      field_simp
    rw [e, abs_div, abs_of_pos w398051, div_le_iff₀ w398051]
    linarith [hbound]
  calc _ ≤ D := key
    _ ≤ 2 * n * Q / L * N := by
        have : 2 * (n : ℝ) * Q / L * N = 2 * D := by simp only [D]; ring
        rw [this]
        linarith

end w387988.w703637
