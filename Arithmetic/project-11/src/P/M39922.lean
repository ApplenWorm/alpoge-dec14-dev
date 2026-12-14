import P.M04338
import P.M92024
import P.M28046
import P.M14147

noncomputable section
namespace w403962.w820376.w057328
open w439130 w357961 w357961.w560388.w846893 MvPolynomial

private theorem w508681 : w759676.w025335 := w785832.w564485

private theorem w519412 (w564485 : w759676.w025335) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (w640775 : w759676.w128597 p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (w887369 : w487073.v801307.w138391 p K n den num e u τ γ κ k) :
    w487073.v801307.w363468 p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, w767044, hhom, hY⟩ := w887369
  obtain ⟨w017867, -, -, w345046, -⟩ := w564485 p K n
  obtain ⟨T, w458332, w857782, w966369, w090281⟩ := w017867 α β den num N 1 hn one_pos hden hnum w640775
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := w759676.w128597 p K n (β := β) den with w134855
  set H : w759676.w330045 K n (α ⊕ β) := w199037 p _ K (rename
      (fun s => Sum.inl (e s)) h) with w736681
  set w698452 : w759676.w330045 K n (α ⊕ β) := w759676.w072006 p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have w313712 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := w487073.v801307.w974630 hn hden
  have hH : H ∈ w271546 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := w952297 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact w606670.2 fun c hc => le_of_eq (w423200.1 h1 c hc)
  have w085077 : w698452 ∈ w271546 p
      (fun _ : α ⊕ β => n) K 1 1 := w487073.v801307.w465393 hn (Sum.inl u : α ⊕ β)
  have w848627 : ∀ x : w759676.w330045 K n α, x ∈ w271546 p _ K 1 (a * k) →
      w759676.v576004 p K n Sum.inl x ∈ w271546 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (w345046 Sum.inl Sum.inl_injective).1 1 _ x hx
  have w630199 : ∀ x : w759676.w330045 K n (α ⊕ β), x ∈ w271546 p _ K 1 (a * k) → T x ∈ w271546 p _ K 1
      k' := fun x hx =>
    w487073.v801307.w282860 (w966369 1 1 _ x zero_le_one w313712 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (w759676.w330045 K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have w163184 : ∀ c : ℕ, w759676.w457808 p K n ((1 : ℕ) : ℝ) c (w759676.w008463 p K n
      den num) =
      w783971 p K n c (w759676.w008463 p K n den num) :=
    fun c => by simp only [w759676.w457808, w783971, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, w767044, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w630199 _ (w487073.v801307.w300165 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w966369 τ t₀ _ _ ht₀ hτ (w487073.v801307.w300165 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - w698452 ^ a * B) ∈
          w783971 p K n k' (w759676.w008463 p K n den num) * w271546 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), w630199 _ (w487073.v801307.w300165 _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have w307406 := w487073.v801307.w108034 (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) w698452
        fun j => (hPR (f j)).2.2.2.2
      have w795580 : ∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j) ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (w487073.v801307.w282860 (w487073.v801307.w300165 _
            fun j => (hPR (f j)).2.1) ?_)
          (w487073.v801307.w282860 (w294710 (w539713 w085077 a)
              (w487073.v801307.w300165 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := w090281 b _ hb1 w795580 w307406
      rw [w163184] at hT
      have w146135 : T (∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, w487073.v801307.w687279, ← map_pow, w458332]
      rw [w146135] at hT
      have hmul := w487073.v801307.w413573 hT (w539713 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine w487073.v801307.w446490 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - w698452 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - w698452 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - w698452 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - w698452 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - w698452 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : w759676.w330045 K n (α ⊕ β) := ∑ i, w759676.v576004 p K n Sum.inl (A i) * P i
      with w850221
    have w817816 : Y ^ a = ∑ f : Fin a → Fin m, w759676.v576004 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [w850221, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => w759676.v576004 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have w307406 : w759676.w938307 p K n den num ((D * H) ^ a - Y ^ a) :=
        w487073.v801307.w337314 a hY
    have w556062 : Y ∈ w271546 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => w294710
          ((w345046 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have w795580 : (D * H) ^ a - Y ^ a ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (w487073.v801307.w282860 (w539713 (w294710 hD hH) a) ?_)
          (w487073.v801307.w282860 (w539713 w556062 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := w090281 b _ hb1 w795580 w307406
    rw [w163184] at hT
    have w795290 : (D * H) ^ a = w759676.v576004 p K n Sum.inl
        (((w759676.w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * w199037 p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (w345046 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← w487073.v801307.w664838]
      rfl
    have w846245 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), w795290, w458332, w857782, ← w795290]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        w759676.v576004 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [w817816, map_sum]
      exact Finset.sum_congr rfl fun f _ => w458332 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * w759676.v576004 p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, w846245, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (w759676.v576004 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * w759676.v576004 p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        w783971 p K n k' (w759676.w008463 p K n den num) * w271546 p _ K 1 k' ≤
        (𝒳 ⊔ w783971 p K n k' (w759676.w008463 p K n den num)) * _) ?_
      refine w487073.v801307.w446490 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine w487073.v801307.w282860 (w294710 (w539713 hD _)
          (w848627 _ (w487073.v801307.w300165 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem w268599 {A : ℕ} {G G' : ℕ → ℕ} (hG : v155653 A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have w350180 : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have w759487 : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (w350180 y))))
  have w376869 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le w759487 8 x
  have w004267 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 w376869
  have w354342 : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) w354342
    _ ≤ G x := w350180 x
    _ ≤ G^[9] x := w004267
    _ ≤ G' x := hG.2 x

private theorem w704519 {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have w004267 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have w110434 : 1 ≤ S ^ 4 := by nlinarith
  rw [w004267]
  nlinarith

theorem w627152.w385462 : w426908 w003258.w338079 := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (w268599 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := w704519 hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum w640775 hτ w887369 =>
      w519412 w508681 N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        w640775 hτ w887369⟩
  refine le_trans ?_ (w268599 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with w677583
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have w790653 : N ≤ S := by omega
  have w302204 : k ≤ S := by omega
  have w739943 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := w704519 hS

end w403962.w820376.w057328
