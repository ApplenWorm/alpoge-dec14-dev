module
public import P.M48614
public import P.M70218

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307

namespace w652234
open w439130.V.v801307.w338814

theorem v190449 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : x ≤ G x := by
  have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 x
  omega

theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (v190449 hG x).trans (ih _)

theorem w258557 {G G' : ℕ → ℕ} (hL : Lift G G') (x : ℕ) : x ≤ G x ∧ (G x + 2) ^ 6 ≤ G' x := by
  refine ⟨v190449 hL.1 x, ?_⟩
  set y := G x with hy
  have h4 : 4 ≤ y := by
    have h1 : 2 ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hL.1.2 x
    omega
  have w911673 : (y + 2) ^ 6 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w832365 : G^[99] x = G^[97] (G^[2] x) := by rw [← Function.iterate_add_apply]
  have h2 : G^[2] x = G y := rfl
  calc (y + 2) ^ 6 ≤ G y := w911673.trans (hL.1.2 y)
    _ ≤ G^[99] x := by rw [w832365, h2]; exact w016201 hL.1 _ _
    _ ≤ G' x := hL.2 x

theorem w378697 (w564485 : v483322) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ) (hb : b = a * (N + κ + 2 * k + 1) + 1) :
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α)
    (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    w445050 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → v861911 p K n den num e u τ γ κ k →
    w363468 p K n den num e u τ (a * γ + t₀ * ((n * N + N + 1) * 1 : ℕ)) a a κ (n * (b - 1) + n + a)
      (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum w640775 hτ w887369
  classical
  obtain ⟨m, P, R, A, h, hPR, w767044, hhom, hY⟩ := w887369
  obtain ⟨w017867, -, -, w345046, -⟩ := w564485 p K n
  obtain ⟨T, w458332, w857782, w966369, w090281⟩ := w017867 α β den num N 1 hn one_pos hden hnum w640775
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := w445050 p K n (β := β) den with w134855
  set H : w007973 K n (α ⊕ β) := w199037 p _ K (rename (fun s => Sum.inl (e s)) h) with w736681
  set w698452 : w007973 K n (α ⊕ β) := w397321 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have w313712 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := w974630 hn hden
  have hH : H ∈ w271546 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := w952297 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact w606670.2 fun c hc => le_of_eq (w423200.1 h1 c hc)
  have w085077 : w698452 ∈ w271546 p (fun _ : α ⊕ β => n) K 1 1 := w465393 hn (Sum.inl u : α ⊕ β)
  have w848627 : ∀ x : w007973 K n α, x ∈ w271546 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ w271546 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (w345046 Sum.inl Sum.inl_injective).1 1 _ x hx
  have w630199 : ∀ x : w007973 K n (α ⊕ β), x ∈ w271546 p _ K 1 (a * k) → T x ∈ w271546 p _ K 1 k' := fun x hx =>
    w282860 (w966369 1 1 _ x zero_le_one w313712 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (w007973 K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have w163184 : ∀ c : ℕ, w717044 p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = w783971 p K n c (rel p K n den num) :=
    fun c => by simp only [w717044, w783971, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, w767044, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w630199 _ (w300165 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w966369 τ t₀ _ _ ht₀ hτ (w300165 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - w698452 ^ a * B) ∈
          w783971 p K n k' (rel p K n den num) * w271546 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), w630199 _ (w300165 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have w307406 := w108034 (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) w698452
        fun j => (hPR (f j)).2.2.2.2
      have w795580 : ∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j) ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (w282860 (w300165 _ fun j => (hPR (f j)).2.1) ?_)
          (w282860 (w294710 (w539713 w085077 a) (w300165 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := w090281 b _ hb1 w795580 w307406
      rw [w163184] at hT
      have w146135 : T (∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, w687279, ← map_pow, w458332]
      rw [w146135] at hT
      have hmul := w413573 hT (w539713 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine w446490 _ (by rw [hk']; omega) ?_ hmul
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
          D ^ (n * (b - 1) + n + a) * (x - w698452 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - w698452 ^ a * B₂) := by ring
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
  · set Y : w007973 K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with w850221
    have w817816 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [w850221, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have w307406 : w138053 p K n den num ((D * H) ^ a - Y ^ a) := w337314 a hY
    have w556062 : Y ∈ w271546 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => w294710 ((w345046 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have w795580 : (D * H) ^ a - Y ^ a ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (w282860 (w539713 (w294710 hD hH) a) ?_) (w282860 (w539713 w556062 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := w090281 b _ hb1 w795580 w307406
    rw [w163184] at hT
    have w795290 : (D * H) ^ a = pull p K n Sum.inl
        (((w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * w199037 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (w345046 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← w664838]
      rfl
    have w846245 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), w795290, w458332, w857782, ← w795290]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [w817816, map_sum]
      exact Finset.sum_congr rfl fun f _ => w458332 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, w846245, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        w783971 p K n k' (rel p K n den num) * w271546 p _ K 1 k' ≤ (𝒳 ⊔ w783971 p K n k' (rel p K n den num)) * _) ?_
      refine w446490 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine w282860 (w294710 (w539713 hD _) (w848627 _ (w300165 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith


theorem w988879 {G G' : ℕ → ℕ} (hL : Lift G G') (n N : ℕ) : (n * N + N + 1) * 1 ≤ G' (n + N) := by
  obtain ⟨hx, w911673⟩ := w258557 hL (n + N)
  set y := G (n + N)
  calc (n * N + N + 1) * 1 ≤ (y * y + y + 1) * 1 := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = (y * y + y + 1) * 1 + (y ^ 6 + 12 * y ^ 5 + 60 * y ^ 4 + 160 * y ^ 3 + 239 * y ^ 2 + 191 * y + 63) := by ring
      omega
    _ ≤ _ := w911673

theorem w820749 {G G' : ℕ → ℕ} (hL : Lift G G') (n N k κ a : ℕ) :
    let b := a * (N + κ + 2 * k + 1) + 1
    n * (b - 1) + n + a + (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) ≤ G' (n + N + k + κ + a) := by
  intro b
  obtain ⟨hx, w911673⟩ := w258557 hL (n + N + k + κ + a)
  set y := G (n + N + k + κ + a)
  have hb : b - 1 = a * (N + κ + 2 * k + 1) := rfl
  rw [hb]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a + (a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) +
        (a + n) * N + a * k + (n * N + N + 1) * 1)
      ≤ y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 + y * y * (y * (y + y + 2 * y + 1) + 1) +
        (y + y) * y + y * y + (y * y + y + 1) * 1) := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 +
          y * y * (y * (y + y + 2 * y + 1) + 1) + (y + y) * y + y * y + (y * y + y + 1) * 1) +
          (y ^ 6 + 12 * y ^ 5 + 56 * y ^ 4 + 155 * y ^ 3 + 230 * y ^ 2 + 188 * y + 62) := by ring
      omega
    _ ≤ _ := w911673

end w652234

open w652234 in
theorem w799549 : w652234 := by
  intro w564485 G G' hL n N hn
  refine ⟨(n * N + N + 1) * 1, w988879 hL n N, fun k κ a => ?_⟩
  exact ⟨_, _, w820749 hL n N k κ a, w378697 w564485 N hn k κ a _ rfl⟩

end w439130.V.w618655.v477383
