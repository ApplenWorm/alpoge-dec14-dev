import P.M25719
import P.M85731
import P.M50092

noncomputable section

namespace w403962.w487073.v801307

open w357961 w357961.w560388.w846893 MvPolynomial
open w403962.w759676 (w330045 w938307 v576004 w128597 w072006 w092630
    w008463 w457808)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w282860 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : w330045 K n ι}
    (h : A ∈ w271546 p _ K ω x) (hxy : x ≤ y) : A ∈ w271546 p _ K ω y :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

theorem w300165 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → w330045 K n ι)
    (h : ∀ j, A j ∈ w271546 p _ K ω γ) : ∏ j, A j ∈ w271546 p _ K ω (a * γ) := by
  simpa using w403962.w846893.w923681 Finset.univ A (fun _ => γ) fun j _ => h j

theorem w413573 {ι : Type} {M : Submodule K (w330045 K n ι)} {c c' : ℝ}
    {x y : w330045 K n ι} (hx : x ∈ M * w271546 p _ K 1 c) (hy : y ∈ w271546 p _ K 1 c') :
    x * y ∈ M * w271546 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (w294710 hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem w446490 {ι κ : Type} (r : w300491 p κ (w330045 K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    w439130.w783971 p K n b r * w271546 p _ K 1 c ≤ w439130.w783971 p K n k r * w271546 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    w282860 h (by exact_mod_cast hb))) fun _ h => w282860 h hc

private def v412643 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : v973332 fun _ : ι => n := ⟨(l, j), h⟩

theorem w465393 {ι : Type} (hn : 0 < n) (l : ι) :
    w516845 p K n l ∈ w271546 p _ K 1 1 := by
  have hu : (w317477 p (fun _ : ι => n) K l).coeff 0 = (X (v412643 l 0 hn) : w330045 K n ι) :=
    dite_eq_left hn
  rw [w516845, hu, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [w269440, v412643, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem w686671 {α β : Type} (a : α) (j : ℕ) :
    v576004 p K n (Sum.inl : α → α ⊕ β) ((w317477 p (fun _ : α => n) K a).coeff j) =
      (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = X (v412643 a j h) := dite_eq_left h
    rw [e, v576004, ev, aeval_X]
    rfl
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem w108034 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → w330045 K n (α ⊕ β))
    (g : w330045 K n (α ⊕ β)) (h : ∀ j, w938307 p K n den num (P j - g * R j)) :
    w938307 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem w337314 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : w330045 K n (α ⊕ β)} (a : ℕ)
    (h : w938307 p K n den num (Y - Z)) :
    w938307 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem w687279 {α β : Type} (u : α) :
    w072006 p K n (β := β) u = v576004 p K n Sum.inl (w516845 p K n u) := by
  rw [w516845, map_pow, w686671]
  rfl

theorem w664838 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    w128597 p K n (β := β) den =
      v576004 p K n Sum.inl ((w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, w128597]
  congr 1
  have w428092 : (WittVector.map (v576004 p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (w092630 p K (w317477 p (fun _ : α => n) K)) =
        w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (w686671 a j)
  rw [← w428092, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem w974630 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    w128597 p K n (β := β) den ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : w128597 p K n (β := β) den = ((w243271 p n (w330045 K n (α ⊕ β))).comp
      (w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, w092630, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((w243271 p n (w330045 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (w330045 K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (w330045 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, w519453, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w282860
    (w403962.w846893.w923681 _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => w539713 (w465393 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem w108998 (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → w128597 p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → w138391 p K n den num e u τ γ κ k →
      w363468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum w640775 hτ w887369
  classical
  obtain ⟨m, P, R, A, h, hPR, w767044, hhom, hY⟩ := w887369
  obtain ⟨w017867, -, -, w345046, -⟩ := w508681 p K n
  obtain ⟨T, w458332, w857782, w966369, w090281⟩ := w017867 α β den num N 1 hn one_pos hden hnum w640775
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := w128597 p K n (β := β) den
  set H : w330045 K n (α ⊕ β) := w199037 p _ K (rename (fun s => Sum.inl (e s)) h)
  set w698452 : w330045 K n (α ⊕ β) := w072006 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have w313712 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := w974630 hn hden
  have hH : H ∈ w271546 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := w952297 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact w606670.2 fun c hc => le_of_eq (w423200.1 h1 c hc)
  have w085077 : w698452 ∈ w271546 p (fun _ : α ⊕ β => n) K 1 1 := w465393 hn (Sum.inl u : α ⊕ β)
  have w275348 : ∀ (c : ℝ) (x : w330045 K n α), x ∈ w271546 p _ K 1 c →
      v576004 p K n Sum.inl x ∈ w271546 p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (w345046 Sum.inl Sum.inl_injective).1 1 c x hx
  have w630199 : ∀ x : w330045 K n (α ⊕ β), x ∈ w271546 p _ K 1 (a * k) → T x ∈ w271546 p _ K 1 k' := by
    refine fun x hx => w282860 (w966369 1 1 _ x zero_le_one w313712 hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have w163184 : ∀ c : ℕ, w457808 p K n ((1 : ℕ) : ℝ) c (w008463 p K n den num) =
      w439130.w783971 p K n c (w008463 p K n den num) :=
    fun c => by simp only [w457808, w439130.w783971, Nat.cast_one]
  let 𝒳 : Submodule K (w330045 K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, w767044, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w630199 _ (w300165 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w966369 τ t₀ _ _ ht₀ hτ (w300165 _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - w698452 ^ a * B) ∈
          w439130.w783971 p K n k' (w008463 p K n den num) * w271546 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), w630199 _ (w300165 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have w307406 := w108034 (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) w698452 fun j => (hPR (f j)).2.2.2.2
      have w795580 : ∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j) ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (w282860 (w300165 _ fun j => (hPR (f j)).2.1) ?_)
          (w282860 (w294710 (w539713 w085077 a)
            (w300165 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := w090281 b _ hb1 w795580 w307406
      have w146135 : T (∏ j, P (f j) - w698452 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - w698452 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, w687279, ← map_pow, w458332]
      rw [w163184, w146135] at hT
      have hmul := w413573 hT (w539713 hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine w446490 _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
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
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : w330045 K n (α ⊕ β) := ∑ i, v576004 p K n Sum.inl (A i) * P i with w850221
    have w817816 : Y ^ a =
        ∑ f : Fin a → Fin m, v576004 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [w850221, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => v576004 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have w307406 : w938307 p K n den num ((D * H) ^ a - Y ^ a) := w337314 a hY
    have w556062 : Y ∈ w271546 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => w294710 (w275348 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have w795580 : (D * H) ^ a - Y ^ a ∈ w271546 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (w282860 (w539713 (w294710 hD hH) a) ?_)
        (w282860 (w539713 w556062 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := w090281 b _ hb1 w795580 w307406
    rw [w163184] at hT
    have w795290 : (D * H) ^ a = v576004 p K n Sum.inl
        (((w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          w199037 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (w345046 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← w664838]
      rfl
    have w846245 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), w795290, w458332, w857782, ← w795290]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, v576004 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [w817816, map_sum]
      exact Finset.sum_congr rfl fun f _ => w458332 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (v576004 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, w846245, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        w439130.w783971 p K n k' (w008463 p K n den num) * w271546 p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine w446490 _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine w282860 (w294710 (w539713 hD _)
        (w275348 _ _ (w300165 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end w403962.w487073.v801307
