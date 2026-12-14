module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w338814
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w282860 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω x) (hxy : x ≤ y) :
    A ∈ w271546 p _ K ω y := w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

theorem w923681 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → w007973 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ w271546 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ w271546 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w300165 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → w007973 K n ι)
    (h : ∀ j, A j ∈ w271546 p _ K ω γ) : ∏ j, A j ∈ w271546 p _ K ω (a * γ) := by
  have := w923681 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem w413573 {ι : Type} {M : Submodule K (w007973 K n ι)} {c c' : ℝ} {x y : w007973 K n ι}
    (hx : x ∈ M * w271546 p _ K 1 c) (hy : y ∈ w271546 p _ K 1 c') : x * y ∈ M * w271546 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (w294710 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem w446490 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    w783971 p K n b r * w271546 p _ K 1 c ≤ w783971 p K n k r * w271546 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => w282860 h (by exact_mod_cast hb)))
    fun _ h => w282860 h hc

def v412643 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : v973332 fun _ : ι => n := ⟨(l, j), h⟩

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : w007973 K n ι :=
  (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def w541857 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w851645 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w541857 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem w465393 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ w271546 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (w317477 p (fun _ : ι => n) K l).coeff 0 = (X (v412643 l 0 hn) : w007973 K n ι) := dif_pos hn
  rw [w516845, hu, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [w269440, v412643, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem w686671 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((w317477 p (fun _ : α => n) K a).coeff j) =
      (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = X (v412643 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem w108034 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → w007973 K n (α ⊕ β)) (g : w007973 K n (α ⊕ β))
    (h : ∀ j, w138053 p K n den num (P j - g * R j)) :
    w138053 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem w337314 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : w007973 K n (α ⊕ β)} (a : ℕ) (h : w138053 p K n den num (Y - Z)) :
    w138053 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem w687279 {α β : Type} (u : α) :
    w397321 p K n (β := β) u = pull p K n Sum.inl (w516845 p K n u) := by
  rw [w516845, map_pow, w686671]
  rfl

theorem w664838 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    w445050 p K n (β := β) den =
      pull p K n Sum.inl ((w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, w445050]
  congr 1
  have w428092 : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (w092630 p K (w317477 p (fun _ : α => n) K)) = w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact w686671 a j
  rw [← w428092, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem w974630 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : w445050 p K n (β := β) den ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : w445050 p K n (β := β) den =
      ((w541857 p n (w007973 K n (α ⊕ β))).comp (w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, w092630, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((w541857 p n (w007973 K n (α ⊕ β))).comp (WittVector.map (algebraMap K (w007973 K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (w007973 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, w851645, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w282860 (w923681 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => w539713 (w465393 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end w338814

open w338814 in
theorem w301973 : w266674 := by
  intro w564485 n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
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

end w439130.V.v801307
