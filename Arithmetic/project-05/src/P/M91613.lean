module
public import P.M24853
public import P.M79188
public import P.M83490

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944
open NumberField MvPolynomial w439130.V w439130.V.w618655 w793169

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def w789654 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem w115820 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ w789654 w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ w789654 w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem w842301 (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, w055743, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' w055743).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem w044269 {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem w568280 {F : Type} [Field F] (z : v294081 K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [w557432 z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, v854966 z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, v939105 z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem w795537 {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ w789654 w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have w167360 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have w728137 : ∏ i, M i = w789654 w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, w789654]
  rw [map_prod, ← w728137, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (w167360 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem w961296 {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : v992012 g p) :
    w (aeval y p) ≤ w789654 w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine w306279.w266678 w _ _
    (pow_nonneg (zero_le_one.trans (w115820 _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    w306279.w439816 w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * w789654 w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (w795537 w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = w789654 w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem w371948 {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : v992012 g p) :
    v (aeval y p) ≤ 2 ^ g * w789654 v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ w789654 v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (w115820 _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * w789654 v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (w795537 v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * w789654 v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem w335174 {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    w787420 ω (v918387 s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else w185648 ξ b β l := by
  unfold w787420 v918387
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem w954403 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    w098999 ω lam ξ b β i t = 1 ∨ w098999 ω lam ξ b β i t = 0 ∨
      ∃ j l, w098999 ω lam ξ b β i t = w787420 ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [w098999])
  · exact Or.inr (Or.inl (by simp [w098999]))
  · exact Or.inr (Or.inl (by simp [w098999]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [w098999]⟩)

private theorem w727779 (z : v294081 K F) {b : Fin (r + 1)} (w207605 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    w185648 ξ b β l ∈ z.A ∧
      z.val (w185648 ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold w185648
  cases β l
  · exact ⟨w207605 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (w207605 l), by rw [cond_true, cond_true, v854966 z (one_mem _) (w207605 l), v511997]⟩

private theorem w058202 {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, w470579 g c (ω.c a b l))
    (z : v294081 K F) (w970366 : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (w207605 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, v992012 g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [w970366 j, w207605 i]
  obtain ⟨h1, h2⟩ := w568280 z _ hx p
  rw [← hpe, w044269]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem w772498 (Φ : ω.w126505 o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : v294081 K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : w111519 Φ lam q u₀ J) {b : Fin (r + 1)} (w529691 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (w324273 : ∀ i t, w098999 ω lam ξ b β i t ∈ z.A)
    (w817069 : ∀ τ : Fin Φ.n → Fin (r + 2), w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m))) *
      z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m))) := by
  have w728137 : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, w098999 ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, w098999 ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (w098999 ω lam ξ b β (J m) (τ m)) :=
    fun τ => w427006 z _ _ fun m _ => w324273 _ _
  rw [hq b β w529691 hβ, (v082918 z _ _ fun τ _ => mul_mem (w728137 τ).1 (w817069 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [v939105 z (w728137 τ).1 (w817069 τ), (w728137 τ).2]

private theorem w977540 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨w930615, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨w930615, ?_⟩
  rw [hf]
  refine w306279.w266678 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem w614010 (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, w470579 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : v294081 K F) (w970366 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (w892859 : ∀ l, ξ l ∈ z.A) (w207605 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : w111519 Φ (v918387 s) q u₀ J) (w004919 : q ∈ z.A)
    (w817069 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ w789654 w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (w185648 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have w884877 : w (z.val (ξ o)) = 1 := by rw [Φ.w821796.2.1, v511997, map_one]
  obtain ⟨b, hb, w946843⟩ := w842301 (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have w163283 : 1 ≤ w (z.val (ξ b)) := w884877.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at w163283; linarith
  have w529691 : ξ b ≠ 0 := fun h => hzb (by rw [h, v767216])
  have w877478 : ∀ l, ξ l / ξ b ∈ z.A := fun l => w207605 b l w529691
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [v834441 z (w892859 l) (w892859 b) (w877478 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, w499597⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [w499597]
    exact decide_eq_false fun h => h.1 hl
  have w984976 : ∀ l, w (z.val (w185648 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (w185648 ξ b β l)) = 1) := by
    intro l
    rw [(w727779 z w877478 β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [w499597]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [w499597]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := w789654 w.1 (fun j => z.val (algebraMap k K (c j)))
  have w563615 : 1 ≤ ν ^ g := one_le_pow₀ (w115820 _ _)
  have w365541 : ∀ j l, w787420 ω (v918387 s) ξ b β j l ∈ z.A ∧
      w (z.val (w787420 ω (v918387 s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, w239323, w403388⟩ := w058202 hc z w970366 w877478 (s j) l
    have w569935 : (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (w727779 z w877478 β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [v511997, map_one], (w984976 l).1]
    rw [w335174]
    refine ⟨mul_mem w239323 w569935, ?_⟩
    rw [v939105 z w239323 w569935, map_mul, w403388]
    have hP := w961296 w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans w563615)
      _ = ν ^ g := mul_one _
  have w908846 : ∀ i t, w098999 ω (v918387 s) ξ b β i t ∈ z.A ∧
      w (z.val (w098999 ω (v918387 s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases w954403 (ξ := ξ) (v918387 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [v511997, map_one]; exact w563615⟩
    · exact ⟨zero_mem _, by rw [v767216, map_zero]; exact zero_le_one.trans w563615⟩
    · exact w365541 j l
  have w354342 := w772498 Φ z hq w529691 hβ (fun i t => (w908846 i t).1) fun τ => w817069 b β τ w529691
  have w221587 : 0 ≤ ν := zero_le_one.trans (w115820 _ _)
  obtain ⟨τ, hτ⟩ := w977540 w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (w098999 ω (v918387 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg w221587 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (w908846 _ _).2).trans (le_of_eq ?_)
      simp) w354342
  exact ⟨b, β, τ, w529691, hτ, fun l hl o' ho' => w946843 (fun h0 => hl ((w984976 l).2 (by simp [h0]))) o' ho'⟩

theorem w484971 (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, w470579 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : v294081 K F) (w970366 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (w892859 : ∀ l, ξ l ∈ z.A) (w207605 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : w111519 Φ (v918387 s) q u₀ J) (w004919 : q ∈ z.A)
    (w817069 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * w789654 v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) := by
  classical
  have w884877 : v (z.val (ξ o)) = 1 := by rw [Φ.w821796.2.1, v511997, map_one]
  obtain ⟨b, hb, -⟩ := w842301 (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have w163283 : 1 ≤ v (z.val (ξ b)) := w884877.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at w163283; linarith
  have w529691 : ξ b ≠ 0 := fun h => hzb (by rw [h, v767216])
  have w877478 : ∀ l, ξ l / ξ b ∈ z.A := fun l => w207605 b l w529691
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [v834441 z (w892859 l) (w892859 b) (w877478 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := w789654 v.1 (fun j => z.val (algebraMap k K (c j)))
  have w563615 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (w115820 _ _))
  have w365541 : ∀ j l, w787420 ω (v918387 s) ξ b β j l ∈ z.A ∧
      v (z.val (w787420 ω (v918387 s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, w239323, w403388⟩ := w058202 hc z w970366 w877478 (s j) l
    have w569935 : (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (w727779 z w877478 β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else w185648 ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [v511997, map_one]
      · rw [(w727779 z w877478 β l).2]
        exact hx l
    rw [w335174]
    refine ⟨mul_mem w239323 w569935, ?_⟩
    rw [v939105 z w239323 w569935, map_mul, w403388]
    have hP := w371948 v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans w563615)
      _ = 2 ^ g * ν ^ g := mul_one _
  have w908846 : ∀ i t, w098999 ω (v918387 s) ξ b β i t ∈ z.A ∧
      v (z.val (w098999 ω (v918387 s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases w954403 (ξ := ξ) (v918387 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [v511997, map_one]; exact w563615⟩
    · exact ⟨zero_mem _, by rw [v767216, map_zero]; exact zero_le_one.trans w563615⟩
    · exact w365541 j l
  have w354342 := w772498 Φ z hq w529691 hβ (fun i t => (w908846 i t).1) fun τ => w817069 b β τ w529691
  obtain ⟨τ, hτ⟩ := w306279.w710551 (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (w098999 ω (v918387 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (w432388 Φ (fun m => w223371 ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (w908846 _ _).2).trans (le_of_eq ?_)
      simp) fun _ => w354342
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, w529691, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end w387988.w430892.w515944
