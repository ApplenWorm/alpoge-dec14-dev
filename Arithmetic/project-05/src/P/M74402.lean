module
public import P.M83086
public import P.M67488
public import P.M04371
public import P.M80097

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc.v686540
open Polynomial w357961 w357961.w560388.w846893 w439130.V.v748001

def w179519 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, w130144 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → w130144 p K n x c (WittVector.teichmuller p u) →
    w130144 p K n x c' θ

def w737654 (δ n w929975 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (w568087 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : w189047 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : v129527 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.v364617 (w929975 * w568087) (w475049 w929975 w568087 k) → T.vp.coeff 0 ≠ 0 →
    T.w382262 ⊆ Set.range r → R ∈ w271546 p _ K 1 k → R ∈ w271546 p _ K (Sum.elim 0 1) w568087 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ w439130.V.v748001.w714333 p K n r (2 * w475049 w929975 w568087 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem w699659 (hs : w800262) (G c n : ℕ) : w179519 G c n (w474531 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg w432456 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := hs p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z → w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have w902800 : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ, y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, w130144 p K n x C (f k)) →
      w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1) (w249691 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := w902800 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ w714333 p K n x (w474531 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show w474531 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have w425588 : w130144 p K n x (w474531 G c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast w726324 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have w000881 : w130144 p K n x (c + G * w474531 G c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 w425588 k))
      have w759487 := w233931 (j := i + 1) g θ (by omega)
      rw [w432456] at w759487
      simp only [WittVector.zero_coeff] at w759487
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have w671225 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * w759487.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ ?_
      have hm := w527294 _ _ _ _ (hu0 (i + 1) hj) (w000881 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * w474531 G c i) ≤ w474531 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * w474531 G c i
        nlinarith [Nat.zero_le (w474531 G c i)]
      calc _ = ((c + (c + G * w474531 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast w726324 G c hj.le) (main j hj)

open w439130.w966260.Loc.w453006 in
theorem w879922 (w862524 : w800262) (w353937 : w823928) (w191590 : v073901) (w703352 : w124581) {δ n c₁ c₂ : ℕ}
    (hc₁ : w179519 δ 2 n c₁) (hc₂ : w179519 1 (3 + δ * c₁) n c₂) : w737654 δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ w568087 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE w034648 hvp w694793 w937202 w565847 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set w119870 := T.vp.coeff 0 with w774270
  set k₂ := w475049 (c₂ + 1) w568087 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.w705934 a] (Sum.elim (T.y · a) fun v => ![T.w456816 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := v220501 r t
  let u : A → Ω := fun _ => w119870⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, w130144 p K n x 1 (x l) := (w862524 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, w130144 p K n x' 1 (x' o) := (w862524 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, w130144 p K n x' c a → w130144 p K n x' c' b →
      w130144 p K n x' (c + c' : ℕ) (a * b) := (w862524 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, w130144 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have w239111 : ∀ j, w130144 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : w130144 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, w130144 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * w119870⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (w239111 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => v588356 fun a => T.w456816 i (T.s i a)
  have w575709 : ∀ i a, proj a (Θ i) = T.w456816 i (T.s i a) := fun i a => w033612 _ a
  have w197245 : ∀ i τ, (derivative (∏ σ, (X - C (T.w456816 i σ)))).eval (T.w456816 i τ) = T.g' i τ := fun i τ => by
    have := w191590 _ _ (T.w456816 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, w189047.g', ← this]
    simp
  have hΘ : ∀ i, w130144 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.w456816 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * w119870⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((w029608 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact w796526 w862524 (hconst l) (by norm_num)
    · refine w911683 fun a => ?_
      rw [w269025, map_zero, w575709, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (w034648.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, v479433, derivative_map, w269025, w575709, w197245]
      show (T.ia i a).coeff 0 * w119870⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact w796526 w862524 (w239111 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let w542826 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.w891608 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (w542826 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (w542826 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => v588356 fun a => T.z i (T.s i a)
  have w903077 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => w033612 _ a
  have w925595 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [w269025, w575709]; exact w191590 _ _ (T.w456816 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [w269025, w575709]; exact w191590 _ _ (T.w456816 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, w130144 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    w600776 w862524 x' _ (natDegree_map_le.trans ((w424178 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, w130144 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    w600776 w862524 x' _ (natDegree_map_le.trans ((w424178 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have w512847 : ∀ i, w130144 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = w119870 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (w034648.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * w119870⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact w796526 w862524 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact w796526 w862524 (((w862524 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact w796526 w862524 (w390933 w862524 x' 0) (by push_cast; positivity)
    · refine w911683 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, w925595, hpL, w903077]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, v479433, w925595, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * w119870⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * w119870⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, v479433 (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * w119870⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * w119870⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * w119870⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact w796526 w862524 (hmul' _ _ _ _ (hinv _) (w766820 (hL i))) (by push_cast; linarith)
    · exact w796526 w862524 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have w573381 : w130144 p K n x 1 (WittVector.teichmuller p fun _ : A => w119870) := hx (.inr (.inl 1))
  have w798851 := w963804 w862524 w353937 hn x (fun _ => w119870) u (funext fun _ => mul_inv_cancel₀ hvp) w573381 Y (fun j => hx _)
    Z c₂ w512847 R k w568087 w937202 w565847
  have w396826 := v027533 w862524 (w171950 hn (hx (.inr (.inl 2)))) q
  have w920957 := v027533 w862524 (w171950 hn w573381) (w568087 * q)
  rw [w185539] at w396826
  rw [Nat.cast_mul, mul_assoc, w185539, mul_one] at w920957
  have hW := (w862524 p K n _ _ x).2.2.1 _ _ _ _ ((w862524 p K n _ _ x).2.2.1 _ _ _ _ w396826 w920957) w798851
  obtain ⟨w801913, hQW, w608196⟩ := Submodule.mem_map.1 (v824598 w862524 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, w475049]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) w568087,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * w568087)]))
  have w752705 : ∀ a, ev K _ x w801913 a = (T.w705934 a).coeff 0 ^ q * w119870 ^ (w568087 * q) * (w119870 ^ (c₂ * w568087 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun w608196 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, w606511]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, v220501, w212604, t, st]
    · exact w903077 i a
  have htrace := w662753 w862524 w703352 hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have w428092 : (∏ a, (X - C (T.w580876 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← w428092, coeff_map, ← hl]
      exact w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := w694793 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.w580876 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l)) w801913 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := w694793 (Or.inl rfl)
  have w867565 := v027533 w862524 (w171950 hn ((w862524 p K n _ _ r).2.2.2.1 l₀)) q
  rw [w185539, hl₀] at w867565
  refine ⟨T.w733006.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x w801913 a,
    v824598 w862524 ((w862524 p K n _ _ r).2.2.1 _ _ _ _ w867565 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.w705934 a).coeff 0 * T.β.coeff 0 * w119870 ^ ((c₂ + 1) * w568087 + 1) := fun a => by
    rw [← (w034648.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148]
  have w012387 : w119870 = T.w733006.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff w034648.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * w119870 ^ q * ev K _ x w801913 a := fun a => by
    rw [w752705 a, hc₀ a, hbe a]
    ring
  have w613992 : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * w119870 ^ q = c₀ * (T.w733006.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [w012387, mul_pow, w613992]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open w439130.w966260.Core in
theorem w469359 (w912415 : w156565) {δ n w929975 : ℕ} (w970366 : w737654 δ n w929975) : w227868 δ n w929975 := by
  intro γ σ ν η ζ φ _ _ 𝒜 w568087 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW w917482 w632393 w933058 hR1 w043364 w365541 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (w570199 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ w570199
  have hcomp : (w294026 c x).comp up = w294026 c x' := w844113 c x w570199
  have w724196 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (w294026 c x) t = w634623 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have w734784 : (w575919 𝒜 δ f).W = 𝒜.W.map up := rfl
  have w496633 : ∀ i, (w575919 𝒜 δ f).w646542 i = (𝒜.w646542 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w056776 : ∀ i, (w575919 𝒜 δ f).w456816 i = (𝒜.w456816 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w531544 : ∀ i, (w575919 𝒜 δ f).w476996 i = (𝒜.w476996 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w099918 : ∀ j, (w575919 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have w642460 : (w575919 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have w252782 : w294026 c x (w575919 𝒜 δ f).D = w294026 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have w655147 : w294026 c x (w575919 𝒜 δ f).β = x (w238639 f (.inr (.inr 1))) := w901864 c x _
  have hunit : IsUnit (w294026 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨w575570, w855425, w909839, w737065⟩ := (w632393 (WittVector p Ω) (w294026 c x)).1 hunit
  have w938349 : IsUnit (w294026 c x' 𝒜.D) := w252782 ▸ w575570
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := w912415 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have w627810 : ((w575919 𝒜 δ f).W.map (w294026 c x)).Monic := by
    rw [w734784]
    exact (𝒜.monic.1.map up).map _
  have w246414 : ∀ i, (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).Monic := by
    intro i
    rw [w496633]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, w485079⟩ := roots _ w627810 w909839
  choose ρ hρ w550054 using fun i => roots _ (w246414 i) (w737065 i)
  have w862310 : ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree = 𝒜.W.natDegree := by
    rw [w734784, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have w222758 : ∀ i, (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree = (𝒜.w646542 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [w496633, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree) := ⟨⟨0, by rw [w862310]; exact hW⟩⟩
  have w164382 : ∀ a, w634623 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((w575919 𝒜 δ f).W.map (w294026 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, w734784, w724196] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((w575919 𝒜 δ f).w456816 i).eval₂ (w294026 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).eval (((w575919 𝒜 δ f).w456816 i).eval₂ (w294026 c x) (Θ a)) = 0 := by
      rw [eval_map, w496633, w056776, w724196, w724196]
      exact (w933058 (WittVector p Ω) x' (Θ a) w938349 (w164382 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (w575919 𝒜 δ f).w565168 (w294026 c x) (Fin ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree)
      (fun i => Fin (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨w485079, w550054⟩, w883369 := ⟨hΘ, hρ⟩, w456816 := hs }
  obtain ⟨T, r', w318535, w112801, hr', hrange⟩ := ((w632393 (WittVector p Ω) (w294026 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, w757740, w874779, w270907, w553500⟩ := w318535
  have w227885 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have w694793 : T.w382262 ⊆ Set.range r := by
    rw [← w227885, hrange]
  have w774270 : T.vp.coeff 0 ≠ 0 := by
    rw [w757740]
    exact w983281 w855425
  have hcard : ∀ i, Fintype.card (Fin (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, w222758]
    exact w917482 i
  have w137697 : ∀ a, ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (w080701.w702044 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine w365541 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (w671590 w938349) (fun j _ => by rw [w164382 a]) ?_ ?_ ?_
    · intro j
      have h := (w553500 a).2.2 j
      rw [w252782, w099918, w724196] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : w294026 c x' 𝒜.D * T.z i (T.s i a) =
          w634623 c x' (w634623 c x' (Θ a) (𝒜.w456816 (f.getD 𝒜.inf) i)) (𝒜.w476996 (f.getD 𝒜.inf) i) := by
        have h := (w270907 i (T.s i a)).2.2
        rw [w252782] at h
        rw [h, hTs]
        show ((w575919 𝒜 δ f).w476996 i).eval₂ (w294026 c x) (ρ i (s i a)) = _
        rw [← hs i a, w531544, w056776, w724196, w724196]
      exact fun j _ => by rw [e]
    · have h := (w553500 a).2.1
      rw [w252782, w642460, w724196] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := w970366 p (w080701.w702044 p) Ω w568087 k η ζ _ (Fin M) _ T r
    (ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀) R hn hcard w112801 w774270 w694793 hR1 w043364 w137697
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, w874779, w655147]
  rfl

def w127720 (δ n : ℕ) : ℕ := w474531 1 (3 + δ * w474531 δ 2 n) n + 1

theorem w095880 {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    w474531 G c n ≤ w474531 G' c' n' := by
  refine le_trans ?_ (w726324 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem w129310 {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : w127720 δ n ≤ w127720 g g :=
  Nat.succ_le_succ (w095880 le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (w095880 hδ le_rfl hn)) 3) hn)

theorem w812434 (w862524 : w800262) (w353937 : w823928) (w191590 : v073901) (w703352 : w124581) (hW : w156565) (δ n : ℕ) :
    w227868 δ n (w127720 δ n) :=
  w469359 hW (w879922 w862524 w353937 w191590 w703352 (w699659 w862524 _ _ _) (w699659 w862524 _ _ _))

end w439130.w966260.Loc.v686540
