import P.M74046
import P.M54083

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def w914027 (u : ℤ) (c : w036615 dep → ℕ) (v : w028244 K dep → ℤ) :
    w028244 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (w473205 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def w233122 (u : ℤ) (β : w036615 dep) (i : ℕ) (v : w028244 K dep → ℤ) :
    w028244 K dep → ℤ :=
  Function.update v (w473205 K dep β (i + 1)) (v (w473205 K dep β (i + 1)) + u * v (w473205 K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem w119026 (u : ℤ) : w914027 K dep u 0 = id := by
  funext v x
  cases x <;> simp [w914027]

omit [Fintype ι] [DecidableEq ι] in
private theorem w373973 (u : ℤ) :
    w914027 K dep u (fun β => w183528 K τ (G.w036615.v153197 β)) = w078492 K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w945210 (β : w036615 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    w473205 K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  w726406 (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem w102025 (u : ℤ) (c : w036615 dep → ℕ) (v : w028244 K dep → ℤ)
    (β : w036615 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    w914027 K dep u c v (w473205 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (w473205 K dep β k) := by
  cases i with
  | zero => simp [w914027, w473205]
  | succ j =>
    rw [w945210 β (by omega)]
    simp [w914027, hi]

omit [Fintype ι] in
private theorem w964251 (u : ℤ) (c : w036615 dep → ℕ) (β : w036615 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    w914027 K dep u (c + Pi.single β 1) =
      w233122 K dep u β (c β) ∘ w914027 K dep u c := by
  funext v x
  have hr := w945210 (K := K) β hc
  simp only [Function.comp_apply, w233122]
  by_cases hx : x = w473205 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, w102025 u c v β le_rfl hc.le, hr]
    simp only [w914027, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have w500537 : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : w036615 dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have w713276 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [w914027, w500537]
    · rfl

private theorem w464897 (hs : w554842 K dep τ) {q : Nat.Primes}
    {Z : w028244 K dep → w226370} {pt : A.X q} {u : ℤ} {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ w183528 K τ (G.w036615.v153197 β) →
      w110946 Z pt (w233122 K dep u β i) p δ) (N : ℕ) :
    ∀ c : w036615 dep → ℕ, (∀ β, c β ≤ w183528 K τ (G.w036615.v153197 β)) → ∑ β, c β = N →
      w110946 Z pt (w914027 K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [w119026] using w559669
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! w264725
      simp [w264725] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have w435530 : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have w007298 : ∀ β', c₀ β' ≤ w183528 K τ (G.w036615.v153197 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ w183528 K τ (G.w036615.v153197 β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (w614258 hs (G.w036615.v153197 β)).2.1
      omega
    have w495259 := (ih c₀ w007298 w435530).comp w512847 (w424931 β (c₀ β) htop)
    rw [← w964251 u c₀ β hQ, ← hsplit] at w495259
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem w634261 (h : K.w919035) (hs : w554842 K dep τ) {q : Nat.Primes}
    {Z : w028244 K dep → w226370} {pt : A.X q} {u : ℤ} {p δ : ℝ} (w512847 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (w424931 : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ w183528 K τ (G.w036615.v153197 β) → w110946 Z pt
      (fun v => Function.update v (w473205 K dep β (i + 1))
        (v (w473205 K dep β (i + 1)) + u * v (w473205 K dep β i))) p δ) :
    w110946 Z pt (w078492 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) ≤ K.Q ^ 15 :=
    calc ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) ≤ ∑ _β : w036615 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (w614258 hs _).2.1
      _ = Fintype.card (w480783 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (w525460 h hs).2.1
  have hN' : ((∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have w495259 := w464897 hs w512847 w424931 _ _ (fun _ => le_rfl) rfl
  rw [w373973] at w495259
  exact w495259.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end w403962.w816080
