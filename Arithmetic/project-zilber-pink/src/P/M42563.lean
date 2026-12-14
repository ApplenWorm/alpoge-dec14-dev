module

public import P.M91008
public import P.M93668

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
namespace w789459
open w357961 w357961.w080701 w903466 w904492 w642899

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

def w019985 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) (v' : ℤ) : Fin (k + 1) → OnePoint (w637941 P) :=
  fun v => Fin.lastCases ((v' : w637941 P) : OnePoint (w637941 P)) (w332670 P c) v

theorem w288369 {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] {T : ℝ} (hT : 0 ≤ T)
    (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772) (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω))
    (U : w131897 → ℤ) (hU : Loc U) (hN : (N : ℝ) ≤ Real.exp T) (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) :
    Loc (fun ω => (v156606 X U ω, T₀ ω)) ∧ w357961.w080701.H (fun ω => (v156606 X U ω, T₀ ω)) ≤ 2 * T := by
  have hL : Loc (fun ω => (v156606 X U ω, T₀ ω)) := by
    refine Loc.w966344 (w029736.1.v908891 hU) fun ω ω' h => ?_
    simp only [v908891, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    simp only [v156606, h1, h2, h3]
  refine ⟨hL, (w340130 hL).trans ?_⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rcases eq_or_ne (Fintype.card w743383 : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero, Real.log_zero]; linarith
  · have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hc0 : (0 : ℝ) < Fintype.card w743383 := lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm
    rw [Real.log_mul w595136.ne' hc0.ne']
    have h1 := (Real.log_le_log w595136 hN).trans (by rw [Real.log_exp])
    have h2 := (Real.log_le_log hc0   w796717).trans (by rw [Real.log_exp])
    linarith

open Classical in
theorem w774447 (P : Nat.Primes) (w572634 : P ∈ ω.S) (v' : ℤ) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (hv' : ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (w833458 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (w693917 : V none = w136914 X)
    (w846249 : ∀ a, w704569 (V (some (.inl a))) T₀) (hV₁ : ∀ b', w704569 (V (some (.inr b'))) T₁)
    (w069565 : v780494 (fun ω => w136914 (v156606 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ w136914 X ω + v' * V (some (.inr j)) ω) ≤ w453407)
    (y : w.A.M.F) (hy : dist (w.A.w420401 P y) (lo.toNNReal • w851296 (w.A.res P)
      (fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3)
    (w120109 : w904492.v999155 w.A.M (k + 1)) (h2 : ∀ v : Fin k, w120109.z v.castSucc = D.z v) (h5 : w120109.z (Fin.last k) = y)
    (w800715 : ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w019985 P c v' v) = w.A.w420401 P (w120109.z v)) →
      w225675 (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) z OnePoint.infty) ^ 2 ≤ w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 + 1)
    (w974735 : ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P c v) = w.A.w420401 P (D.z v)) →
      w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤ w225675 (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) z OnePoint.infty) ^ 2) :
    2 * k * lo * (w604244 n (b none) + w501510 n (fun a : σ₀ => b (some (.inl a)))) -
        w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P w572634
  obtain ⟨E, hE⟩ := w058702
  have w565702 : w098394 w453407 E V := ⟨hE.1, fun α => (hE.2 α).trans w727537⟩
  set S := w.sys P h7 with hS
  set x := w839212 S n b E none (some (.inr j)) with hx
  set w982008 : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with w070265
  set w835325 : OnePoint (ZMod P) := ((v' : ZMod P) : OnePoint (ZMod P)) with w940719
  have w376249 : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : w982008.card = k := by
    rw [w070265, Finset.card_image_of_injective _ w376249]; simp
  have w814082 : (OnePoint.infty : OnePoint (ZMod P)) ∉ w982008 := by simp [w070265]
  have w144612 : ∀ v, ((c v : ZMod P) : OnePoint (ZMod P)) ≠ w835325 := fun v h => hv' v (OnePoint.coe_injective h)
  have w974297 : w835325 ∉ w982008 := by
    rw [w070265, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact w144612 v h
  have hk' : 3 ≤ w982008.card := hNcard ▸ hk
  have w184070 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (w884369 P w572634)⟩
  have w243978 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / w982008.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact w328243
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w821038 := w159446 S j b w982008 w.w012600 w857782 hn hcard hb w536209 w184070 hint w814082 hk' w243978 (by linarith) hlh hhi
    E hE.1
  have wp := w752502 S j b w982008 w.w012600 w857782 hn hcard hb w536209 w184070 hint w814082 hk' w243978 (by linarith) hlh hhi
    (le_trans hτ w727537) w052836 X T₀ T₁ w029736 hN w796717 w882960 V w693917 (fun a => ⟨hV _, w846249 a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E w565702
    v' w974297 w069565
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    w821038.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have w057979 : ∀ v, (w.core P).v133105 (x (c v)) =
      w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.w220655 P h7]; rfl
  have hx0 : ∀ s, w225675 (x s) ≤ w139207 * T := by
    intro s
    have h1 := w821038.2.1 s
    have h2 := w821038.2.1 0
    have w961844 : x 0 = Cone.v896483 S n b fun o α => E α o := by
      simp [hx, w839212, w026286]
    have h3 : w225675 (x 0) ≤ w139207.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [w961844]
      refine Cone.w555798 S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (w536209 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : w225675 (x s) = w225675 (x 0) := by
      have := w603083 (x s); have := w603083 (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have w628123 : w357961.w080701.v343061 (P : ℕ) (K := w637941 P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [w357961.w080701.v343061]
  have w522477 : ∀ v, w332670 P c v = w357961.w080701.v343061 (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (w020703 P (c v)).symm
  have w900280 : Function.Injective (w332670 P c) := fun a a' h => by
    rw [w522477, w522477] at h
    exact w376249 ((w357961.w080701.v343061 (P : ℕ)).injective h)
  have w628194 : ∀ v, Function.invFun (w357961.w080701.v343061 (P : ℕ) (K := w637941 P)) (w332670 P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [w522477]; exact Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective _
  have w893072 : w357961.w080701.v343061 (P : ℕ) (K := w637941 P) w835325 = ((v' : w637941 P) : OnePoint (w637941 P)) := w020703 P v'
  have w684189 : Function.invFun (w357961.w080701.v343061 (P : ℕ) (K := w637941 P)) ((v' : w637941 P) : OnePoint (w637941 P)) = w835325 := by
    rw [← w893072]; exact Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective _
  have w035975 : w982008.map (w357961.w080701.v343061 (P : ℕ)) = Finset.univ.image (w332670 P c) := by
    rw [w070265, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (w522477 v).symm
  have w073372 : (insert w835325 w982008).map (w357961.w080701.v343061 (P : ℕ)) = Finset.univ.image (w019985 P c v') := by
    rw [Finset.map_insert, w035975]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', w019985,
      Fin.lastCases_castSucc, Fin.lastCases_last, w893072]
    tauto
  set z : OnePoint (w637941 P) → (w.A.res P).M.F := Function.extend (w332670 P c) (fun v => w.A.w420401 P (D.z v)) 0
    with w080598
  have hz : ∀ v, z (w332670 P c v) = w.A.w420401 P (D.z v) := fun v => w900280.extend_apply _ _ v
  set w170666 := Function.update z ((v' : w637941 P) : OnePoint (w637941 P)) (w.A.w420401 P y) with w816647
  have w078723 : ∀ v, w332670 P c v ≠ ((v' : w637941 P) : OnePoint (w637941 P)) := fun v h => by
    rw [w522477, ← w893072] at h
    exact w144612 v ((w357961.w080701.v343061 (P : ℕ)).injective h)
  have hzV : ∀ v, w170666 (w019985 P c v' v) = w.A.w420401 P (w120109.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w816647, w019985, h5]
    | cast u => simp [w816647, w019985, Function.update_of_ne (w078723 u), hz, h2]
  set Y : w131897 → ZMod N × w743383 := fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with w850221
  obtain ⟨w286708, w110671⟩ := w288369 (by linarith) X T₀ T₁ w029736 (fun ω => v' * V (some (.inr j)) ω)
    ((hV _).comp fun t => v' * t) hN w796717
  set F₁ := lo.toNNReal • w851296 (w.core P).W' Y with w573513
  set w665339 : OnePoint (w637941 P) → (w.A.res P).M.F := fun s =>
    (w.core P).v133105 (w072395 x (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s)) with hfw
  set w650887 : OnePoint (w637941 P) → (w.A.res P).M.F := fun s =>
    (w.core P).v133105 (Function.update (w072395 x) w835325 F₁ (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))
    with w997178
  have w385463 : ∀ v, w665339 (w332670 P c v) = w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, w628194]
    rw [← w057979, ← hcong]
    rfl
  have w088518 : ∀ v, w650887 (w019985 P c v' v.castSucc) = w665339 (w332670 P c v) := by
    intro v
    simp only [w997178, hfw, w019985, Fin.lastCases_castSucc, w628194]
    rw [Function.update_of_ne (w144612 v)]
  have w962246 : Function.Injective (w019985 P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [w019985, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (w078723 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [w019985, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (w078723 u)
      | cast u' => simp only [w019985, Fin.lastCases_castSucc] at h; rw [w900280 h]
  have w600512 : dist (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) z OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) w665339 OnePoint.infty) ≤ k * e₁ := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => w900280 h]
    calc ∑ v, dist (z (w332670 P c v)) (w665339 (w332670 P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, w385463]; exact w833458 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).v133105 F₁ = lo.toNNReal • w851296 (w.A.res P) Y := by
    rw [w573513, Core.w460046, Core.w740514 _ w286708]
  have w143579 : dist (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w170666 OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w650887 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => w962246 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (w170666 (w019985 P c v' v.castSucc)) (w650887 (w019985 P c v' v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzV, w088518, h2, w385463]; exact w833458 v E hE
        _ = k * e₁ := by simp
    · rw [hzV, h5]
      simp only [w997178, w019985, Fin.lastCases_last, w684189, Function.update_self]
      rw [hF₁]; exact hy
  have w471654 : ∀ u, w225675 (w072395 x u) ≤ w139207 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [w072395, OnePoint.elim_infty]; rw [w225675, dist_self]; positivity
    | coe a => exact hx0 _
  have w941848 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have w820503 : w225675 F₁ ≤ lo * T := by
    rw [w573513, w889675, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc w225675 (w851296 (w.core P).W' Y) = √(w225675 (w851296 (w.core P).W' Y) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
      _ = √(w357961.w080701.H Y) := by rw [w761826 w286708]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt w110671
      _ ≤ T := w941848
  have w659073 : w225675 (v812354 (P : ℕ) w982008 (w072395 x) OnePoint.infty) ≤ k * (w139207 * T) := by
    refine (w931272 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => w471654 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have w643214 : w225675 (v812354 (P : ℕ) (insert w835325 w982008) (Function.update (w072395 x) w835325 F₁)
      OnePoint.infty) ≤ k * (w139207 * T) + lo * T := by
    refine (w931272 _ _ _).trans ?_
    rw [Finset.sum_insert w974297, Function.update_self, add_comm]
    refine add_le_add ?_ w820503
    refine (Finset.sum_le_card_nsmul w982008 _ (w139207 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact w974297 hu)]; exact w471654 u
    · rw [hNcard, nsmul_eq_mul]
  have w979556 : w225675 (v812354 (P : ℕ) w982008 (w072395 x) OnePoint.infty) =
      w225675 (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) w665339 OnePoint.infty) := by
    rw [w811709, w035975, w628123]
  have w505694 : w225675 (v812354 (P : ℕ) (insert w835325 w982008) (Function.update (w072395 x) w835325 F₁)
      OnePoint.infty) = w225675 (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w650887 OnePoint.infty) := by
    rw [w811709, w073372, w628123]
  have w507143 := (w823429 w.w012600 (σ := σ₀) (fun a => b (some (.inl a))) (fun _ => hb _)
    (fun _ => w184070 _)).2
  have w870407 : Cone.v296260 (P : ℕ) n (b none) = w604244 n (b none) := by
    have := (w823429 w.w012600 (σ := Unit) (fun _ => b none) (fun _ => hb _) (fun _ => w184070 _)).2
    simpa [w659544, w501510] using this
  have w008650 := wp OnePoint.infty
  rw [w870407, w507143, hNcard, w979556, w505694] at w008650
  rw [w979556] at w659073
  rw [w505694] at w643214
  have w192683 := w800715 w170666 hzV
  have w663368 := w974735 z hz
  set A := w225675 (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w170666 OnePoint.infty) with hA
  set A' := w225675 (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w650887 OnePoint.infty) with hA'
  set B₀ := w225675 (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) z OnePoint.infty) with hB₀
  set B' := w225675 (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) w665339 OnePoint.infty) with hB'
  have w732227 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w650887 OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w019985 P c v')) w170666 OnePoint.infty) 0
    rw [dist_comm] at w143579
    simp only [hA, hA', w225675] at this ⊢
    linarith
  have w808111 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) z OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w332670 P c)) w665339 OnePoint.infty) 0
    simp only [hB₀, hB', w225675] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ w139207 * T := by positivity
  have w091560 : (k : ℝ) * (w139207 * T) + lo * T ≤ 2 * k * (w139207 * T) := by
    have : lo * T ≤ w139207 * T := mul_le_mul_of_nonneg_right (hlh.trans hhi) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have w410885 := w219931 (w603083 _) (w603083 _) (by positivity) w732227 w643214
  have w402263 := w999189 (w603083 _) w808111 w659073 (by positivity)
  have h1 : 2 * ((k : ℝ) * (w139207 * T) + lo * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have := mul_le_mul w091560 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have w618193 : w139207 ≤ w139207 * T := by nlinarith only [hT, w342570]
    have : e₁ * e₁ ≤ (e₁ + 3) * (w139207 * T) := mul_le_mul (by linarith) (he₁.trans w618193) he₀ (by linarith)
    have w053627 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this w053627]
  have h3 : 2 * ((k : ℝ) * (w139207 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (w139207 * T) ≤ k ^ 2 * (e₁ + 3) * (w139207 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (w139207 * T))
      linarith only [this]
    linarith only [this]
  have w719449 : 0 ≤ 10 * w139207 ^ 2 * T := by positivity
  have w382981 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (w139207 * T) := by positivity
  unfold w522369
  have w169087 : 2 * (k : ℝ) * lo * (w604244 n (b none) + w501510 n (fun a : σ₀ => b (some (.inl a)))) =
      2 * k * lo * w604244 n (b none) + 2 * k * lo * w501510 n (fun a : σ₀ => b (some (.inl a))) := by ring
  linarith only [w192683, w663368, w410885, w402263, w008650, h1, h2', h3, w719449, w382981, w169087]

end w789459
end w883580
