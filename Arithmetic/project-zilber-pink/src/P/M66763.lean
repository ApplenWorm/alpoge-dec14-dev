module

public import P.M53389
public import P.M76655
public import P.M23593
public import P.M99251
public import P.M90386
public import P.M12954
public import P.M43624
public import P.M16567
public import P.M63565
public import P.M71572
public import P.M13728
public import P.M14052
public import P.M36154
public import P.M51302
public import P.M87397
public import P.M08964

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492 w765895

theorem w381272 (h : w416668) : w555471 := by
  obtain ⟨c', w265974, hL⟩ := w343397 h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g w080981 q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle w056814 lo hi w124344 w158036 w691213 hlh w785646 w502249 hint w328243
    N _ w743383 w700772 _ _ _ _ X T₀ T₁ w796717 w882960 w029736 w340002 _ U hU hU₀ hU₁ hQb hE w314142 hN u u' w391890 hu hu' V₀ V₀' w846249 w276190
    w036344 w932815 x x' hx hx'
  have w611030 : w111917 c' sc g := w111917.mono (by omega) w080981
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans w080981.2.2.2.1
  obtain ⟨k, w082246⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have w056032 : sc.T ^ 60 ≤ k := w082246 ▸ Nat.le_ceil _
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos w404670 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [w082246]; linarith only [h1, h2, h3]
  have w809222 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, w056032, hT]
    exact_mod_cast this
  have w835022 := w094936.w532369 hT (Nat.cast_nonneg k) w077616 (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, w985009, hcb, w180958, w013583, w749133, w829991⟩ :=
    w621842 sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) w835022
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
  have w597482 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := v052466.w987056 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.w694196 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have w996327 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w320978 (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have w875727 : (w340002 (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) w314142
  have w833458 := fun v : Fin k => hL w sc g w611030 σ₀ σ₁ j hcard a hst hti hle w056814 w124344 w158036 N w743383 w700772 X T₀ T₁ w029736 w340002 U
    hU hU₀ hU₁ w996327 hE w875727 hN k w077616 (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z w802131 hzint w201816 w939218 using w833458
  let D : w904492.v999155 w.A.M k :=
    { g := fun v => w320320 (cN v)
      det := fun v => by simp [w320320, Matrix.det_fin_two]
      w560302 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply w985009
        simp [w320320] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * w056814 * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ := fun α => α.elim (w136914 X) fun β => w136914 (U β) with w885043
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => w056814.toNNReal * a α m μ with w860044
  set w139207 : ℝ := g.β * sc.T ^ 2 with w351435
  set R₀ : ℕ := ⌈2 * w056814 * sc.T ^ 4⌉₊ + 4 with w218164
  have w847779 : 0 ≤ w056814 := g.w751549.le.trans w124344
  obtain ⟨w354103, w190548, w710385, he₁, w681563, w546219, w053627, w967713, w327362⟩ := w840249 (c := 2000 * (c' + 100)) (by omega) hT
    w080981.2.2.2.1 w847779 w158036 sc.w126749 w080981.1.1 w785646 w056032
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, -, -, w874779, -⟩ := w080981
    exact (one_le_pow₀ (by linarith)).trans w874779
  have w575593 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, w491383, -, w644467, -⟩ := w080981
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt w195375 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w491383 g.w751549.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := w644467
  have w890153 := w613205 hst hti hle (w838590 := sc.lo) w847779 w195375 w575593
  have hb : ∀ α, w849085 sc.n (b α) := by
    exact w890153.1
  have w295423 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207 := by
    exact fun α m μ => (w890153.2.1 α m μ).trans w158036
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact w890153.2.2
  have w884369 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.w694196 P hP).1
  have w517172 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.w694196 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.w746105
  have hsg := w712132 (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (w139207 := w139207) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.w751549 w124344) w785646 (by omega) w053627 hint w328243
  have w671189 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have w202613 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have w616657 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have w455506 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact w029736.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have w058702 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 (sc.τ / 4) E V := by
    exact w728491 (by omega) w080981 j w029736 hU₀ hU₁ hQb hE w314142
  have w369552 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) w080981.2.2.2.1
  have w554453 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ w320978 (by omega)) w080981.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    w080981.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have w020018 : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
  have w528228 : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.w659948
  have w423081 : ∀ (u₁ : ℤ) (V₁ : w131897 → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.w953472 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → v780494 (fun ω => V₁ ω ≠ w136914 X ω + u₁ * w136914 (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.w937997 sc a (fun α => α.elim V₁ fun β => w136914 (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u₁ : ℚ), 1)).w219048) (w056814.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + w056814 * sc.e) + 2 * w139207 * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ w297258 w968356 hV₁ w723623 hy
    exact w339656 w sc g j hst hT w369552 w554453 w124344 w158036 w785646 hcard w077616 w809222 (by funext α m μ; rfl) hb w295423 hsupp
      w884369 w517172 w671189 w202613 rfl (fun β => rfl) w455506 w058702 w985009 w013583 D w218164 (fun v => rfl) (fun v => rfl) w802131
      w201816 w939218 u₁ V₁ y hu₁ w297258 w968356 hV₁ w723623 hy
  have w180325 : sc.ω.w953472 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    v052466.w953472.mono _ w829991 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have w947347 : sc.ω.w953472 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    v052466.w953472.mono _ w829991 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have w110546 := w423081 u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) w180325 w846249 w036344 hx
  have w469865 := w423081 u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) w947347 w276190 w932815 hx'
  obtain ⟨w914363, w102215⟩ : ∃ w914363 : ℕ, w914363 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have w075476 : g.β / sc.T ^ 10 ≤ w914363 := w102215 ▸ Nat.le_ceil _
  have w936469 : (w914363 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := w102215 ▸ (Nat.ceil_lt_add_one (by linarith only [w967713])).le
  have w146431 : 1 ≤ w914363 := by
    have : (1 : ℝ) ≤ w914363 := by linarith only [w075476, w967713]
    exact_mod_cast this
  have w989962 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.w077387.le
  have w454922 : sc.ω.w953472 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    v052466.w953472.mono _ w829991 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg w404670.le _))) fun P _ hP => hP.1
  have w457380 : ∀ v, sc.ω.w953472 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
        w098394 (sc.τ / 4) E (fun α => α.elim (w136914 X) fun β => w136914 (U β)) →
        dist (w.A.w420401 P (D.z v)) (w.v896483 P sc.n (w056814.toNNReal • a)
          (w026286 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => v052466.w953472.mono _ (w939218 v) (le_add_of_nonneg_right w989962) fun P _ hP => hP
  have w230038 : v166931 q₀ D.v565840 (u : ZMod (q₀ : ℕ)) w914363 ≤ g.β ^ 2 * sc.T ^ 40 :=
    w152482 w sc g w265974 w080981 q₀ hq₀ j hcard a hst hti hle w124344 w158036 w691213 hlh w785646 w502249 hint w328243 X T₀ T₁
      w796717 w882960 w029736 U hU hU₀ hU₁ hQb hE w314142 hN w082246 cN w985009 (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul w180958 w013583
      w749133 rfl w454922 D (fun v => rfl) (fun v => rfl) w802131 w201816 w457380 w102215 _
  have w479898 : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.w932892 ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v w573381 => hu₁ v ?_⟩
    simp [w904492.v999155.v957874, D, w320320] at w573381
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have w596599 := w299969 q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) w146431 (w391890.symm.dvd)
    (w479898 u fun v => (hcb v).2.2.1) (w479898 u' fun v => (hcb v).2.2.2)
  have hnum := w012830 (β := g.β) (T := sc.T) (w056814 := w056814) (w139207 := w139207) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := v166931 q₀ D.v565840 (u : ZMod (q₀ : ℕ)) w914363) (k := k) (q := w914363) hT w327362 le_rfl w354103 w190548 w710385
    he₁ w681563 w056032 w075476 w936469 (Nat.cast_nonneg _) w546219 (w914768 _ _ _ _) w230038
  have hmid : dist ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
      ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048)) ≤
      √(4 * (8 * w914363 * R₀ + 4 * (R₀ + 1) * v166931 q₀ D.v565840 (u : ZMod (q₀ : ℕ)) w914363 / (w914363 * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast w596599))
  calc dist ((w.A.pl q₀).v885041 (w056814.toNNReal • x)) ((w.A.pl q₀).v885041 (w056814.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).v885041 (w056814.toNNReal • x)) ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048)) +
        dist ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
          ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048)) +
        dist ((w.A.pl q₀).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048)) ((w.A.pl q₀).v885041 (w056814.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (w357961.w877358.w995829 (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans w110546)
        have e2 := (w357961.w877358.w995829 (w.A.pl q₀) _ _).trans w469865
        linarith

end w883580
