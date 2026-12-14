module

public import P.M16567
public import P.M71572
public import P.M12954
public import P.M63565
public import P.M92685
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

private theorem w481774 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (w677425 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w352159 : T ^ 61 = T ^ 60 * T := by ring
  have w264636 : 1 ≤ T ^ 60 := one_le_pow₀ w857782
  nlinarith

private theorem w232186 {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem w652051 {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem w903593 {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem w504201 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ w857782 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ w857782
  nlinarith

private theorem w537929 {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w370123 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ w370123 (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
    nlinarith [pow_pos w404670 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos w404670 2
    nlinarith
  have w911673 : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem w827972 {T β w056814 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (w847779 : 0 ≤ w056814) (w106705 : w056814 ≤ β * T ^ 2) :
    ((⌈2 * w056814 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * w056814 * T ^ 4⌉₊ : ℝ) < 2 * w056814 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * w056814 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos w404670 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ w857782 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem w694427 {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem w205345 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))) hk
  exact_mod_cast h3

theorem w152482 (w : w178017) (sc : w816080) (g : w566519) {w809109 : ℕ} (w916902 : 1 ≤ w809109)
    (w080981 : w111917 (2000 * (w809109 + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, w849085 sc.n (a α)) (w408410 : ∀ α, g.w616240 (a α))
    (w350689 : ∀ α m μ, a α m μ ≤ 1) {w056814 lo hi : ℝ} (w124344 : g.β ≤ w056814) (w106705 : w056814 ≤ g.β * sc.T ^ 2)
    (w691213 : g.β ≤ lo) (w475534 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (w502249 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (w328243 : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ w056814 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      w056814 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp sc.T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp sc.T)
    (w029736 : w369767 (fun ω => (X ω, T₀ ω, T₁ ω)))
    {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (w340002 β)] (U : ∀ β, w131897 → ZMod (w340002 β))
    (hU : ∀ β, w369767 (U β)) (hU₀ : ∀ a, w704569 (U (.inl a)) T₀) (hU₁ : ∀ b, w704569 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (w809109 + 100)) ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T)
    (w036420 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω β => E β ω) ∧
      ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ sc.τ / 4)
    (w347197 : (w340002 (.inr j) : ℝ) * sc.T ^ (2000 * (w809109 + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (w652731 : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (w013583 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (w749133 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {w060990 : ℝ} (w454922 : w060990 = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (w968356 : sc.ω.w953472 w060990 fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : w904492.v999155 w.A.M k) (w105040 : ∀ v, D.g v = w320320 (c v)) (w054985 : ∀ v, D.R v = ⌈2 * w056814 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.w152852 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ w809109)
    (w833458 : ∀ v, sc.ω.w953472 w060990 fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w098394 (sc.τ / 4) E (fun α => α.elim (w136914 X) fun β => w136914 (U β)) →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P sc.n (w056814.toNNReal • a)
        (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {w914363 : ℕ} (w146431 : w914363 = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    v166931 q₀ D.v565840 v w914363 ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have w611030 := w080981
  obtain ⟨⟨he, -⟩, -, w354342, w874779, w644467, w613119, w962504, w223238, -⟩ := w080981
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have w404670 : (0 : ℝ) < sc.T := by linarith only [hT]
  have w406160 : 100000 ≤ 2000 * (w809109 + 100) := by omega
  have w646218 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w874779
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w814361 : 0 < g.β := g.w751549
  have w847779 : 0 < w056814 := lt_of_lt_of_le w814361 w124344
  have w971163 : 0 < lo := lt_of_lt_of_le w814361 w691213
  have w882635 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have w677425 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := w481774 hT w677425
  have w809222 : 3 ≤ k := w205345 hT w882635
  have w306636 : 0 < k := by omega
  have w565925 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have w401770 : 0 ≤ hi / lo := div_nonneg (by linarith) w971163.le
  have w313956 : hi / lo ≤ sc.T := (w232186 w404670 w565925.le w502249).trans hq₀
  have w590342 : (0 : ℝ) < w340002 (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w475758 := w765895.w152272 (T := sc.T) (e := sc.e) (τ := sc.τ) (w340002 := w340002 (.inr j)) (w856897 := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT w406160 sc.w126749 he sc.w840497 (by positivity) w077616 w565925.le hq₀ w590342 w347197
  have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w344750 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * w340002 (.inr j) / N := by positivity
  have w551961 : 0 ≤ sc.τ / 4 := by have := sc.w282656; positivity
  have w727537 : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [w475758, w344750]
  have w677321 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * w340002 (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [w475758, w551961]
  obtain ⟨w476890, w052836⟩ := w765895.w889719 (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT w646218 w077616
    hcard (by positivity) le_rfl
  have w282018 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.w694196 P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have w134757 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
    have w463900 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [w134757]) (sc.w694196 P hP).2
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact w652051 w143865 w463900 sc.w746105
  have w320978 : 1 < g.β * sc.T := w903593 w195375 hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w354342 w814361.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (w809109 + 100)) := pow_lt_pow_right₀ w320978 (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, w644467]
  have w910072 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (w809109 + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (w809109 + 100)) := pow_le_pow_right₀ w857782 (by omega)
    have h2 : sc.T ^ (2000 * (w809109 + 100)) ≤ (g.β * sc.T) ^ (2000 * (w809109 + 100)) :=
      pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375) _
    linarith only [h1, h2]
  have w965006 : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← w962504]
      push_cast
      have w619322 : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := w504201 hT
      linarith only [w077616, hq₀, w619322, w910072, w644467]
    have h1 := (w223238 P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ := fun α => α.elim (w136914 X) fun β => w136914 (U β) with w885043
  have w815779 : w369767 X := (w250976.mp w029736).1
  have w386619 : Indep X (v908891 T₀ T₁) := (w250976.mp w029736).2.2
  have w455506 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp w815779.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (w340002 β) => ((z.val : ℕ) : ℤ))
  have w846249 : ∀ a, w704569 (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, w704569 (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have w069565 : ∀ v : ZMod (q₀ : ℕ), v780494 (fun ω => w136914 (v156606 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      w136914 X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      w386619.mono (w063112.w656511 X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * w340002 (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have w107972 : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ w340002 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have w355501 : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have w987334 : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg w355501, abs_of_nonneg (by positivity)]
      exact mul_le_mul w987334 w107972 (by positivity) (by positivity)
    exact (w357961.w080701.w401992 w815779 hind hm).trans w677321
  have w866242 : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (w652731 w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ w060990 := by
    rw [w454922]
    have := sc.ω.w077387
    positivity
  have hv' : ∀ v, sc.ω.w953472 w060990 fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold v052466.w953472
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨w984677, h1b⟩ := w652731 w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have w964068 := w965006 P hP.1
    omega
  obtain ⟨w418262, w204710, w759049⟩ := w613205 (g := g) (n := sc.n) ha w408410 w350689 w847779.le w195375 hK'
  have w295423 : ∀ α m μ, ((w056814.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (w204710 α m μ).trans w106705
  have w053627 : 2 * hi / k ≤ g.β / sc.T ^ 2 := w537929 hT w814361 hhi w882635
  obtain ⟨hint', w427851, -⟩ := w712132 (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (w139207 := g.β * sc.T ^ 2) (k := k) w847779 hhi w306636 w053627 hint w328243
  have hR₀ : ((⌈2 * w056814 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := w827972 hT w195375 w847779.le w106705
  have w749115 := w765895.w992820 (c' := w809109) (c := 2000 * (w809109 + 100)) (R₀ := ⌈2 * w056814 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) w916902 w874779 sc.w126749 he sc.w935568 sc.w659948 w613119 w847779.le w106705 w077616 hR₀
  have hε : ((k : ℝ) + 2) * w060990 ≤ 1 / 2 := by rw [w454922]; exact w749115.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * w056814 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [w054985 v]
    exact le_add_of_nonneg_left (by positivity)
  have w065041 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * w056814 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have w342570 : 100 ≤ g.β * sc.T ^ 2 := w694427 hT w195375
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ w857782
    exact mul_le_mul_of_nonneg_left (h1.trans h2) w814361.le
  have w058702 := w728491 (c := 2000 * (w809109 + 100)) (by omega) w611030 j w029736 hU₀ hU₁ hQb w036420 w347197
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have w663229 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
  have w137697 := w363624 (w := w) (j := j) (b := w056814.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (w139207 := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (w838590 := sc.lo)
    (τ := sc.τ / 4) (w453407 := (sc.T ^ 900)⁻¹) (ε := w060990) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * w056814 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ w809109)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := w418262) (w342570 := w342570) (w536209 := w295423) (he₁ := he₁)
    (w065041 := w065041) (hsupp := w759049) (w884369 := w282018) (hint := hint') (hk := w809222) (w328243 := w427851)
    (hlo := w195375.trans w691213) (hlh := w475534) (hhi := hhi) (hV := w455506) (w058702 := w058702) (hτ := w551961)
    (w727537 := w727537) (w052836 := w052836) (hc := hc) (w463900 := w013583) (w968356 := w968356) (hg := w105040) (hR := hR)
    (hfin := hfin) (hD := hD) (w833458 := w833458) (hε := hε) (hΛ := w749115.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (w029736 := w029736) (hN := hN) (w796717 := w796717) (w882960 := w882960) (w693917 := rfl) (w846249 := w846249) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (w842731 := w749133) (w866242 := w866242) (hv' := hv') (w069565 := w069565)
    (θ := 1 / sc.T) (hθ := hθ) (w663229 := w663229) (w502249 := w502249)
    (q := max w914363 (2 * w280600 (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have w230038 := w275926 q₀ D.v565840 v (le_max_left w914363 (2 * w280600 (g.β * sc.T ^ 2) sc.T))
  refine le_trans w230038 (le_trans w137697 ?_)
  rcases le_or_gt 0 (w522369 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact w554975 hT w401770 w313956 h0 w476890
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * w522369 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end w883580
