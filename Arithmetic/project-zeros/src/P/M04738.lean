module
public import P.M26065
public import P.M70384
public import P.M07908
public import P.M09968
public import P.M47793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w871447
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527 w920300.v359527.w984647

theorem w946283 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem w968836 (g : w566519) : g.w616240 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem w600263 (g : w566519) (f : ℕ → ℕ) : g.w616240 (w501028 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold w501028
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (w883580.w371216.w458670 g h hμ)),
          Set.indicator_of_notMem (fun h => hi (w883580.w371216.w458670 g h hμ'))]
    · rfl
  · unfold w501028
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem w000702 (g : w566519) (f : ℕ → ℕ) {n : ℕ} (w044520 : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    w849085 n (if p then (0 : ℕ → ℝ → ℝ≥0) else w501028 g f) ∧
      g.w616240 (if p then (0 : ℕ → ℝ → ℝ≥0) else w501028 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else w501028 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨w946283 n, w968836 g, fun _ _ => by simp⟩
  · exact ⟨w295095 g w044520, w600263 g f, w334869 g f⟩

theorem w821840 {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem w707933 {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have w348608 : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem w789698 {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem w643438 {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have w911673 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have w376869 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at w376869
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) w911673 r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem w188763 (w158879 : w883580.w416668) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), g.β⁻¹ ≤ sc.τ → w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    w648824.w841544 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.w514595 sc q (w501028 g f)) ∧
      Nonempty (∀ α, w.w514595 sc Q (w557181 g f r k α)) ∧
      Nonempty (∀ α, w.w514595 sc Q (w929982 g f r (r - k) α)) ∧
      Nonempty (∀ α, w.w514595 sc q₀ (w242568 r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 w158879 ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g w665466 hW hG w314779 he Θ r k hr hk w792401 w156941 hΘ w731313 w981415 w813904 f hf
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w551961 : 0 < sc.τ := sc.w282656
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr w551961.le
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w814361 : 0 < g.β := g.w751549
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, w730890⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [w730890]; exact Real.add_one_le_exp Θ
  have w238992 : (2 : ℝ) ≤ E := by linarith
  have w400209 : (1 : ℝ) ≤ E := by linarith
  have w076856 : (0 : ℝ) ≤ E := by linarith
  have w655835 : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ w400209 h
  have w348608 : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ w400209
  have w550553 : g.β * sc.T ≤ E := by rw [w730890]; exact (Real.log_le_iff_le_exp hB0).mp w813904
  have w756927 : sc.T ≤ E := by nlinarith
  have w355395 : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ w551961 w814361).mpr w665466).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [w730890]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact w981415
  have w957931 : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ w404670.le w756927 10
  have w145339 : 0 ≤ sc.T ^ 10 := pow_nonneg w404670.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := w643438 w156941 w730890
  have w547519 : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le w550553 cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 w076856)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (w348608 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) w076856]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 w404670.le) hτi
      _ ≤ (E * E) * E * E := w821840 (mul_nonneg w076856 w076856) w404670.le hτi le_rfl w756927 w355395
      _ = E ^ 4 := by ring
  obtain ⟨q', w944487, w345684, w565499⟩ := w707933 (le_max_right _ _) w238992 hx1
  have w860266 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) w345684
    rw [div_le_iff₀ w551961] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (w655835 _ _ (by omega)))) (w348608 _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := w821840 w860266 w547519 w145339 w565499 hD w957931
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := w655835 _ _ (by omega)
  obtain ⟨q, w190203, w255491, w880555⟩ := w707933 (le_max_right _ _) w238992 hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w255491
  have w665042 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w255491
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (w348608 _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul w565499 w957931 w145339 (pow_nonneg w076856 _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', w970897, w812673, w388177⟩ := w707933 (le_max_right _ _) w238992 hx3
  have w203311 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) w812673
  have w501123 : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (w655835 _ _ (by omega)))) (w348608 _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul w880555 w957931 w145339 (pow_nonneg w076856 _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := w821840 w203311 w547519 w145339 w388177 hD w957931
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := w655835 _ _ (by omega)
  obtain ⟨Q, w307765, hQx, w015511⟩ := w707933 (le_max_right _ _) w238992 w501123
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have w769255 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have w238005 : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (w655835 _ _ (by omega)))) (w348608 _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := w821840 w203311 w404670.le hτi w388177 w756927 w355395
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := w655835 _ _ (by omega)
  obtain ⟨q₀, w639283, w762708, w540769⟩ := w707933 (le_max_right _ _) w238992 w238005
  have w911673 : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w762708
    rw [div_le_iff₀ w551961] at h
    linarith
  have w686703 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w762708
  have w239942 : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    w789698 w730890 w944487 (w565499.trans (w655835 _ _ (by omega)))
  have w667311 : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    w789698 w730890 w190203 (w880555.trans (w655835 _ _ (by omega)))
  have w491648 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    w789698 w730890 w970897 (w388177.trans (w655835 _ _ (by omega)))
  have w040100 : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    w789698 w730890 w307765 (w015511.trans (w655835 _ _ (by omega)))
  have w356582 : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    w789698 w730890 w639283 (w540769.trans (w655835 _ _ (by omega)))
  have w040200 : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := w731313
  have w292249 : w386538 cF sc g sc.T := w883580.w481519.w451129 hW (by omega)
  have w568790 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have w513829 : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], w849085 sc.n b → g.w616240 b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.w514595 sc m b) :=
    fun b m _ hb w408410 hle hm hl => hF w sc g w292249 w568790 he w665466 b m hb w408410 hle hm (hl.trans w040200)
  haveI : NeZero q := ⟨w190203.ne'⟩
  haveI : NeZero Q := ⟨w307765.ne'⟩
  haveI : NeZero q₀ := ⟨w639283.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨w944487.ne'⟩, inferInstance, ⟨w970897.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, w911673, w239942, w667311, w491648, w040100, w356582,
    w513829 _ q (w295095 g hf) (w600263 g f) (w334869 g f) w665042 w667311, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := w000702 g f hf ((α.2 : ℕ) < k)
    exact w513829 (w557181 g f r k α) Q hs ho hl w769255 w040100
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := w000702 g f hf (r - k < (α.2 : ℕ))
    exact w513829 (w929982 g f r (r - k) α) Q hs ho hl w769255 w040100
  · exact ⟨fun α => Classical.choice (w513829 (w242568 r k g f α) q₀ (w851866 k g hf α)
      (w396604 r k g f α) (w323547 hr hk g f α) w686703 w356582)⟩

end w920300.v359527.w871447
