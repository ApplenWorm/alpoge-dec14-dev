module

public import P.M93831
public import P.M85243
public import P.M94676
public import P.M67664
public import P.M38826
import P.M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w469881

open w883580 w357961 w357961.w080701 w903466 w920300

private theorem w323783 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (h : w111917 c' sc g) : w111917 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, w491383, w874779, w691213, w613119, hlo, w223238, hY⟩ := h
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w462571 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
    nlinarith
  have w420389 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w320978 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos w462571), hτ⟩, hK, w491383, le_trans w462571 w874779, le_trans w420389 w691213,
    le_trans w420389 w613119, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := w223238 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos w462571
  nlinarith

private theorem w393350 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem w542980 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem w205733 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem w799384 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.w616240 a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.w514595 sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.w514595 sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : w551197 w sc q' a,
      (∀ X : w131897 → ZMod q', w369767 X → |w225675 (ζ'.Y X) ^ 2 - w081091 sc.n a a| ≤ 1 / sc.T) →
    ∀ (w856897 : ℕ) [NeZero w856897], (∀ P ∈ sc.ω.S, Nat.Coprime w856897 P) →
      (w856897 : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : w131897 → ZMod q) (E : w131897 → ZMod w856897) (X' : w131897 → ZMod q'), w369767 (fun o => (X₁ o, E o, X' o)) →
      |w530770 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q))
               (w851296 w.A.tow058570 (v908891 X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • w851296 w.A.tow058570 (v908891 X₁ E))
          (ζ'.Y X' ⊞₂ ρ • w851296 w.A.tow058570 (v908891 X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := w920300.v476208.w735565 hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z w160648 a ht q _ hqz J M hM w229801 w630093 q' _ hq' ζ' hζ' w856897 _ w815254 w854262 X₁ E X' hU
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w874779 : sc.T ^ c ≤ g.β := w160648.w654594.2.2.2.1
  have w706041 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w088852 : (100 : ℝ) ≤ S := le_trans w160648.w297860 w160648.w687568
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) w160648.w247389
  have w650175 : z ≤ sc.T / 100 := by nlinarith [w160648.w687568]
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w398799 : (1 : ℝ) ≤ w856897 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w856897)
  have w462571 : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ w813904 (by omega)
  have w194551 : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ w813904
  have w924071 : (w856897 : ℝ) ≤ q := by
    have h1 : (w856897 : ℝ) ≤ w856897 * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le w693152 (one_le_pow₀ w813904)
      nlinarith
    linarith
  have w486534 : w856897 ≤ q := by exact_mod_cast w924071
  have w931902 : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le w094685 w194551) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at w931902; norm_num at w931902⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have w774916 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w203298 : 1 ≤ w856897 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne w856897)
  have w196975 : w.w514595 sc M a := (w630093 M le_rfl (Nat.le_mul_of_pos_right M w774916)).some
  have w425053 : w.w514595 sc (w856897 * M) a :=
    (w630093 (w856897 * M) (Nat.le_mul_of_pos_left M w203298) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M w486534)).some
  have w934924 : Real.log ((w856897 * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) w924071
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.w158275 i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have w491383 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [w160648.w419725]
  have w354342 : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := w160648.w419725
    push_cast
    linarith
  have hd := hcd w sc g (w323783 (by omega) w160648.w654594) (w462571.trans w160648.w919198) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using w354342) a sc.n le_rfl J.w321324 J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' w856897 w815254 q
    (by
      have h0 : (0 : ℝ) ≤ w856897 * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (w462571.trans hpow2) h0) w854262)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left w462571 h0) hM)
    w934924 w196975 w425053 J X₁ E X' hU
  have w416294 : w369767 (v908891 X₁ (v908891 E X')) := hU
  have hU' : w369767 (v908891 (v908891 X₁ E) X') := w063112.w523873 w416294 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨w009678, hX', hind⟩ := w250976.mp hU'
  obtain ⟨hX₁, -, w759975⟩ := w250976.mp w416294
  have w815779 : w369767 fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.w381272 hX₁ w759975 fun v : ZMod w856897 × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((w856897 * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [v908891, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)).v463997 = 0 := J.mean _ w815779
  have w328577 : (ζ'.Y X').v463997 = 0 := ζ'.mean _ hX'
  have hfix : v050344 X' (ζ'.Y X') := ζ'.fix _ hX'
  have w775326 : H (v908891 X₁ E) ≤ 2 * sc.T := by
    rw [w009678.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) w924071
    linarith
  have w166399 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have w682459 : sc.e ≤ (sc.T ^ c)⁻¹ := w160648.w654594.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
    have w977972 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (w682459.trans w977972) w404670.le
    have w759487 : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) w404670]
      nlinarith
    nlinarith
  have hg : w081091 sc.n a a ≤ z := by
    have h1 := w796912 (n := sc.n) ht J.le_one J.w321324.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul w160648.w804391 w491383 (by have := g.w890138; positivity) (by linarith [w160648.w297860])
    linarith
  have w108903 := abs_le.mp (w178017.w514595.w099495 w J w815779)
  have w357060 := abs_le.mp (hζ' X' hX')
  have w902941 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
  have hna : w225675 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := w205733 (w603083 _) (by linarith [w108903.1, w108903.2, w357060.1, w357060.2])
  have hnx : w225675 (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := w205733 (w603083 _) (by linarith [w108903.1, w108903.2, w357060.1, w357060.2])
  have hn : |w225675 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      w225675 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have w791868 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, w791868]; constructor <;> linarith [w108903.1, w108903.2, w357060.1, w357060.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have w659897 : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have w941848 : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt w404670.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have w750025 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← w941848]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt w750025
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := w920300.v476208.v542217.w244265 w.A w009678.1 hX'.1 hind.symm ha w328577 hfix w775326 hna hnx hd hn
    exact h.trans (w393350 w659897 w941848 hr)
  · have h := w920300.v476208.v542217.w191884 w.A w009678.1 hX'.1 hind.symm ha w328577 hfix w775326 hna hnx hd hn hρ
    exact h.trans (w542980 w659897 w941848 hr)

end w920300.w469881
