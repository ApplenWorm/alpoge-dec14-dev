module

public import P.M75220
public import P.M89077
public import P.M21962
public import P.M93060
public import P.M56492

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w704844
open w357961 w903466 v767560 w080701 w883580.Field w920300.w379801.w052195

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w048352 (t : ℝ≥0) (x : h.W.M.F) : S.v040221 (t • x) = t • S.v040221 x := S.res.w817772 t x

theorem w659298 (x : h.W.M.F) : w225675 (S.v040221 x) = w225675 x := (S.res.w194888 x).2

theorem w167573 (x x' : h.W.M.F) : dist (S.v040221 x) (S.v040221 x') ≤ dist x x' := S.res.w429674 x x'

theorem w224839 (x x' : h.W.M.F) :
    dist (S.v040221 (x ⊞₂ x')) (S.v040221 x ⊞₂ S.v040221 x') ^ 2 ≤ 2 * (w530770 (S.v040221 x) (S.v040221 x') - w530770 x x') := by
  have := w241890 S.res x x'
  rwa [w560912.w401340 (w322504.w948958.trans S.res.w955167), w560912.w401340 (w322504.w948958.trans h.W.mass),
    (S.res.w194888 x).1, (S.res.w194888 x').1, sub_sub_sub_cancel_right] at this

theorem w156876 (x y : h.W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have := w933315 x y 0 0
  rwa [w360789] at this

theorem w670967 {v : S.R.F} {g : w328301} (w573381 : g • v = v) (x : h.W.M.F) :
    w530770 v (S.v040221 (g • x)) = w530770 v (S.v040221 x) := by
  rw [w136935 S, ← w446982 g v (S.v040221 x), w573381]

theorem w245020 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : w354531 v642603) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (w003997 : (y, u) ∈ 𝒢) (w328037 : w521195 y) {I I' : Finset v642603} (hd : Disjoint I I') (w248812 : w964890 I y)
    (w703682 : w964890 I' z) (v : S.R.F) (w704681 : w964890 I' v) (hz : z.v463997 = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (w080981 : 2 * N * (w225675 y + w225675 z) ≤ ρ)
    (w163894 : w682062 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (w184270 : w682062 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    w530770 (S.v040221 (y ⊞₂ z)) v ≤ w530770 (S.v040221 z) v + w225675 v * (w225675 y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.w175832
  obtain ⟨F⟩ := w945056 hd w248812
  set o := γ / (4 * N * ρ) with w832495
  have w595136 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ w225675 y := dist_nonneg
  have w333658 : 0 ≤ w225675 z := dist_nonneg
  have w961853 : 0 ≤ w225675 v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) w080981
  have ho : 0 ≤ o := by positivity
  have w372495 : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [w832495, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have w751302 : N * w225675 y ≤ ρ / 2 := by nlinarith [mul_nonneg w595136.le w333658]
  have hzρ : N * w225675 z ≤ ρ / 2 := by nlinarith [mul_nonneg w595136.le hy0]
  have w712974 : v721114 h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 w333658]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have w584244 : w682062 h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := w184270
    exact ⟨z₀, h1.mono hr, h2⟩
  have w773064 : ∀ n : ℕ, w225675 (F.P n) ≤ n * w225675 y := by
    intro n
    induction n with
    | zero => simp [w153885.w549911, w225675]
    | succ n ih =>
      rw [w153885.w990826]
      calc w225675 (F.P n ⊞₂ F.c n) ≤ w225675 (F.P n) + w225675 (F.c n) := w156876 _ _
        _ ≤ n * w225675 y + w225675 y := by rw [F.w507255]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * w225675 y := by push_cast; ring
  have w850081 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).v463997 = 0 := by
    intro n t
    rw [w560912.w115079, w560912.w064075, (F.w616143 w328037 n).1.v463997, hz]; simp
  have w740289 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → v721114 h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨w850081 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc w225675 (F.P n ⊞₂ t • z) ≤ w225675 (F.P n) + w225675 (t • z) := w156876 _ _
      _ ≤ n * w225675 y + t * w225675 z := by rw [w889675]; linarith [w773064 n]
      _ ≤ N * w225675 y + N * w225675 z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht w333658]
      _ ≤ ρ := by linarith
  have w042460 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      w530770 (S.v040221 (F.P n ⊞₂ t • z)) (S.v040221 z) ≤ t * w225675 z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [w153885.w549911, w161857, w048352, w126598, w206583, w659298]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel w328037 w703682 n t]
      have hap : w355524 h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.w616286 n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.w119464 n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.w924347 w328037 w703682 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact w703682.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ w003997) (F.P n ⊞₂ t • z) z
        (w740289 n t (by omega) ht) w712974 hap o ho w584244
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have w137697 : ∀ n : ℕ, 1 ≤ n → n < N →
      w530770 (S.v040221 (F.s z n)) (S.v040221 (F.a z n)) ≤ n * (w225675 z ^ 2 + ε) := by
    intro n hn1 hnN
    have w143865 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have w898539 : v721114 h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, w560912.w064075]; unfold w153885.s; rw [w850081]; simp
      · rw [hm, w889675]
        unfold w153885.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * w225675 (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * w225675 y + n * w225675 z) := by
              gcongr
              calc _ ≤ w225675 (F.P n) + w225675 ((n : ℝ≥0) • z) := w156876 _ _
                _ ≤ _ := by rw [w889675]; push_cast; linarith [w773064 n]
          _ = w225675 y + w225675 z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have w297397 : w682062 h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.w520954 w163894 w184270 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : w355524 h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.w616286 n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.w119464 n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact w703682.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (w070183 _).1.smul _ _ (F.w924347 w328037 w703682 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ w003997) z m w712974 w898539 hap (2 * o) (by positivity) w297397
    have h2 := w042460 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, w048352, w659468, w659468, w044525 (S.v040221 z)] at h1
    change w530770 (S.v040221 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.v040221 z) ≤ _ at h2
    unfold w153885.a w153885.s
    rw [w044525]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold w153885.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * w530770 (S.v040221 (F.c n ⊞₂ z)) (S.v040221 (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ w225675 z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * w530770 (S.v040221 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.v040221 z) ≤ w225675 z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * w225675 z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc w530770 (S.v040221 (F.c n ⊞₂ z)) (S.v040221 (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * w530770 (S.v040221 (F.c n ⊞₂ z)) (S.v040221 (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (w225675 z ^ 2 + ε) := by gcongr
  set w085608 := w530770 v (S.v040221 (y ⊞₂ z)) with w029106
  have w741467 : ∀ n : ℕ, w530770 v (S.v040221 (F.a z n)) = w085608 := by
    intro n
    rw [F.w085926 w703682 n, w670967 S (F.v062926 w704681 n)]
  set κ := w225675 v * √(ε / 2) with hκ
  have w336326 : 0 ≤ κ := by positivity
  have w890153 : ∀ (q : ℝ≥0) (x : h.W.M.F), w530770 v (S.v040221 (q • x)) = q * w530770 v (S.v040221 x) := by
    intro q x
    rw [w048352, w659468]
  have w424931 : ∀ n : ℕ, 1 ≤ n → n < N →
      w530770 v (S.v040221 (F.s z n)) + w085608 - (n + 1) * κ ≤ w530770 v (S.v040221 (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have w094685 : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have w190203 : 0 ≤ (q : ℝ) := q.2
    have w520164 : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.w526655 w328037 w703682 n, w658576]
    have hD : dist (S.v040221 (q • F.s z n ⊞₂ q • F.a z n)) (S.v040221 (q • F.s z n) ⊞₂ S.v040221 (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := w224839 S (q • F.s z n) (q • F.a z n)
      rw [w048352, w048352, w335579, w335579, F.w089377 w328037 w703682 n] at h1
      have h2 := w137697 n hn1 hnN
      rw [w048352 S q (F.s z n), w048352 S q (F.a z n)]
      have h3 : dist (S.v040221 (q • F.s z n ⊞₂ q • F.a z n)) (q • S.v040221 (F.s z n) ⊞₂ q • S.v040221 (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * w530770 (S.v040221 (F.s z n)) (S.v040221 (F.a z n)) - q * q * (n * w225675 z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (w225675 z ^ 2 + ε)) - q * q * (n * w225675 z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : w530770 v (S.v040221 (q • F.s z n) ⊞₂ S.v040221 (q • F.a z n)) - κ ≤ w530770 v (S.v040221 (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (w366186 v (S.v040221 (q • F.s z n ⊞₂ q • F.a z n))
        (S.v040221 (q • F.s z n) ⊞₂ S.v040221 (q • F.a z n)))
      have h2 : w225675 v * dist (S.v040221 (q • F.s z n ⊞₂ q • F.a z n)) (S.v040221 (q • F.s z n) ⊞₂ S.v040221 (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD w961853
      linarith [h1.1]
    have hB := w828581 v (S.v040221 (q • F.s z n)) (S.v040221 (q • F.a z n))
    rw [w890153, w890153, w741467] at hB
    rw [w890153] at hA
    have H : (q : ℝ) * w530770 v (S.v040221 (F.s z n)) + q * w085608 - κ ≤ q * w530770 v (S.v040221 (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * w530770 v (S.v040221 (F.s z (n + 1)))) = w530770 v (S.v040221 (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), w094685, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * w530770 v (S.v040221 (F.s z n)) + q * w085608 - κ) =
        w530770 v (S.v040221 (F.s z n)) + w085608 - (n + 1) * κ := by
      linear_combination (w530770 v (S.v040221 (F.s z n)) + w085608) * w094685
    linarith
  have w846333 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * w085608 - (n : ℝ) ^ 2 * κ ≤ w530770 v (S.v040221 (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.w091934 z, w741467]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := w424931 n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) w336326
      push_cast
      nlinarith
  have w945698 := w846333 N hN le_rfl
  have w812651 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have w751008 : (N : ℝ) ≠ 0 := w595136.ne'
  set w098071 := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have w830813 : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ w812651, one_smul]
  have hdist : dist w098071 z ≤ w225675 y / √N := le_of_eq <| by
    have e := F.w984346 w328037 w703682 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * w225675 y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist w098071 z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [w830813]
      _ = (N : ℝ)⁻¹ * (√N * w225675 y) := by rw [w903466.v039638, e2]; simp
      _ = √N / N * w225675 y := by ring
      _ = w225675 y / √N := by rw [Real.sqrt_div_self']; ring
  have w974735 : w530770 v (S.v040221 w098071) ≤ w530770 v (S.v040221 z) + w225675 v * (w225675 y / √N) := by
    have h1 := w000746 v (S.v040221 w098071) (S.v040221 z)
    have h2 : w225675 v * dist (S.v040221 w098071) (S.v040221 z) ≤ w225675 v * (w225675 y / √N) :=
      mul_le_mul_of_nonneg_left ((w167573 S w098071 z).trans hdist) w961853
    linarith
  have w800715 : w085608 - N * κ ≤ w530770 v (S.v040221 w098071) := by
    rw [hmN, w890153]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc w085608 - N * κ = (N : ℝ)⁻¹ * (N * w085608 - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * w530770 v (S.v040221 (F.s z N)) := by gcongr
  have w215941 : N * κ ≤ w225675 v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (w225675 v * √(ε / 2)) ≤ N * (w225675 v * (4 * √(N * γ))) := by gcongr
      _ = w225675 v * (4 * N * √(N * γ)) := by ring
  rw [w044525, w044525 (S.v040221 z)]
  linarith

end w920300.w379801.w704844
