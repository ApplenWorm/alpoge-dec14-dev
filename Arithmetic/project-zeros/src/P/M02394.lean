module

public import P.M11702
public import P.M91504
public import P.M09036
public import P.M19991
public import P.M90437
public import P.M83736
public import P.M89077
public import P.M93060
public import P.M56492
public import P.M10674
public import P.M59505
public import P.M74183
public import P.M17797

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w481474
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w417064 (E : w541013 L) (f : w263970 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    w273061 E f A τ j ≤ f τ j := by
  unfold w273061
  split_ifs <;> omega

theorem w659389 (E : w541013 L) (f : w263970 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.v333875 (w273061 E f A) + E.v333875 (w219555 E f V) ≤ E.v333875 f := by
  unfold w541013.v333875 w219555 w273061
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem w370172 (E : w541013 L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.v886155 m r q) : E.v886155 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem w276206 (E : w541013 L) {q : ℕ} [NeZero q] {X : w131897 → w778835 E.w.D q} (hX : w369767 X) :
    E.w295295 (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : w778835 E.w.D q ≃ (Option Empty → w778835 E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact w063112.w523873 hX e

theorem w266992 : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem w357385 (E : w541013 L) (a : w354910 L) (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q) :
    E.w158919 (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.w293067 a q X := by
  unfold w541013.w158919 w381257
  rw [w266992, Finset.toList_singleton]
  simp [w903466.w360789]

theorem w798796 (E : w541013 L) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : w354910.w662836 E.g m a) (hq : w668408 E.w E.sc m q) (hX : w369767 X) :
    (E.ℛ.w293067 a q X).v463997 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem w577533 (E : w541013 L) {y : E.w.W.M.F} (h : y.v463997 = 0) : y.w219048 = y := by
  unfold w560912.w219048
  rw [h, neg_zero]
  exact w560912.w352774 y

open Classical in
theorem w489858 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (v : w556548 L) (f : w263970 L) (X : w131897 → w778835 E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → w354910.w662836 E.g m (E.w740982 v) →
      (∀ τ j μ, E.w740982 v τ j μ ≤ E.v500975 f τ j μ) → w668408 E.w E.sc m q → E.v886155 m (E.v333875 f) q → w369767 X →
      dist (E.v153280 (E.w740982 v) q X) (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := w920300.w541013.w698996 hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X w400513 w677183 hmn hf hon hle hadm w910240 hX
  have w371426 : E.v364617 c₁ := w541013.v364617.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.w229224 := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.w229224 := by omega
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ w081952 (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ w081952 (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.w654594.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ w019127.le hZT _)
  have w577631 : ∀ a : w354910 L, w354910.w662836 E.g m a → w733139 E.w E.sc E.w229224 E.B m a :=
    fun a ha => ⟨w400513, hmn, E.g, E.w654594, E.w989337, ha⟩
  have w768248 : ∀ s, w354910.w662836 E.g m (E.w740982 (w418194 E v s)) := fun s => w457022 E hon s
  have w928048 : ∀ V, w354910.w662836 E.g m (E.w740982 (E.w336639 v V)) := by
    intro V
    rw [← w648636]
    exact w457022 E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.v153280 (E.w740982 (w418194 E v (insert V s))) q X) (E.v153280 (E.w740982 (E.w336639 v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.v153280 (E.w740982 (w418194 E v s)) q X) Y := by
    intro s V hV Y
    have hab : w354910.w662836 E.g m (E.w740982 (w418194 E v s) + E.w740982 (E.w336639 v V)) := by
      rw [← w757709 E v hV]
      exact w768248 _
    rw [w757709 E v hV]
    set a := E.w740982 (w418194 E v s) with w112074
    set b := E.w740982 (E.w336639 v V) with w749989
    have hA : w354910.w662836 E.g m a := w768248 s
    have hB : w354910.w662836 E.g m b := w928048 V
    set w680947 := E.ℛ.w293067 a q X with hya
    set yb := E.ℛ.w293067 b q X with hyb
    have h1 : dist (E.S.v040221 (E.ℛ.w293067 (a + b) q X)) (E.S.v040221 (w680947 ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.w429674 _ _) ?_
      refine le_trans (v476373.w227720.w830214 E.ℛ hc1 (w577631 a hA) (w577631 b hB) (w577631 _ hab) hadm hX) ?_
      nlinarith
    have hca : w680947.w219048 = w680947 := w577533 E (w798796 E w400513 hmn hA hadm hX)
    have hcb : yb.w219048 = yb := w577533 E (w798796 E w400513 hmn hB hadm hX)
    have w845955 : (E.S.res.w420401 w680947).w219048 = E.S.res.w420401 w680947 := by rw [← E.S.res.w767305, hca]
    have w064796 : (E.S.res.w420401 yb).w219048 = E.S.res.w420401 yb := by rw [← E.S.res.w767305, hcb]
    have w046396 : dist (E.S.v040221 (w680947 ⊞₂ yb)) (E.S.v040221 w680947 ⊞₂ E.S.v040221 yb) ^ 2 ≤
        2 * (w530770 (E.S.v040221 w680947) (E.S.v040221 yb) - w530770 w680947 yb) := by
      have h := w920300.w379801.w241890 E.S.res w680947 yb
      rw [w845955, w064796, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 w680947 yb :=
      v476373.w874615.w389633 E.ℛ hc1 (w577631 a hA) (w577631 b hB) hadm hadm hX hX
    have w446516 := w659389 E f hV
    have w934531 : ((E.v333875 (w273061 E f s) + E.v333875 (w219555 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := w754256 E w677183 hf
      have h4 : ((E.v333875 (w273061 E f s) + E.v333875 (w219555 E f V) : ℕ) : ℝ) ≤ (E.v333875 f : ℝ) := by
        exact_mod_cast w446516
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have w361782 : E.v886155 m (E.v333875 (w273061 E f s) + E.v333875 (w219555 E f V)) q := w370172 E w446516 w910240
    have w513829 := w276206 E hX
    have hpr : ∀ i : Option Empty,
        v780494 (fun ω => E.v163401 (E.v333875 (w273061 E f s) + E.v333875 (w219555 E f V)) ((fun _ => X) i) ω ≠
          E.w943211 1 (E.v333875 (w273061 E f s) + E.v333875 (w219555 E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [w063112.w030168]
      · have := E.sc.w282656
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [w541013.w943211, w266992, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have w035326 : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.v500975 (w219555 E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [w749989]
      rw [← w648636]
      exact w072593 E hle {V} τ j μ'
    have ho := hc₁ E w371426 (μ := Empty) m (w273061 E f s) (w219555 E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) w400513 w677183 hmn
      (fun τ j => (w417064 E f s τ j).trans (hf τ j)) (fun τ j => (w417064 E f {V} τ j).trans (hf τ j))
      (w338441 E f f hV) w934531 (fun _ => ⟨w400513, hmn, w677183, hA, hadm⟩) (fun _ => ⟨w400513, hmn, w677183, hB, hadm⟩)
      (fun _ => w072593 E hle s) w035326 (fun _ => w361782) (fun _ => w361782) w513829 w513829 hpr
    rw [w357385, w357385, ← hx2] at ho
    have h2 : dist (E.S.v040221 (w680947 ⊞₂ yb)) (E.S.v040221 w680947 ⊞₂ E.S.v040221 yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.v040221 (w680947 ⊞₂ yb)) (y := E.S.v040221 w680947 ⊞₂ E.S.v040221 yb)
      nlinarith
    have h3 : dist (E.S.v040221 w680947 ⊞₂ E.S.v040221 yb) (E.S.v040221 yb ⊞₂ Y) ≤ dist (E.S.v040221 w680947) Y := by
      rw [w903466.w661912 (E.S.v040221 yb) Y]
      have h := w903466.w933315 (E.S.v040221 w680947) (E.S.v040221 yb) Y (E.S.v040221 yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.v040221 (E.ℛ.w293067 (a + b) q X)) (E.S.v040221 (w680947 ⊞₂ yb))
      (E.S.v040221 w680947 ⊞₂ E.S.v040221 yb) (E.S.v040221 yb ⊞₂ Y)
    show dist (E.S.v040221 (E.ℛ.w293067 (a + b) q X)) (E.S.v040221 yb ⊞₂ Y) ≤ 3 * x + dist (E.S.v040221 w680947) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.v153280 (E.w740982 (w418194 E v l.toFinset)) q X)
          ((l.map fun V => E.v153280 (E.w740982 (E.w336639 v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.w740982 (w418194 E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [w541013.w740982, w418194]
      rw [h0]
      show dist (E.S.res.w420401 (E.ℛ.w293067 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.w194888 0).2
      unfold w903466.w225675 at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.v153280 (E.w740982 (E.w336639 v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.v908082.toList E.v908082.nodup_toList
  rw [Finset.toList_toFinset, w751006, Finset.length_toList] at hfin
  have hcard := w461517 E
  have w539228 : dist (E.v153280 (E.w740982 v) q X) (w381257 E.v908082 fun V => E.v153280 (E.w740982 (E.w336639 v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans w539228 ?_
  have w806963 : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have w739600 : 3 / E.Z ≤ 1 := by
    rw [div_le_one w019127]
    linarith [E.w472339]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right w739600 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end w920300.w541013.w481474

end

