import P.M89658
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField

variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w288129 (hN : L.v502187) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.w883062.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold w140411.κ₁
  exact ⟨add_nonneg L.S.w963999 (by positivity), by linarith⟩

private theorem w615555 (hN : L.v502187) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨w532320, w578897⟩ := w288129 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.w883062.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.w883062.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have w721042 : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have w015004 : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ w721042 (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have w513829 : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have w767044 : 0 ≤ L.h := by
    unfold w140411.h
    exact div_nonneg (mul_nonneg hl w513829) (by positivity)
  refine ⟨w767044, ?_, ?_⟩
  · unfold w140411.h
    rw [le_div_iff₀ w015004]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have w420040 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold w140411.h
      exact div_le_self (by positivity) (one_le_pow₀ w721042)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl w513829) (by linarith)
    unfold w140411.top
    nlinarith

private theorem w915628 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ w140411.v490912 z ∧ Real.log (w140411.v490912 z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (w140411.v490912 z) + 1 ∧ 0 ≤ Real.log (w140411.v490912 z) ∧
      (w140411.v490912 z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ w140411.v490912 z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ w140411.v490912 z := by exact_mod_cast hu
  have hle : (w140411.v490912 z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < w140411.v490912 z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (w140411.v490912 z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * w140411.v490912 z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem w550964 (P : A.w682678) : w999350 P (fun _ _ : Unit => (1 : A.v129527)) := by
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem w461420 (hN : L.v502187) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (w619423 : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.v364617 z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.w883062.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, w619423, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem w619966 {j : Fin n} (q : Bool × Fin n) : w685963 j q ≤ 1 := by
  unfold w685963
  split_ifs <;> simp

private theorem w702850 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (w525050 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right w525050 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have w911673 : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul w525050 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem w012864 (w832024 : w777329) (w105017 : w700974) (hN : L.v502187) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (w922789 w910328 : 𝒜 → ℝ) (w : 𝒜 → A.v129527) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (w112801 : L.v364617 (Sum.elim w922789 w910328) (w272303 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift w922789 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift w910328 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim w922789 w910328) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (w685963 j)
      (D + D') (c + c' + 1) := by
  have hS := w105017 L hN w922789 w910328 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' w112801 hX hY
  have h1 := (((w832024 L hN).2 (Sum.elim w922789 w910328) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [w272303, w685963, Pi.single_apply]

private theorem w780423 (w832024 : w777329) (w898944 : w485928) (hN : L.v502187)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (w922789 w910328 : 𝒜 → ℝ) (w : 𝒜 → A.v129527) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (w112801 : L.v364617 (Sum.elim w922789 w910328)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        w685963 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (w922789 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (w910328 i₀))
    (h : L.Lift (Sum.elim w922789 w910328)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.v129527) * w l)) (w685963 j) D c) :
    L.Lift (Sum.elim w922789 w910328) (fun _ : Unit => Sum.elim w fun l => (u : A.v129527) * w l)
      (fun q => w685963 j (false, q.2)) D (c + 1) := by
  have h1 := (((w832024 L hN).2 (Sum.elim w922789 w910328) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.v129527) w) (Sum.elim w fun l => (u : A.v129527) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.v129527) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.v129527) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have w557112 : (Matrix.of fun β β' : Unit => v489398 (fun _ : Unit => Sum.elim (0 : 𝒜 → A.v129527) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [v489398, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine w898944 L hN (Sum.elim w922789 w910328) (fun _ : Unit => Sum.elim w fun l => (u : A.v129527) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      w685963 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c w112801 ?_ ?_ (by rw [w557112]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.w883062.1
  · intro α β
    simp [v489398, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [w557112]
    simp only [w370835, v023688, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem w038735 : w110447 := by
  intro w832024 w105017 w574942 w898944 w502618 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.w883062.1) hN.size.2.2.2
  have w333658 : 0 ≤ z := by linarith
  obtain ⟨hu1, w510495, w523043, w289781, w219420⟩ := w915628 w333658
  generalize w140411.v490912 z = u at hY hu1 w510495 w523043 w289781 w219420
  obtain ⟨w532320, -⟩ := w288129 hN
  obtain ⟨w767044, w420040, w004599⟩ := w615555 hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨w137697, htop⟩ := w702850 w532320 hj0 hjn (by linarith) w510495 w523043 w333658 hzJ w420040 w004599
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have w008639 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 w532320) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg w532320 w289781
  have w107008 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.v129527))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((w832024 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.v129527))).1 w550964
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((w832024 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have w619423 : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := w012864 w832024 w105017 hN _ _ (fun _ : Unit => (1 : A.v129527)) j _ _ c c' hD0 w008639
    (w461420 hN _ _ _ _ hcard w619423 (by
      rintro ⟨(_ | _), k⟩ <;> simp only [w272303, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX w107008
  have w965514 := w574942 L hN _ _ (fun _ : Unit => (1 : A.v129527)) j u _ (c + c' + 1)
    (w461420 hN _ _ _ _ hcard w619423 w619966 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have w907243 := w780423 w832024 w898944 hN _ _ (fun _ : Unit => (1 : A.v129527)) () rfl j u _
    (c + c' + 1 + 1) (w461420 hN _ _ _ _ hcard w619423 (fun q => w619966 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) w965514
  have w577635 := w502618 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.v129527)) _ u _
    (c + c' + 1 + 1 + 1)
    (w461420 hN _ _ _ _ hcard w619423 (fun q => w619966 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) w907243
  have hfin := (((w832024 L hN).2 _ _).2 _ _ _ w577635).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [w685963, Pi.single_apply]

end w439130.w906888.w682013.v992012

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (v405171)
open w439130.G (w036615 w536022)

namespace w695697
variable {A : v166225} {n : ℕ} (K : v479324 A n)

theorem w758218 (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [v479324.row, K.w588876]

theorem w461304 {σ : Type} [DecidableEq σ] [v190655 σ] (α γ : σ) :
    K.w581994 σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [v479324.w581994]
  split_ifs <;> simp [w758218]

theorem w649842 {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] (α : σ) (v : σ × K.C → ℤ) :
    v489398 (K.w581994 σ) α v = ∑ I, K.row (v190655.int α) I * (v (α, I) : A.v129527) := by
  simp only [v489398, v479324.w581994, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem w025418 {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] {α : σ}
    (h : v190655.int α = true) (v : σ × K.C → ℤ) : v489398 (K.w581994 σ) α v = v (α, ∅) := by
  simp [w649842, v479324.row, h]

theorem w972684 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    v489398 (w025540 top bot e w) α v = v489398 w α v + ∑ β with top β = α, e β * v489398 w (bot β) v := by
  simp only [v489398, w025540, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem w405078 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : w759218 top bot c v l = v l := by
  simp [w759218, h]

theorem w393734 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    w759218 top bot c' (w759218 top bot c v) = w759218 top bot (c + c') v := by
  funext l
  simp only [w759218, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem w051061 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : w759218 top bot 0 v = v := by
  funext l
  simp [w759218]

theorem w980524 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : w446596 (w759218 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨w759218 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [w759218, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [w393734 h, neg_add_cancel, w051061]

theorem v934686 {σ B : Type} [v190655 σ] {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] {B : Type} [Fintype B]

theorem w399688 {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : v489398 (K.w581994 σ) α (w759218 top bot c v) =
      v489398 (K.w581994 σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.v129527) := by
  rw [w649842, w649842]
  simp only [w759218, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [v479324.val, Finset.sum_mul, v479324.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem w527182 {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.v129527) : w673423 (w759218 top bot c) (w025540 top bot e (K.w581994 σ))
      (w025540 top bot (fun β => e β + K.val (c β)) (K.w581994 σ)) := by
  refine ⟨w980524 (v934686 hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), v489398 (K.w581994 σ) (bot β) u = u (bot β, ∅) :=
    fun β u => w025418 K (hk β).2 u
  have hs : ∀ β, w759218 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    w405078 top bot c v fun β' => v934686 hk β' β
  rw [w972684, w972684, w399688 K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [v190655 σ] in
theorem w368064 {𝒜 : Type} (P : A.w682678) (w : σ → 𝒜 → A.v129527)
    (h : ∀ g : σ → w357961.w080701.w702044 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    w999350 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem w880839 {σ : Type} [Finite σ] [DecidableEq σ] [v190655 σ] {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (e : B → A.v129527) (P : A.w682678) :
    w999350 P (w025540 top bot e (K.w581994 σ)) := by
  have hbot : ∀ (β : B) (γ : σ), v190655.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), v190655.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine w368064 P _ fun g hg => ?_
  have h1 : ∀ γ, v190655.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [w025540, w461304, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : v190655.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [w025540, w461304, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : v190655.int α
    · simp [h1 α hα']
    · simp [w025540, w461304, Ne.symm hα, htop _ α hα']
  · simp

theorem w017740 : w794169 K σ where
  frame P := by
    refine w368064 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [w461304, Ne.symm hα]) (by simp)] at this
    simpa [w461304] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change v489398 (K.w581994 σ) (f β) v = _
    rw [w649842, w649842, hk]
    rfl
  add α γ u w713276 hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨w038678 (w137006 α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [w038678, w137006, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [w038678, w137006, Function.update_apply, w713276.symm]
      · simp [w038678, w137006, Function.update_apply, h1]
    · simp only [w972684, w649842]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, w038678, w137006,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [w038678, w137006, hβ, Ne.symm hβ]
  w381272 top bot c hsep := by
    refine ⟨fun v => ?_, w980524 (fun β β' => hsep.2 β β') c, fun hk e => w527182 K hk c e⟩
    rw [w393734 (fun β β' => hsep.2 β β'), add_neg_cancel, w051061]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem w430177 (z : ι → K.C → ℤ) : w346892 K dep z = w025540 (fun β : w036615 dep => ((β, false) : w536022 dep))
    (fun β => (β, true)) (fun β => K.val (z (w439130.G.w036615.v153197 β))) (K.w581994 (w536022 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [w346892, w439130.G.v099498, w025540]

theorem v854966 (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [v479324.val, add_mul, Finset.sum_add_distrib]

end w695697

open w695697 in
theorem w834412 : w792468 := by
  intro A n K
  refine ⟨fun σ _ _ _ => w017740 K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : w036615 dep, v190655.int (((β, false) : w536022 dep)) = false ∧
      v190655.int (((β, true) : w536022 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := v934686 hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, w430177 K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [w346892, w439130.G.v099498, v479324.val]
  · funext v l
    simp [w093002, w759218]
  · simp only [w093002]
    rw [w393734 hsep]
    have h0 : ((fun β : w036615 dep => z (w439130.G.w036615.v153197 β)) + fun β => (-z) (w439130.G.w036615.v153197 β)) = 0 := by
      funext β I
      simp
    rw [h0, w051061]
  · have he : (fun β : w036615 dep => K.val ((z' + z) (w439130.G.w036615.v153197 β))) =
        fun β => K.val (z' (w439130.G.w036615.v153197 β)) + K.val (z (w439130.G.w036615.v153197 β)) := by
      funext β
      rw [Pi.add_apply, v854966]
    rw [w430177, w430177, he]
    exact w527182 K hk _ _
  · rw [w430177]
    exact w880839 K hk _ P

end w439130.w906888.w682013.v992012

end

end
