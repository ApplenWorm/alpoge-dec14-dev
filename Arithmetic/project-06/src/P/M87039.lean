import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012

variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w359590 (hU : L.v502187) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  linarith [hU.size.2.2.2]

private theorem w470778 (hU : L.v502187) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.w883062.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := w359590 hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem w942303 (hU : L.v502187) : 0 ≤ L.w630835 := by
  unfold w140411.w630835
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [w470778 hU])) (Nat.cast_nonneg _)

private theorem w461420 (hU : L.v502187) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (w619423 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.v364617 z a (L.S.κ * D + k' * L.w630835) k := by
  refine ⟨hcard, w619423, ha, ?_, hk⟩
  have w011666 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have w513829 := w470778 hU
  have w336326 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have w545186 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w336326 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.w630835 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold w140411.w630835
    have w313145 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ w545186 w313145.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold w140411.top
  nlinarith [mul_le_mul_of_nonneg_left w011666 hl]

private theorem w464122 (order : w566316) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (w308158 (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem w550964 (P : A.w682678) : w999350 P (fun _ _ : Unit => (1 : A.v129527)) := by
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem w899899 (j : Fin n) :
    w308158 (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [w308158]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [w308158, h', h]

private theorem w977110 (basic : w777329) (w874800 : w684710) (hU : L.v502187)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.w564828 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.v129527)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (w874800 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.v129527)) (fun _ => 0) 0 0).1
        w550964
    exact ((w874800 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := w359590 hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← w899899] at hl
    unfold w140411.w564828
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := w942303 hU
    push_cast
    linarith

private theorem w464115 (basic : w777329) (w874800 : w684710) (hU : L.v502187)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.v129527) (hδ : δ ≠ 0)
    (w463900 : w370835 δ ≤ L.J) :
    L.w564828 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := w977110 basic w874800 hU hB m hm
  have hx := w359590 hU
  have w557112 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((w874800 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [w557112]; exact hδ) (by rw [w557112]; exact w463900)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.v129527)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem w228517 : w586112 := by
  intro house basic w851371 order w727026 w464261 w874800 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh w722820 w594193 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := w359590 hU
  have w513829 := w470778 hU
  have w597482 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) w722820
  have w463900 : w370835 δ ≤ L.J := (house δ δ).2.1.trans hlh
  have w810971 := hR.w361913
  have hW := w464115 basic w874800 hU hB (by omega) m hmn δ hδ w463900
  have w619423 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.w641148 l
    · change L.x ≤ 3 * L.x
      linarith
  have w889731 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have w521152 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have w828175 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have w112801 : L.v364617 (Sum.elim z fun _ : Unit => 3 * L.x) (w308158 (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.w630835) (c + 2) :=
    w461420 hU _ _ _ _ _ (by omega) w619423 (w464122 order _ w521152 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have w209319 := ((w874800 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 w112801 hW
  have w495259 : L.w492574 (Sum.elim z fun _ : Unit => 3 * L.x) (w286084 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine w727026 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, w203289, w392273⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact w203289 l
    · rw [w392273 β]
      simp
  have w080981 : L.w111917 (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨w889731, w619423, w521152, w828175, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := w464261 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (w286084 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) w080981 hm1 w495259
    w722820 w594193 w209319
  have hrows : (w286084 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => w286084 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold w140411.w564828 at hg
  rw [hrows] at hg
  have w557112 : (Matrix.of fun b b' : Unit => v489398 (fun b => w286084 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, v489398, Fintype.sum_sum_type, w286084]
  have w221939 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have w296985 := w461420 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (w308158 (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) w619423
    (w464122 order _ (fun β => w521152 _) w221939) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := w851371 L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => w286084 w (fun _ _ : Unit => δ) (Sum.inr b))
    (w308158 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ w296985 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [v489398, Fintype.sum_sum_type, w286084])
    (by rw [w557112]; exact hδ)
    (by rw [w557112]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      w308158 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = w308158 (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [w308158]
    · simp [w308158, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.w564828 (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold w140411.w564828
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := w942303 hU
    push_cast
    linarith
  have w500772 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have w040527 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((w874800 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [v489398, Fintype.sum_sum_type, w286084]) w619423 (by omega) w500772
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end w439130.w906888.w682013.v992012
