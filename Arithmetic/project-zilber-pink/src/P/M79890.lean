module
public import P.M92860
public import P.M24775

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w865716.w667124
open w357961 w357961.w080701 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {G : w865716 (w.v072991 1) w.w809109}
  {c : ℕ} {sc : w816080} {g : w566519} {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

namespace w480313

variable (G) in
theorem v417302 : 0 < G.S * G.u * G.B₀ * G.w005243 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.w892916)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem w738351 : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (v417302 G))

variable (w) in
theorem v304463 : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.v072991 1).index_nonempty)

theorem w110082 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (w738351 G)).trans hF.size_le

theorem w205747 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.w005243) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := by exact_mod_cast v417302 G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact w110082 hF hm

theorem w428802 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.w005243) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := w110082 hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem w877953 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := w110082 hF (by
        nlinarith [v304463 w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (v304463 w))])

variable (G) in
theorem w384891 : G.w005243 ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.w809109 ^ 4 * G.w212115 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.w992280
  have h3 : (G.w005243 : ℝ) ≤ w.w809109 ^ 4 * G.w212115 * (G.w005243 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.w761746

variable (G) in
theorem w866342 (a : ℕ) : G.B₀ ≤ G.w990750 a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem w407585 (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem w178039 (a : ℕ) : G.w990750 a ≤ G.S * G.u * G.B₀ * G.w005243 := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.w990750 a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem w910337 (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.w005243 := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem w881899 : G.w005243 ≤ G.S * G.u * G.B₀ * G.w005243 :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.w892916)

variable (G) in
theorem w022014 : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem w599315 (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.w005243 := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.w473216
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.w892916
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem w012137 : G.w212115 ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.w992280) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem w879285 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem w844051 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end w480313

open w480313 in
theorem w861353 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (w456020 G k γ : ℝ) := by
  refine hF.w627466.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (w384891 G).trans (w866342 G a)
  · exact (w384891 G).trans (w407585 G _)

open w480313 in
theorem w957744 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (w786284 G k γ : ℝ) := by
  refine hF.w627466.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (w384891 G).trans (w866342 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show w786284 G k (.inr j) = G.w990750 (k + 1 + j) from if_pos h]
      exact (w384891 G).trans (w866342 G _)
    · rw [show w786284 G k (.inr j) = G.w005243 from if_neg h]

open w480313 in
theorem w773815 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (w456020 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact w428802 hF (NeZero.pos _) (w178039 G a)
  · exact w428802 hF (NeZero.pos _) (w910337 G _)

open w480313 in
theorem w319517 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (w786284 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact w428802 hF (NeZero.pos _) (w178039 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show w786284 G k (.inr j) = G.w990750 (k + 1 + j) from if_pos h]
      exact w428802 hF (NeZero.pos _) (w178039 G _)
    · rw [show w786284 G k (.inr j) = G.w005243 from if_neg h]
      exact w428802 hF (NeZero.pos _) (w881899 G)

open w480313 in
theorem w608596 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.w990750 k) ≤ sc.T :=
  w428802 hF (NeZero.pos _) (w178039 G k)

open w480313 in
theorem w419514 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (w502714 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (w060026 G k)).trans (w205747 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open w480313 in
theorem w552839 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (w884313 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (w605858 G k)).trans (w205747 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open w480313 in
theorem w981308 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (w456020 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.w990750 k := by
  have hN : G.w990750 k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (w456020 G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.w990192 (Nat.cast_nonneg _)
    _ = G.w990750 k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open w480313 in
theorem w497764 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (w786284 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.w990750 k := by
  have hq := G.q₀.2.pos
  have key : w786284 G k (.inr j) * G.u ≤ G.w990750 k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show w786284 G k (.inr j) = G.w990750 (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show w786284 G k (.inr j) = G.w005243 from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.w005243 * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (w384891 G) le_rfl
        _ = G.w990750 k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (w786284 G k (.inr j) : ℝ) * sc.T ^ c ≤ (w786284 G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.w990192 (Nat.cast_nonneg _)
    _ ≤ G.w990750 k := by exact_mod_cast key

theorem w076544 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.w432583
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem w740550 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (w480313.v304463 w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := w076544 hF

open w480313 in
theorem w301718 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact w877953 hF (Nat.cast_nonneg _) (by exact_mod_cast w599315 G (by omega))

open w480313 in
theorem w510829 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.w212115 := by
    split_ifs
    · exact G.w671160 k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.w212115 * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.w671160 k) hc1 (by positivity) (zero_le_one.trans G.w992280)
        _ = G.w212115 := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine w877953 hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (w599315 G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (w022014 G)
  linarith [w012137 G]

theorem w104963 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, w480313.w879285, add_zero, Real.log_one]
  exact w480313.w844051 hF

end w883580.Field.w865716.w667124
