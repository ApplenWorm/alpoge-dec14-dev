import P.M93495

set_option autoImplicit false
noncomputable section
namespace w228282.w205746.I
open Matrix Complex w228282.w642562
open w230523 (v407895 w011396 v099498 w062698 w385834 w971331 w755921)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := v558972 ν (a⁻¹ • v510590 E θ N P)

theorem v807956 (tr : w975152) (w419095 : w375444) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, w385834 E J θ → w971331 g E θ → w070671 θ → 0 < H →
    v510590 E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, w793557 ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * v558972 ν ![1, 1 / 2] ^ g * v558972 ν (w022064 (v510590 E θ (4 * H) 0)) →
      w = wt ν E θ (v510590 E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ w011396 m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, w011396, mul_comm]
  have s := w419095 ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, w624511, w886459⟩ : ∃ φ ψ, w812906 (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * v558972 ν ![1, 1 / 2] ^ g) (v558972 ν (w022064 (v510590 E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((v510590 E θ (4 * H) 0 c₀)⁻¹ * w062698 E (v099498 (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (v558972 ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, v184954, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show v099498 (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = v099498 (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [v099498]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [v184954, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, w823203, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 w823203
  refine ⟨by simpa [w624511, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [w624511, Nat.cast_smul_eq_nsmul] using (w823203 (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (w539718 fun c => (w886459 _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, w624511] at b
  simpa using a.trans b

theorem w512574 (T : w385834 E J θ) (nz : w070671 θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : v510590 E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := w601138 T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [w875652 (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show v099498 2 _ = w755921 c from
    funext fun i => by simp [v099498, w755921]] at this
  exact mul_ne_zero (w335586 _) hc this

theorem w395087 (h1 : v998734) {x : κ → ℂ} (h : w851393 x) (h0 : 0 ≤ w958879 x) :
    w851393 (w022064 x) ∧ w958879 (w022064 x) ≤ Fintype.card κ * w958879 x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (w047995 h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • w022064 x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, w625244]
    refine w539718 fun p => ?_
    by_cases z : x p.2 = 0
    · simp [w022064, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, w022064, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => w393342 ν x l) (w393342 ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem w524889 (h1 : v998734) {x : κ → ℂ} (h : w851393 x) : w851393 ![(1 : ℂ), 1 / 2] ∧ w958879 ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (w047995 h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [w625244, pow_zero, pow_one, mul_one]
    exact w539718 (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem v259879 (h0 : v019152) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (w253539 : y ≠ 0)
    (h : w851393 fun p : κ × κ' => x p.1 * y p.2) : w851393 x ∧ w851393 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w253539
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨w253539, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem w355248 : w057381 := by
  rintro h0 h1 tr w419095 nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := v807956 (ι := ι) tr w419095
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (w047995 a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ w958879 (v510590 E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := w395087 h1 a0 p0
  obtain ⟨w080042, w773159⟩ := w524889 h1 a0
  obtain ⟨w126696, w884570⟩ := (h1.2.1 _ _ w080042).2 g
  obtain ⟨w597132, w969214⟩ := h1.2.2 _ _ _ _ w126696 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, w793557 ν t → v558972 ν x ≤ (t ^ 2 ^ Fintype.card ι *
        v558972 ν ![1, 1 / 2] ^ g * v558972 ν (w022064 (v510590 E θ (4 * H) 0))) ^ k * v558972 ν y) → w851393 y → x ≠ 0 → w851393 x ∧ w958879 x ≤ w958879 y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (w958879 (v510590 E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨w747348, w583709⟩ := (h1.2.1 _ _ w597132).2 k
      obtain ⟨w462446, w810668⟩ := h1.2.2 _ _ _ _ w747348 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 w462446 x0).imp_right fun b => b.trans ?_
      · rw [w444673, w625244, w444673, w625244, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [w810668, w583709, w969214, w884570, Nat.cast_mul, add_comm _ (w958879 y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg w773159).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, w851393 ((v510590 E θ (4 * H) 0 c₀)⁻¹ • v510590 E θ N P) → w851393 (v510590 E θ N P) := fun h =>
    smul_inv_smul₀ s0 (v510590 E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : w851393 (v510590 E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (w512574 T nz (N := N) h h2 P)
  have w809400 := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have w408590 : ∀ P Q, (fun p : _ × _ => ((v510590 E θ (4 * H) 0 c₀)⁻¹ • v510590 E θ (4 * H) P) p.1 *
      ((v510590 E θ (4 * H) 0 c₀)⁻¹ • v510590 E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (w809400 P)).elim fun i hi =>
    (Function.ne_iff.1 (w809400 Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have w951349 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : w851393 (v510590 E θ (4 * H) P)) (b : w851393 (v510590 E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [w444673, w625244, w444673]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (w408590 (P + Q) (P - Q))
  have pm := fun P Q a b => (v259879 h0 (w809400 _) (w809400 _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | w851393 (v510590 E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨w809400 _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (w510856 fun c => ?_)).2 a0 (w512574 T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [w625244]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (w951349 _ (w809400 _))).1).2 i j
  · obtain ⟨z, d, w617143, k⟩ := w601138 T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := w230523.D.w897423 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, w981806] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, w617143, mul_one]), ?_⟩
    rw [mul_assoc, ← k, w989142, w398467 M0, v510590, w062698, w062698, add_comm (w011396 a)]
    simp [v407895, w849857]
  · rintro _ w314287 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right w314287 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne w314287 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, w485701⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have w531433 := ((h1.2.1 _ _ d1).2 2).2
    have w644158 := (pr P Q a b).2
    have w933416 := (key (fun Γ _ ν t p => by
      rw [w444673, w625244, w444673]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (w951349 2 (w408590 P Q))).2
    rw [w531433, d2, w485701, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at w644158 w933416
    exact abs_le.2 ⟨by linarith, by linarith⟩

end w228282.w205746.I
