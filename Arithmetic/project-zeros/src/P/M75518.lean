module
public import P.M31606
public import P.M44890
public import P.M46844
public import P.M49100
public import P.M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v468098.v811615

open Classical

private def w655450 {Φ : Type} {r h₀ : ℕ} (x : w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * w021946 (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def w253430 (Φ : Type) (r h₀ : ℕ) :
    w949598 Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : w386538 Φ (1 / 20) r × Fin (2 ^ h₀) // w655450 x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : w857495 (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def w044552 (Φ : Type) (r h₀ : ℕ) :
    (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : w386538 Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ w655450 x} ≃
      w386538 Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (w253430 Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl w655450)

private theorem w880703 {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η) (w044552 Φ r h₀ (Sum.inl a))) =
      w323308 r (w634396 η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [w692482 hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [w508161, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem w751271 (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (w754179 : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast w754179
  have hW : (w021946 (1 / 20) r / 400 : ℕ) ≤ w021946 (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (w021946 (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → w857495 (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ w021946 (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((w021946 (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (w021946 (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * w021946 (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : w857495 (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : w021946 (1 / 20) r + 1 ≤ 400 * (w021946 (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have w137697 : (w021946 (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (w857495 (1 / 20) r h₀) :=
    calc (w021946 (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (w021946 (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((w021946 (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (w857495 (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have w541066 : 0 < Fintype.card (w857495 (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have w083233 : Fintype.card Φ * (r + 1) * (w021946 (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (w857495 (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (w021946 (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((w021946 (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (w857495 (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ w137697
      _ = 640000 * (Fintype.card Φ * Fintype.card (w857495 (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast w083233

private theorem w890455 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : v568754 w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := w357961.w080701.w945056 (Box q) ∅
  have h1 := s.w305471 E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem w008671 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → w189047} {qs : ℕ} [NeZero qs]
    {y : w889322 w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : w648824.w841544 sc) (hS : w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (w034648 : ∀ α, (P α).v364617 m k₀ k₁) (w908310 : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : w648824.w974681 sc (w858600 h η P) y lo U δ) : 0 ≤ δ := by
  have w754179 : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans w754179 hT.1
  have w735590 : 0 < sc.T := by linarith
  have w154330 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have w284325 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with w686030
  have w146387 : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have w332728 : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) w146387
  have : NeZero Q₀ := ⟨by exact_mod_cast w332728.ne'⟩
  have w376242 : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have w239942 : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) w146387
  have w667311 : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log w332728 w376242
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have w619423 : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have w463900 : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr w463900
      _ ≤ Q₀ := w146387
  have w888618 : lo ≤ Real.log Q₀ := (le_max_left _ _).trans w239942
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.w514595 sc Q₀ (w858600 h η P α) := fun α =>
    Classical.choice ((hS (P α) (w034648 α)).1 Q₀ w888618 hU')
  have w649543 := hA (fun _ => Q₀) (fun _ => w619423) (fun _ => ⟨w888618, w667311⟩) J
  obtain ⟨E, -, -, hE, -⟩ := w357961.w080701.w945056 ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := w649543.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem w746237 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ w480636 : ℝ},
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η) α).v364617 r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : v568754 w sc h η (w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : v568754 w sc h η (w323308 r (w634396 η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + w480636) (o + 2 * w480636) (800 * ε + o₁ sc),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          w648824.w974681 sc (w971719 h η r (w634396 η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := w920300.w502244.w678404
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ w480636 hT he hS w034648 hh hr w754179 w100591 hqz hz w431371 hcard
    w181890 hR w234599 hD w908310 w884369 hUT s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w501297 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have w586701 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' w154330]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) w154330]
  obtain ⟨w531659, hpos⟩ := w751271 Φ (r := r) w754179
  obtain ⟨s₁, -, w234999⟩ := hc (w044552 Φ r h₀) hT he hS w034648 (fun _ => w100591) (fun _ => hqz) hz hcard w181890 hR
    w234599 hD (fun _ => w908310) hloc w431371 hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr w531659)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := w890455 s
  obtain ⟨s₂, hy₂⟩ := v568754.w884142 (w880703 (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, w731926⟩ := v568754.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have w522544 : 0 ≤ δ := w008671 hT hS w034648 w908310 hlo hδ
  have h1 := w234999 δ hδ
  rw [w731926, hy₂]
  have hst : w858600 h η (fun a => w079898 h₀ (w934859 (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (w044552 Φ r h₀ (Sum.inl a))) = w971719 h η r (w634396 η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [w880703 hh]; rfl
  rw [hst] at h1
  exact w004620 le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (w386538 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (w949598 Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end w920300.v468098.w784141
