import P.M03609

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w632733.w779333
open Matrix w581521.w632733.K
open W (w134706 v413262 w241030 v426578 v778588)

theorem w248185 {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : w877642 := fun w059037 pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := v952775 n c₁
  refine ⟨c, fun D r M w z Δ w807418 w894099 E r' u β Q S B w858269 hβ hQ w302158 w542239 sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex w059037 hβ
  obtain ⟨-, M0, w654583, w579066, wr'⟩ := E.pos
  have en : v426578 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans w807418
  have w665339 := fun J => (pr D M w r z β J M0 w654583 E.w357546 hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left w807418 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have w512847 : (v426578 D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (v426578 D + 1) ^ v426578 D * 1) ≤ w476996 n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : v426578 D + 1 ≤ w476996 n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans w512847
  have w517678 : Δ + 1 ≤ w476996 n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans w512847
  obtain ⟨V, w098575, w555645, hV⟩ := nu Δ B w858269
  obtain ⟨V₀, w801066, w563117, w846249⟩ := nu Δ 0 le_rfl
  generalize w476996 n Δ = Z at w512847 eZ w517678 w098575 w801066
  have w539138 : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have w277002 : ∀ V : ℝ, 0 ≤ V → 0 ≤ w462446 n V := fun V h => by unfold w462446 w747348; positivity
  have w764055 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := w277002 V₀ w563117
    rw [add_zero] at w846249
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans w846249))) hQ
  have mZ : w * (v426578 D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (v426578 D + 1) + 1 := Nat.succ_pos _
  have w078149 := Nat.mul_le_mul w539138 mZ
  have w084578 : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul w539138 ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.w729444 β hβ _ (w964983.P.w350410 (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, w731638⟩ := v477196 ch E w302158 (fun y m => ⟨t0 y m, fun i => W.w249835.mono (ht y m i) w555645⟩) hΔ w512847 (by omega) w098575 en hI
    rZ eZ fun J => (w665339 J).1.1
  have w451517 := Nat.mul_le_mul w539138 (Nat.mul_le_mul w539138 d1)
  have w338389 : ∀ i, D.w387038 M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have w293545 := E.dim M _ _ _ M0 w338389 w542239
  have w105420 := w858269.trans w555645
  have w321856 : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans w098575
  have w844658 : 1 ≤ V := Nat.cast_one.symm.trans_le (w321856 (by omega))
  have w575652 : ((w * (v426578 D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have w806917 : ((w * (w * (v426578 D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 w078149).trans (by push_cast; gcongr)
  have w919233 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 w293545).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (w321856 (by omega)) ((pow_le_pow_left₀ (by positivity) (w321856 (by omega)) _).trans (pow_le_pow_right₀ w844658
      (Nat.pow_le_pow_left w807418 2))) (by positivity) w105420) ((pow_le_pow_left₀ (by positivity) (add_le_add w806917 le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * w747348 (n + 2) V + V)) := by unfold w747348; positivity
  have p2 : B ≤ (V * V + 1) * V := w555645.trans (le_mul_of_one_le_left w105420 (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : w295602 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (v426578 D + 1) + 1) + w * k' ≤ Q → (∀ j, v785579 M w k' S t (g · j) (w462446 n V) ∧ D.w387038 M (w * (w * (v426578 D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, w134706 B (s * u y i)) → ∀ j, w134706 ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 w560602 ⟨y, hy, i, w531508⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, w702372, l1, w079641⟩ := li D r M w z Δ w807418 w894099 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (w277002 V w105420)
      ⟨w302158.1, fun k l => w302158.2 k (l.trans a2)⟩ w338389 w542239 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, w747348, w583709⟩ := w560602 y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact w248185 (i := i) w747348 fun l => w583709 _) ⟨y, hy, fun o => w531508 ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.w249835.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, w702372, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [w079641 y (w302158.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := w277002 V w105420
    have := w321856 (a := Δ) (by omega)
    exact W.w249835.mono (v580090 (l1 j) (u := s • u y) hs) (le_trans (add_le_add w919233 (add_le_add (by gcongr) w555645))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have w488112 : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, w513829⟩ := E.w729444 β hβ y hy
    w513829 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have w001209 : ∀ i, D.w387038 M (w * (w * (v426578 D + 1) + 1)) fun y => z y i ^ (w * (v426578 D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact w638585 (E.w357546 i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (v426578 D + 1) + 1)) (fun y i => z y i ^ (w * (v426578 D + 1) + 1)) (w * (v426578 D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (w321856 rZ).trans (le_self_pow₀ w844658 n.succ_ne_zero)) (by omega) (fun i => ⟨⟨w001209 i, fun y m => by
      rw [← mul_pow]
      exact W.w249835.mono (W.w249835.pow (ht y m i) _) ((mul_le_mul w575652 w555645 w858269 (by positivity)).trans (le_add_of_nonneg_left p1))⟩, w001209 i⟩)
    (fun y hy => (w488112 y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (w488112 x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (v426578 D + 1) → Fin r) (fun y J => v778588 D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (w321856 rZ) _).trans (pow_le_pow_right₀ w844658 (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (w321856 w539138) (by unfold w747348; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), w638585 (w665339 J) w⟩)
    (fun y hy => (E.w729444 β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, w731638 J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, w302158, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => v485831 m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end w581521.w632733.w779333
