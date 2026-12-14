module
public import P.M25680
public import P.M05796
public import P.M74183
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w610792

theorem w082632 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : w778835 D q => (w645413 m0 M x, w521362 m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a w976298)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have w694113 := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [w645413, w521362] at e1 e2 w694113
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 w694113
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, w694113]
  · simp only [w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end w610792

namespace w600696

open Classical in
theorem w140552 (w307653 : w782170 L) :
    ∃ w591178 : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] [NeZero w.m0] (D : w656129 w c c₁ k κ w255117 w875734), w591178 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : w816080, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.w454187.T → w.w451918 w591178 s D.g →
    ∀ (J : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324)) (X : κ × Fin D.N → w131897 → w778835 w.D w875734), w369767 (fun o i => X i o) →
    ∃ (w223361 : Type) (_ : Fintype w223361) (Z : w131897 → w223361) (w421579 : w.W.M.F),
      w369767 (fun o => ((fun i => X i o), Z o)) ∧ w369767 (fun o i => (w998654 D X i o, D.w170613 X i o)) ∧
      Indep (fun o i => (w998654 D X i o, D.w170613 X i o)) Z ∧
      w521195 w421579 ∧ w421579.v463997 = 0 ∧ v050344 Z w421579 ∧ w225675 w421579 ≤ D.w454187.T ^ 4 ∧
      (∀ c', w591178 ≤ c' → w.v090508 w421579 (D.w454187.T ^ c') (D.g.β * D.w454187.T ^ c') (D.w454187.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.v485645 p).b ((w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X) ⊞₂ w421579) ⊞₂ w851296 w.W (fun o i => D.w170613 X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.w130799 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.w454187.T := by
  obtain ⟨cc, hcap⟩ := w307653
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ _ D w772902 hk hc s hsn hsY w941848 w080981 J X hX
  have w879478 : 100 ≤ D.sc.T := D.sc.w487912
  have w404670 : 0 ≤ D.sc.T := by linarith
  have w857782 : 1 ≤ D.sc.T := by linarith
  have w532320 : k ≠ 0 := by omega
  have w293186 : s.T = D.sc.T ^ k := w941848.trans D.w717015.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [w293186]; exact le_self_pow₀ w857782 w532320
  have w795413 : 1 ≤ s.T := w857782.trans hTs
  have w814361 : 0 < D.g.β := D.g.w751549
  have w195375 : 1 ≤ D.g.β := (one_le_pow₀ w857782).trans D.w654594.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.w835297
  have w597482 : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.w654244]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.w694196 P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, w293186]
    have h1 := D.card_le
    have h2 := D.w880545
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ w857782 (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) w404670
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ w857782 hk
  have w927450 : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.w563421 a.1 ∧ D.w563421 a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.w785716 a.1).w924992 (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.w785716 a.1).w721853 i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold v298554.w721853
      exact (Nat.sub_le _ _).trans (((D.w785716 a.1).anti (Nat.zero_le i)).trans (D.w111066 a.1))
    · exact Nat.zero_le _
  have w029106 : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.w785716 a.1).w924992 (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.w785716 a.1).w721853 i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, w293186]
    have w813904 : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 w532320) (pow_nonneg w404670 _)
    have w354342 : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ w772902
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg w814361.le (pow_nonneg w404670 _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ w813904 w354342
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg w597482 _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.w890196
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.w130799 a.1)) ≤ s.T := by
    intro a
    have w559366 : Fintype.card (D.w130799 a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [w656129.w130799, w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ w875734 := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = w255117 a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.w387922 a.1).symm
        _ = w875734 := (D.w228705 a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [w559366, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log w875734 :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.w664846
      _ ≤ D.sc.T := D.w687568
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.w809109 < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.w563421 a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.w890233 p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos w814361 (Real.exp_pos _)
    have he : Real.exp (D.w563421 a.1 * D.g.η) = Real.exp (((D.w563421 a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.w563421 a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.w563421 a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : v921748 L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.w196681 a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg w814361.le (by linarith)⟩
    · exact ⟨(div_nonneg w814361.le w404670).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs w814361.le)⟩
  let e : (κ × Fin D.N → w778835 w.D w875734) ≃ (∀ i : κ × Fin D.N, w778835 w.D (D.M i.1) × D.w130799 i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (w610792.w082632 w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := w875734)
        ((D.w228705 i.1).trans ((congrArg (· * D.v' i.1) (D.w387922 i.1)).trans
          (by simp only [w656129.M, w656129.N₀]; ring))))
  have w326121 : w369767 (fun o (i : κ × Fin D.N) => (w998654 D X i o, D.w170613 X i o)) :=
    w063112.w523873 hX e
  obtain ⟨w223361, w755122, w183049, Z, w421579, hU, w454766, w683842, w254702, w638245, hb⟩ :=
    hcap w s D.g w080981 hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.w563421 i.1) w927450
      (fun i => (D.w785716 i.1).w924992 (D.iA i.1)) (fun _ _ => rfl) hf w029106 (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.w130799 i.1) hΘ (w998654 D X) (D.w170613 X) w326121 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : w369767 (fun o => ((fun i => X i o), Z o)) := by
    have h := w063112.w523873 hU ((e.symm).prodCongr (Equiv.refl w223361))
    have hE : ∀ o, e.symm (fun i => (w998654 D X i o, D.w170613 X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨w223361, w755122, Z, w421579, hUX, w326121, (w250976.mp hU).2.2, w454766, w521195.v463997 w454766, w683842,
    by rw [← w941848]; exact w254702, ?_, ?_⟩
  · intro c' hc'
    rw [← w941848]
    exact w178017.v090508.mono w w638245 (pow_le_pow_right₀ w795413 hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w795413 hc') w814361.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.v485645 p).v885041 (w392675 w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.w623945 1 (w998654 D X i) o), D.w170613 X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [w656129.ν, w768452 _ (Finset.mem_union_left _ hp), w656129.w637167, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, w941848]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end w600696
end w883580.Field.v690086
