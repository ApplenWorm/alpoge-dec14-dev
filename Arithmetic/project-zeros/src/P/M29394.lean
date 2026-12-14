module
public import P.M91343
public import P.M47754
public import P.M20625
public import P.M42952
public import P.M25890

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701 w731463

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem w627767 {C : w131897 → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.v328050.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem w742293 {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (w257914 : L ≤ L') : w176568 τ L ≤ w176568 τ' L' := by
  unfold w176568
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h w257914 hL (by linarith)]

private theorem w834432 {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (w790002 : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (w976298 : T ^ 41 ≤ Ω) (w196467 : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w560937 : 0 < T ^ 40 := pow_pos w404670 40
  have w405886 : T ^ 41 = T * T ^ 40 := by ring
  have w286259 : 0 < Ω := lt_of_lt_of_le (pow_pos w404670 41) w976298
  have hD0 : 0 < D := by nlinarith [pow_pos w404670 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ w560937]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [w405886]
      have w883164 : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ w560937]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [w405886]; nlinarith [mul_pos w286259 w560937]
    linarith
  have w694113 : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ w286259, inv_mul_eq_div, le_div_iff₀ w560937]
    rw [w405886] at w976298
    nlinarith
  linarith

theorem w822781 (ST : w621322 w sc g S hi q J P s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (w225238 : ∀ α, 1 ≤ Ω α) (w976298 : ∀ α, sc.T ^ 41 ≤ Ω α) (w196467 : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (w573381 : ∀ α, Real.log (v α) ≤ z)
    (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (G : w131897 → ST.w673210)
    (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (X'' : w131897 → ∀ α, ZMod (q α))
    (hU : w369767 (v908891 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.v377735 J fun α ω => X ω α)
        ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          w733106 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.w454187.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.v377735 J fun α ω => X ω α)
        ((w.A.pl P).v885041 ((w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.A.tow058570
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ w733106 ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w721042 : w369767 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := w357961.w080701.w063112.w812984 hU
  have hG : w369767 G := w357961.w080701.w063112.w949131 hU
  have w072843 : ∀ α, w369767 (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    w357961.w080701.w063112.w812984
      (((w834876 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp w721042).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have w651203 : w369767 fun ω α => X ω α := by
    have h2 := w357961.w080701.w063112.w523873 w721042 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        v908891 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, v908891, hX]
    rw [h3] at h2
    exact w357961.w080701.w063112.w812984 h2
  have w111153 : ∀ α, w369767 fun ω => X ω α := fun α => ((w834876 (E := fun α ω => X ω α)).mp w651203).1 α
  have w144612 := fun α => w017861 (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (w225238 α) (w072843 α)
  choose C Y' hCf w690237 w546165 w031040 w157515 cf cg hcf hcg using w144612
  have w284157 : ∀ α, Loc (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (w072843 α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => w627767 ((w284157 α).w966344 (hCf α))
  choose M hM using hM
  let w201609 : ∀ α, w131897 → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have w491196 : ∀ α, w704569 (w201609 α) (C α) := fun α ω ω' h => Fin.ext h
  have w422697 : ∀ α, w704569 (C α) (w201609 α) := fun α ω ω' h => congrArg Fin.val h
  have w430023 : ∀ α, w704569 (w201609 α) (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => w491196 α ω ω' (hCf α ω ω' h)
  let w537404 : ∀ α, w131897 → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have w952356 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    w834432 hT (by exact_mod_cast P.prop.one_lt.le) hP (w952356.trans ST.w712866)
      (Nat.cast_pos.mpr (NeZero.pos _)) (w976298 α) (w196467 α) (ST.w261954 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have w348293 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have w221092 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.w261954 α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have w420040 : (1 : ℝ) ≤ ST.h := w952356.trans ST.w712866
    have w405886 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 w420040
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 w405886
      nlinarith [w348293 α]
    linarith
  have w823810 : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have w463900 : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (w348293 α) (w221092 α)
    linarith [hq α]
  have hφ : ∀ α, dist (w851296 w.A.tow058570 (v908891 (fun ω => X'' ω α) (w201609 α)))
      (w851296 w.A.tow058570 (v908891 (w537404 α) (Y' α))) ≤ 2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : w851296 w.A.tow058570 (v908891 (fun ω => X'' ω α) (w201609 α)) =
        w851296 w.A.tow058570 (v908891 (fun ω => X'' ω α) (C α)) :=
      w715882 (fun ω ω' h => by
          simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.1, w491196 α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.1, w422697 α ω ω' h.2⟩)
    have e2 : w851296 w.A.tow058570 (v908891 (w537404 α) (Y' α)) =
        w851296 w.A.tow058570 (v908891 (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      w715882 (fun ω ω' h => by
          simp only [v908891, w537404, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [v908891, w537404, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := w409178 w.A.tow058570 (w072843 α) (C α) (Y' α) (hCf α) (w546165 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (w742293 (by positivity) (hτ α) hτ2 (w823810 α) (w463900 α)) (by norm_num))
  have w138836 : w.v377735 ST.w196975 (fun α ω => X ω α) = w.v377735 J (fun α ω => X ω α) := by
    simp only [w178017.v377735, ST.w524077]
  have w604618 : w.w664843 J (fun _ => 1) (fun α ω => X ω α) = w.v377735 J (fun α ω => X ω α) := by
    simp only [w178017.w664843, w178017.v377735, one_smul]
  have hy0 : (w.v377735 J (fun α ω => X ω α)).v463997 = 0 := w604618 ▸ w.w924028 J (fun _ => 1) w651203
  have hy : v050344 (fun ω α => X ω α) (w.v377735 J (fun α ω => X ω α)) := w604618 ▸ w.w571911 J (fun _ => 1) w651203
  have w254702 : w225675 (w.v377735 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    w162635 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => X ω α) w651203
  have w116903 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.w454187.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.w454187.e * sc.T) ≤
      w530770 (w.v377735 J (fun α ω => X ω α)) (w851296 w.A.tow058570 (w201609 α)) := by
    intro α
    have w820612 : Loc (w201609 α) := (w284157 α).w966344 (w430023 α)
    have hH : H (w201609 α) ≤ ST.w454187.T := by
      have a1 := w899499 (w284157 α) (w430023 α)
      have a2 := (w072843 α).H
      rw [a2] at a1
      rw [ST.w491744.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (w480655 α).ne' (w348293 α).ne'] at a1
      linarith [w463900 α]
    have := w.w230320 ST.w196975 (fun α ω => X ω α) w111153 (w201609 α) w820612 hH
    rw [w138836, ST.w491744.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (w424864 ST s₀).2 G hG
  have hI : w595660 w.A := fun ℓ x x' hx hx' => w153343 w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have w375075 : ∀ α, Indep (w201609 α) (fun ω => X'' ω α) := fun α =>
    (w690237 α).mono (w491196 α) (w357961.w080701.w063112.w656511 _)
  have hXY : ∀ α, w369767 (v908891 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact w157515 α
  have w217373 : ∀ α, w704569 (v908891 (fun ω => X ω α) (Y' α)) (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], w546165 α ω ω' ?_⟩
    simp only [v908891, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have w202983 : ∀ α, w704569 (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (v908891 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := w031040 α ω ω' (by
      simp only [v908891, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have w736808 : ∀ α, w704569 (w537404 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [w537404] at h ⊢
    simp only [h]
  have key := w055448 hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) w201609 w537404 G hU w430023 w375075 hXY w217373 w202983 w736808 hφ hy0 hy w116903 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have w257099 : w392675 w.A.tow058570 (fun α => v908891 (w537404 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.A.tow058570
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold w392675
    congr 1; funext α; congr 1
    exact w715882 (fun ω ω' h => by simp only [v908891, w537404, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [v908891, w537404, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [w257099] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right w254702 hK
  linarith

end w883580
