module
public import P.M60117

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field w148404

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

def w029214 (ST : w621322 w sc g w501155 S hi q J p s cS) (V₀ : w131897 → ∀ _ : σ, w778835 w.D (ST.h ^ 2))
    (H : w131897 → ∀ _ : σ, w778835 w.D ST.h) (Lt : w131897 → ∀ α, w778835 w.D (ST.D α)) :
    w131897 → ∀ α, w778835 w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def w733106 (ST : w621322 w sc g w501155 S hi q J p s cS) (s₀ : ℝ≥0) (G : w131897 → ST.w673210) : w.W.M.F :=
  (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • w851296 w.W G

def w067262 (ST : w621322 w sc g w501155 S hi q J p s cS) : ℝ :=
  w176568 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.w454187.τ) ST.w454187.T

private theorem w733925 (ST : w621322 w sc g w501155 S hi q J p s cS) {G : w131897 → ST.w673210} (hG : w369767 G) :
    (w369767 fun ω α => (G ω).1 α) ∧
      w369767 fun ω α => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.w673210 →
      (∀ α, w778835 w.D (ST.w166199 α)) × ((∀ α, w778835 w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, w778835 w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, w502788⟩ := he
      subst hu w502788
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have w157548 := congrArg (· / ST.D α) e1
        have w245098 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at w157548
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at w245098
        have w573381 := ZMod.val_injective _ w157548
        exact ⟨add_right_cancel w573381, ZMod.val_injective _ w245098⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [w621322.w673210, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := w063112.w523873 hG (Equiv.ofBijective f hfb)
  exact ⟨w063112.w812984 hf, w063112.w812984 (w063112.w949131 hf)⟩

theorem w424864 (ST : w621322 w sc g w501155 S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (w733106 ST s₀) ∧ ∀ G : w131897 → ST.w673210, w369767 G → w521195 (w733106 ST s₀ G) ∧ v050344 G (w733106 ST s₀ G) := by
  refine ⟨fun w779923 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := w733925 ST hG
    have e1 := w178017.w280064 w ST.w173335 (fun α => (s α).toNNReal) w779923 (fun ω α => (G ω).1 α) hu
    have e2 := w178017.w280064 w ST.w121925 (fun α => (s α).toNNReal) w779923
      (fun ω α => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold w733106
    rw [w497732, w497732, smul_comm w779923 s₀, w700113 w779923 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := w733925 ST hG
    have hC := w.tov166225.toExt.w038301
    refine ⟨?_, ?_⟩
    · unfold w733106
      exact hC.2.1 _ _ (hC.2.1 _ _ (w178017.w924028 w _ _ hu) (w178017.w924028 w _ _ hy))
        (hC.2.2 _ _ (w386961 hG.1))
    · unfold w733106
      have h1 : v050344 G (w.w664843 ST.w173335 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (w178017.w571911 w ST.w173335 _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : v050344 G (w.w664843 ST.w121925 (fun α => (s α).toNNReal) fun α ω =>
          w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (w178017.w571911 w ST.w121925 _ hy).mono fun ω ω' h => by funext α j; simp only [w029214, h]
      have h3 : v050344 G (s₀ • w851296 w.W G) := (w140289 G).1.smul _ _ (w866599 hG.1)
      exact (w140289 G).1.box _ ((w140289 G).1.box _ h1 _ h2) _ h3

theorem w162635 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 fun ω α => X α ω) :
    w225675 (w.v377735 J X) ≤ 3 * sc.T := by
  have hI : w380137 X := (w834876.mp hX).2
  have hc : ∀ α, w521195 ((J α).Y (X α)) ∧ v050344 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).w252960 (X α) ((w834876.mp hX).1 α), (J α).fix (X α) ((w834876.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := w154686 (h := w.tov166225) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hsq : w225675 (w.v377735 J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold w178017.v377735
    rw [hn]
    calc ∑ α, w225675 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := w178017.w514595.w847700 w (J α) ((w834876.mp hX).1 α)
          have h0 := w603083 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := w603083 (w.v377735 J X)
  nlinarith

theorem w848227 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, w131897 → w778835 w.D (ST.w166199 α)) (hU : w369767 fun ω α => U α ω)
    (Y : ∀ α, w131897 → w778835 w.D (ST.D α * ST.h ^ 2)) (hY : w369767 fun ω α => Y α ω) :
    w225675 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      w225675 (w.w664843 ST.w121925 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    w566234 w (by linarith [w863706 ST α]) (hq α)
  have hg : ∀ α (k : ℕ), w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.w454187.e * ST.w454187.T ≤ 2 * z :=
    fun α k => (w403699 ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨w491905 w ST.w173335 hs' (fun α => hg α 0) U hU, w491905 w ST.w121925 hs' (fun α => hg α 1) Y hY⟩

theorem w721969 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (w225238 : ∀ α, 1 ≤ Ω α) {w052507 : σ → Type} [∀ α, Fintype (w052507 α)]
    [∀ α, Nonempty (w052507 α)] [∀ α, DecidableEq (w052507 α)] (w573381 : ∀ α, Real.log (Fintype.card (w052507 α)) ≤ z)
    (X : w131897 → ∀ α, w778835 w.D (q α)) (Rx : w131897 → ∀ α, w052507 α) (G : w131897 → ST.w673210)
    (hU : w369767 (v908891 (v908891 X Rx) G)) :
    w225675 ((w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (fun o => X o α) ω), w847494 (Ω α) (X ω α), Rx ω α))) ⊞₂
            w733106 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      w225675 (w733106 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : w369767 G := w063112.w949131 hU
  have hXR : w369767 (v908891 X Rx) := w063112.w812984 hU
  obtain ⟨hu, hy⟩ := w733925 ST hG
  obtain ⟨ha, hb⟩ := w848227 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := w924398 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : w225675 (w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (fun o => X o α) ω), w847494 (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    w318486 w hq w573381 hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (w136914 (w.v072991 w501155) pr.1), w847494 (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have w886000 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have w663122 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : w225675 (w733106 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold w733106
    have e1 := w156876
      (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • w851296 w.W G)
    have e2 := w156876 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [w889675] at e1
    rw [h2] at ha hb
    have w694113 : (s₀ : ℝ) * w225675 (w851296 w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF w663122
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg w663122 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have w033666 := w156876 (w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (fun o => X o α) ω), w847494 (Ω α) (X ω α), Rx ω α)))
    (w733106 ST s₀ G)
  linarith

end w883580.Field.v690086
