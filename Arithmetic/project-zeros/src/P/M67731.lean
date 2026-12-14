module

public import P.M70871
public import P.M49943
public import P.M46026
public import P.M83547
public import P.M19182
public import P.M64431
public import P.M92413
public import P.M83483

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w066090

theorem w523873 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (hE : w369767 E) (e : Γ ≃ Δ) :
    w369767 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem w825865 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → w131897 → ZMod (q k)} (hX : w369767 fun o k => X k o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → w131897 → ZMod m, w369767 (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, v780494 (fun o => E k o ≠ w398963 m (w136914 (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, w089491, hind, hpr⟩ := w883580.w327327 hX w512847 hXZ hm
  refine ⟨E, w572606 w089491, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => w836355 (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem w632481 (w : w178017 L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.w467740)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 fun o α => X α o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.w623945 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let w770129 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (w770129 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let w673928 : (k : ν × w.D) → w131897 → ZMod (w770129 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → w778835 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (w770129 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w327966 : w369767 fun o k => w673928 k o := w357961.w080701.w063112.w523873 hX e
  have w354337 : Indep (fun o k => w673928 k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨w270133, w904687, w952469, w655835⟩ := w825865 (q := w770129) (X := w673928) w327966 w512847 w354337 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → w778835 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : w131897 → ν → w778835 w.D m := fun o => e' fun k => w270133 k o
  have hY : w369767 Y := w357961.w080701.w063112.w523873 w904687 e'
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  refine ⟨fun i o => w099053 (w.v072991 1) w528699 (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert w323099 (w.v072991 1) w528699 hb hY
  · have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
    have hsub : ∀ o, w099053 (w.v072991 1) w528699 (Y o α) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o) →
        ∃ j : w.D, w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have w373938 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [w373938, hrd]
      simp only [w099053, w528699, w178017.w623945, w883580.Field.w136914, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc v780494 (fun o => w099053 (w.v072991 1) w528699 (Y o α) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o))
        ≤ v780494 (fun o => ∃ j : w.D, w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, v780494 (fun o => w270133 (α, j) o ≠ w398963 m (w357961.w080701.w136914 (w673928 (α, j))) o) :=
          w285966.w521121 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (w655835 (α, j)).trans ?_
          have w307765 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) w307765 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine w952469.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show w099053 (w.v072991 1) w528699 (e' (fun k => w270133 k o) i.1) i.2 = w099053 (w.v072991 1) w528699 (e' (fun k => w270133 k o') i.1) i.2
    rw [h.2]

theorem w433617 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → w131897 → 𝓞 L}
    (h : w.w733139 ω S n a V) (eq : ι ≃ κ) : w.w733139 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      w369767.v182645 hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem w966295 {w : w178017 L} {ω : v052466} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.w323743 ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have w773064 := pow_pos hP0 n
  have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end w066090

open Classical in
theorem w996518.swap {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : w263960 ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : w996518 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    w996518 w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let w169351 : ((γ : σ' ⊕ σ) → w778835 w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → w778835 w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → w131897 → w778835 w.D (Sum.elim q q' γ) := fun γ o => w169351 (fun δ => X δ o) γ
  have hY : w369767 fun o γ => Y γ o := w066090.w523873 hX w169351
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := w178017.w463243.v182645 hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : w620349 w X = w620349 w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem w996518.drop {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : w263960 ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.w323743 ω S n (Sum.elim q q'))
    (w619423 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w996518 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    w996518 w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := w264918 ((α : σ') → w778835 w.D (q' α)) hX.1
  let Y' : (α : σ') → w131897 → w778835 w.D (q' α) := fun α o => Y o α
  let w269815 : (γ : σ ⊕ σ') → w131897 → w778835 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => w131897 → w778835 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : w369767 fun o α => X α o := by convert hX
  have hU : w369767 fun o γ => w269815 γ o := by
    have := w063112.w523873 (w250976.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => w778835 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have w158248 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := w066090.w966295 hS1 hq
  have w301569 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have w325942 : w263960 ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      w301569, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (w620349 w X) (w620349 w Y') = w620349 w w269815 ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have w513829 : w.w463243 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (w620349 w X) (w620349 w Y')) B e := by
    rw [e1, e2]; exact w178017.w463243.v182645 hs (h w269815 (by convert hU)) eq
  have htJ : w.w733139 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (w620349 w X) (w620349 w Y')) := by
    rw [e1, e2]
    exact w066090.w433617 (w083733.w431347 hS1 hreg.2.1 hs w158248 w619423 (by convert hU)) eq
  have htA : w.w733139 ω S n a (w620349 w X) :=
    w083733.w431347 hS1 hreg.2.1 w325942 (fun α => w158248 (Sum.inl α)) (fun α => w619423 (Sum.inl α)) hX
  refine w178017.w463243.drop hreg htJ htA ?_ hB he w513829
  intro P hP
  have hSp : P ∈ w.w467740 := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with w880091
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (w158248 γ P hP) (Nat.ceil_le.2 (w619423 γ P hP))
  have w307765 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have w146646 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ v918804 S := by
    rw [div_le_iff₀ w307765, w883580.v918804, inv_pow]
    have w264161 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left w146646 (inv_nonneg.2 w264161.le)
  obtain ⟨E, hE, hiX⟩ := w066090.w632481 w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', w745764, w631259⟩ := w066090.w632481 w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have w711157 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    w631259.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨w695882 hE.1 w745764.1 w711157, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans w032394
    · exact (w745764.2 α τ).trans w032394
  · refine w631259.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => w620349 w X i o, fun i => E i o) = (fun i => w620349 w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • w136914 (w.v072991 1) (X i.1 o) = i.2 • w136914 (w.v072991 1) (X i.1 o')
    rw [hx]

end w920300.v493898
