module

public import P.M31369

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w261637
variable {𝓦 : w614186} {V P Λ Λ' U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma w637433 {g : (V → Λ → 𝓦.W) → w654877} (h : w765278 N en n g) (e : Λ → Λ') :
    w765278 N en n fun x : V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, hc, A, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Θ, C, _, _, k, hc, fun c w => A c (w ∘ Sum.map e id), h1, h2, fun c => w614186.comp (h3 c) _,
    fun c x θ θ' ht => ?_, fun x => ?_⟩ <;> simp only [Sum.elim_comp_map, Function.comp_id]
  exacts [h4 c (x ∘ e) θ θ' ht, h5 _]

lemma w783862 {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → w654877) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)

lemma w818540 {g : (V → Λ ⊕ U₀ → 𝓦.W) → w654877} (h : w765278 N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z)
    (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → w654877}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) * v777704 (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, w236419 (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V * (card U₀ + N)) f
      (fun w => w265480 en n (fun v s => w v (.inr (.inr (.inl s)))) ∧
        T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (w637433 h (Sum.map id e)).v651521 hn hN
  beta_reduce at h3
  refine ⟨fun v => Sum.elim (fun u => ∃ u₀, e u₀ = u) (lv v),
    fun v c (w : Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) → 𝓦.W) => op v c (w ∘ Sum.elim (Sum.map id .inl)
        (.inr ∘ .inr)),
    fun v c => w614186.comp (h1 v c) _, ?_, fun x => ?_⟩
  · calc _ ≤ ∑ v, (card U₀ + (o097893 (lv v) + o097893 (op v · ≠ 1))) := sum_le_sum fun v _ => by
          simp only [w795530, Sum.elim_inl, Sum.elim_inr, ← add_assoc]; gcongr
          · exact (w280887 e fun u ⟨u₀, hu⟩ => ⟨u₀, trivial, hu⟩).trans (by simp)
          · exact w623061 fun c hc h' => hc (funext fun w => by simp [h'])
      _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_add]; omega
  rw [hf]
  conv_lhs => rw [← w058609, ← w605539 0 (Prod.map id e)
      (Function.injective_id.prodMap e.injective)]
  conv_rhs => rw [w783862, ← w058609]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [show (fun v => Sum.elim (x v) fun u => a (Prod.map id e (v, u))) =
    fun v l => Sum.elim (x v) (fun u => a (v, u)) (Sum.map id e l) from by ext v (l | l) <;> rfl,
        h3, sum_mul, mul_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  beta_reduce
  simp only [Sum.comp_elim, Sum.elim_comp_map, Function.comp_id, ← Function.comp_assoc,
      Sum.elim_comp_inl,
    Sum.elim_comp_inr, Prod.map_apply, id_eq, prod_mul_distrib, w781523, Sum.forall, Sum.elim_inl,
        Sum.elim_inr,
    forall_and, ← w123454, Prod.forall, Prod.exists, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H}
    {d β ld lam : ℕ}

abbrev w685684 (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

def w953294 {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (w258873 : P₀ → Bool → H) (β C : ℕ)
    (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : w614186) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p +
      1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, w236419 (𝓦 := 𝓦) (U := w685684 z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W => v777704 (∀ p (j : Fin z), j < al p →
        x (w258873 p false) (cl p false j) = x (w258873 p true) (cl p true j)))
      (fun w => w265480 (w372381 f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        w304857 (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op

lemma w758493 {P₀ : Type} [Fintype P₀] {w258873 : P₀ → Bool → H} {h : ℕ} (hC : w056596 f₁ d β ld lam)
    (hh : ∀ b u, #{p | w258873 p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ w953294 f₁ w258873 β C al r be := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨c, fun al => ?_⟩
  obtain ⟨r, nn, hr, hn, hq, hg⟩ := hc (Σ p, Fin (al p)) (fun j => w258873 j.1 false) (fun j =>
      w258873 j.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at hr hn hg
  have w795580 : ∀ b, ∑ u, o097893 (fun j : Σ p, Fin (al p) => w258873 j.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 :=
      fun b => by
    have e1 : ∀ u, o097893 (fun j : Σ p, Fin (al p) => w258873 j.1 b = u) = ∑ p with w258873 p b = u, al p :=
        fun u => by
      rw [w088442, Fintype.sum_sigma, sum_filter]
      exact sum_congr rfl fun p _ => by by_cases hp : w258873 p b = u <;> simp [hp]
    simp only [e1]
    exact (sum_le_sum fun u _ => sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _
        (hh b u))).trans
      (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_fiberwise _ _ _).le)
  refine ⟨r, nn, hr, hn, hq.trans ?_, fun 𝓦 Λ z cl w789970 hz => ?_⟩
  · linarith [Nat.mul_le_mul_left lam (add_le_add (w795580 false) (w795580 true))]
  obtain ⟨g, hR, w573381⟩ := hg 𝓦 Λ (fun j => cl j.1 false (Fin.castLE (w789970 j.1) j.2))
    (fun j => cl j.1 true (Fin.castLE (w789970 j.1) j.2))
  have hr' := hr.trans hz
  obtain ⟨lv, op, h1, h2, h3⟩ := w818540 hR (fun p => (hn p).trans hz) hz
    (((Fin.castLEEmb hr').prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x : H → Λ → 𝓦.W => v777704 (∀ p (j : Fin z), j < al p →
        x (w258873 p false) (cl p false j) = x (w258873 p true) (cl p true j)))
    fun x => (w279204 ⟨fun h (j : Σ p, Fin (al p)) => h j.1 _ j.2.2, fun h p (j : Fin z) hj => h
        ⟨p, j, hj⟩⟩).trans
      ((w573381 x).trans (sum_congr rfl fun y _ => by rw [w781523]))
  refine ⟨lv, op, h1, h2.trans ?_, fun x => (h3 x).trans (sum_congr rfl fun y _ => congrArg _
      (w279204
    (and_congr_right' ⟨fun h u hu v t => h (⟨u.1, hu⟩, u.2) v t, fun h q v t => h
        (Fin.castLE hr' q.1, q.2) q.1.2 v t⟩)))⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.mul_le_mul_right (card H * card H * (2 * β)) hr]

lemma w682725 [Fact (2 ≤ z)] {Γ : v479324 (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T}
    (h : w300739 Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : w300739 Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs : p s then g s hs else g _ (hp 0)).congr fun ω => (dif_pos (hp ω)).symm

lemma w489104 {P₀ : Type} [Fintype P₀] {w258873 : P₀ → Bool → H} {C : ℕ} {w785338 : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, w953294 f₁ w258873 β C al (w785338 al) (be al)) {𝒜 : w892357}
        {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {w161820 : (R →
        F) → Prop}
    {V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ →
        ℕ}
    (ho : ∀ o, w300739 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, w161820 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => v777704 (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, w258873 p false)) (cl o p false j) = a (ε (o, w258873 p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (w364621 : H → (H × G₁) × Fin 𝒜.z → Λ')
      (w144888 : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      v568754 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) *
          N') w161820 V
        fun ω (a : X → Λ' → 𝒜.W) => v777704 ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, w265480 (w372381 f₁) (be (al o ω)) fun v s => a (ε (o, v)) (w364621 v s)) ∧
          ∀ o, w304857 w144888 (w785338 (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op w815993 using fun o (s : P₀ → ℕ) (hs : (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z) =>
    hp s 𝒜.w020218 Λ 𝒜.z (cl o) hs.1 hs.2
  let P : (P₀ → ℕ) → Prop := fun s => (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z
  have hs : ∀ o ω, P (al o ω) := fun o ω => ⟨h1 o ω, h2 o ω⟩
  have := v568754.w172888 (Q := Unit) (w943200.v078602 (w943200.v227210 (w943200.v227210 w943200.fin (w943200.w220534 H)) (w943200.v227210 (w943200.w220534 Bool)
      (w943200.w220534 (Fin β))))
      (w943200.v078602 (w943200.v227210 (w943200.w220534 (H × G₁)) w943200.fin) w943200.fin)) (w943200.fin.mono (by omega)) (fun _ v o => ε
          (o, v))
    (fun _ v o o' e => congrArg Prod.fst (ε.injective e))
    (fun _ o v u => w682725 (ho o) (hs o) fun s hs => lv o s hs v u)
    (fun _ o v u => w682725 (ho o) (hs o) fun s hs => op o s hs v u)
    (fun _ o ω => w815993 o _ (hs o ω)) (N' := card H * (2 * β * card H + 1) * N')
    (fun ω hω => by simpa only [Fintype.sum_unique, ← mul_sum] using
      Nat.mul_le_mul_left (card H * (2 * β * card H + 1)) (hN ω hω))
    (w528174 := fun ω a => v777704 (q ω a)) (h.congr fun ω a => by simp only [Fintype.prod_unique, w781523,
             w123454])
  refine ⟨Λ ⊕ (Unit × H) × w685684 𝒜.z β H G₁, inferInstance, Sum.inl, fun v s => .inr (((), v), .inr
      (.inl s)),
    fun v u t => .inr (((), v), .inl (u, t)), (this.mono (by simp; omega) le_rfl).congr fun ω a =>
        ?_⟩
  rw [w123454]
  exact w279204 ⟨fun ⟨⟨hq, hG⟩, hT⟩ => ⟨hq, fun _ o => ⟨hG o, hT o⟩⟩,
    fun ⟨hq, h⟩ => ⟨⟨hq, fun o => (h () o).1⟩, fun o => (h () o).2⟩⟩

end w261637

end
end w357961.v810778.v900361
