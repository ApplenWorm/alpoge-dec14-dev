module

public import P.M71440
public import P.M23067
public import P.M19922
public import P.M43915
public import P.M63279
public import P.M05874
public import P.M24199
public import P.M67472
public import P.M67785
public import P.M59365
public import P.M00916
public import P.M85182
public import P.M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v717220 w920300.v599355

open Classical

variable {w : w883580.w178017}

def w453241 (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance w727310 {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (w453241 σ q q₂ α) := by
  cases α <;> simp only [w453241, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def w642807 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (w453241 σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def w511159 (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem w319179 {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : w453241 σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ w511159 σ eq eq₂ α := by
  cases α <;> rfl

def w394737 {σ : Type} (a : σ → w189047) : σ ⊕ σ → w189047 :=
  Sum.elim (fun α => w620148 (a α) (1 / 2)) fun α => w134067 (a α) (1 / 2)

def w076720 {σ : Type} (h η : ℝ) (a : σ → w189047) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (w394737 a α).w321324 h η

theorem w618513 {σ : Type} (h η : ℝ) (a : σ → w189047) :
    w076720 h η a = Sum.elim (fun α => (w620148 (a α) (1 / 2)).w321324 h η) fun α => (w134067 (a α) (1 / 2)).w321324 h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def w486739 (N : ℕ) (y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    w889322 w (∀ k : (σ ⊕ σ) × Fin N, ZMod (w453241 σ q q₂ k.1)) :=
  v663963 (w642807 σ q q₂ N) (v477383.w546029 _) (w889322.v361912 fun _ : Fin N => y)

def w273877 (F₁ : σ → w889322 w (ZMod q)) (F₂ : σ → w889322 w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, w889322 w (ZMod (w453241 σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def w161764 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem w347968 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def w750526 {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w827935 {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, w889322 w (Γ i)} {e : ℝ}
    (h : ∀ i, w623087 (F i) (F' i) e) : w623087 (w889322.v361912 F) (w889322.v361912 F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := w623087.v361912 h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (w347968 N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((w834876 (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem w582637 {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, w889322 w (Γ i)} {G : ∀ i, w889322 w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (w889322.v361912 F) (w889322.v361912 G) (d * Real.sqrt (c * N)) := by
  have hp := w361091 (act := act) h
  refine ⟨hp.1, fun A X w611673 => ?_⟩
  have h2 := hp.2 A X w611673
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [w347968 N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have w512847 : w369767 fun o i => (A o i, X o i) :=
        v477383.w723595 (v477383.w546029 (w750526 Γ Δ)) _ w611673
      have hi := ((w834876 (E := fun i o => (A o i, X o i))).mp w512847).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem w046006 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : v527728 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w639799 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ}
    {y y' : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, w369767 X → w005195.Y X = ξ.Y X)
    (hy : ∀ X, w369767 X → y'.Y X = y.Y X) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hA : w369767 A := v477383.w723595 v477383.w668252 _ w611673
  have hX : w369767 X := v477383.w723595 v477383.w650351 _ w611673
  have hB : w369767 fun o => act (A o) (X o) := v477383.w723595 (w046006 h.1) _ w611673
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X w611673

theorem w710801 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have w214820 : act = act' := funext fun a => funext fun d => hact a d
  subst w214820
  exact h

def w993168 (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def w767828 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (w993168 σ N p) where
  toFun X p := X (w993168 σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def w026727 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem w508475 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, w889322 w (Γ k))
    (X : w131897 → ∀ k, Γ k) (hX : w369767 X) :
    (w889322.v361912 G).Y X = (w889322.v361912 fun i : Fin N => w889322.v361912 fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have w512847 : w369767 fun o p => X o (w993168 σ N p) :=
    v477383.w723595 (v477383.w546029 (w767828 (Γ := Γ))) X hX
  rw [w920300.v468098.w784141.w045219 (w993168 σ N) G X hX]
  exact w920300.v468098.w784141.w659006 (fun p => G (w993168 σ N p)) _ w512847

def w267975 {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w499039 {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, w889322 w (Γ k))
    (X : w131897 → ∀ k, Γ k) (hX : w369767 X) :
    (w889322.v361912 G).Y X = (w889322.v361912 fun i : Fin N => w889322.v361912 fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have w512847 : w369767 fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    v477383.w723595 (v477383.w546029 (w267975 (Γ := Γ))) X hX
  rw [w920300.v468098.w784141.w045219 (Equiv.prodComm (Fin N) σ) G X hX]
  exact w920300.v468098.w784141.w659006 (fun p => G (Equiv.prodComm (Fin N) σ p)) _ w512847

def w940985 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (w453241 σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def w140270 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def w671685 {sc : w816080} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.w514595 sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.w514595 sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem w648762 {S S₁ w480636 : ℝ} (hr : w142918 S S₁ w480636) {y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : v542217 y R D o)
    (hν : w117493 y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    v542217 (w486739 N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  w272972 _ (w772143 hr hR hN₁ hD h hν hN h1)

theorem w372630 {y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : v974137 y S Λ e) : v974137 (w486739 N y) S (N * Λ) (N * e) := by
  exact w892367 _ (w920300.v468098.w211720.w283755 fun _ => h)

theorem w908444 {y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → w889322 w (ZMod q))
    (F₂ : σ → w889322 w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : w623087 y (w889322.box (w889322.v361912 F₁) (w889322.v361912 F₂)) e) :
    w623087 (w486739 N y) (w889322.v361912 (w273877 F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := w623087.v663963 (v477383.w546029 (w642807 σ q q₂ N)) (w827935 fun _ : Fin N => h) X hX
  have key : (v663963 (w642807 σ q q₂ N) (v477383.w546029 _)
      (w889322.v361912 fun _ : Fin N => w889322.box (w889322.v361912 F₁) (w889322.v361912 F₂))).Y X = (w889322.v361912 (w273877 F₁ F₂ N)).Y X := by
    rw [w508475 (w273877 F₁ F₂ N) X hX]
    show w381257 Finset.univ (fun i => (w889322.box (w889322.v361912 F₁) (w889322.v361912 F₂)).Y fun o => w642807 σ q q₂ N (X o) i) =
      w381257 Finset.univ (fun i => (w889322.v361912 fun s : σ ⊕ σ => w273877 F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have w512847 : w369767 fun o => w940985 σ q q₂ N (X o) i :=
      ((w834876 (E := fun i o => w940985 σ q q₂ N (X o) i)).mp
        (v477383.w723595 (v477383.w546029 (w940985 σ q q₂ N)) X hX)).1 i
    have e0 := w920300.w450190.w469667 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ w512847
    calc (w889322.box (w889322.v361912 F₁) (w889322.v361912 F₂)).Y (fun o => w642807 σ q q₂ N (X o) i)
        = (w889322.v361912 fun s => Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => w940985 σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show w381257 Finset.univ _ = w381257 Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem w220588 {sc : w816080} {y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : w648824.w974681 sc (Sum.elim p₁ p₂)
      (v663963 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (w080701.w546029 _) y) lo U δ) :
    w648824.w974681 sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (w486739 N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (w671685 J i)
  have h2 := w582637 (Nat.cast_nonneg _) hi
  have h3 := w854150 h2 (v477383.w546029 (w940985 σ q q₂ N))
  have h4 := w522502 h3 (w026727 (Γ := fun k => ZMod (Q k)))
  have w887369 : (fun i : Fin N => w889322.v361912 fun s : σ ⊕ σ => (J (s.swap, i)).tow223076.tow889322) =
      fun i => w889322.v361912 fun s => (w671685 J i s).tow223076.tow889322 := by
    funext i
    exact congrArg w889322.v361912 (funext fun s => by cases s <;> rfl)
  have h5 := w639799 (w005195 := w889322.v361912 fun k => (J k).tow223076.tow889322) (y' := w486739 N y) h4
    (fun A hA => by
      rw [w508475 _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, w889322 w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (w889322.v361912 G).Y fun o i s => A o (s.swap, i)) w887369)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine w710801 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem w334821 {sc : w816080} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → w189047} {c : ℝ≥0} {δ₁ : ℝ}
    {y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, w551197 w sc q₃ ((b α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) →
      Le w502544 y (w889322.smul c (w889322.v361912 fun α => (ζ α).tow889322)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, w551197 w sc q₃ ((b k.1).w321324 h η), (∀ k, w648824.w464626 (ζ k)) →
      Le (w603319 (w282623 (σ₀ := σ) (w161764 σ q₃ N))) (w486739 N y) (w889322.smul c (w889322.v361912 fun k => (ζ k).tow889322))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := w582637 (Nat.cast_nonneg _) hi
  have h3 := w854150 h2 (v477383.w546029 (w140270 σ q₃ N))
  have h4 := w522502 h3 (w642807 σ q q₂ N)
  have h5 := w639799 (w005195 := w486739 N y) (y' := w889322.smul c (w889322.v361912 fun k => (ζ k).tow889322)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (w889322.v361912 fun k => (ζ k).tow889322).Y D =
        w381257 Finset.univ fun i => c • (w889322.v361912 fun α => (ζ (α, i)).tow889322).Y fun o => w140270 σ q₃ N (D o) i
      rw [w499039 _ D hD]
      show c • w381257 Finset.univ (fun i => (w889322.v361912 fun α => (ζ (α, i)).tow889322).Y fun o α => D o (α, i)) = _
      rw [w357961.w080701.w368836.w024786]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine w710801 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (w453241 σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (w453241 σ q q₂ (Sum.inr α, i).1))).symm)

end w920300.v599355.w046837

