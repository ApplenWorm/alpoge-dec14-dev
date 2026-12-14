module

public import P.M96105
public import P.M87757

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706

def w188700 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def w794991 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    w188700 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (w188700 T).subtype

theorem w576857 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    v804236 c T n τ (fun v k => e k v (z v (σ k))) = v804236 c T n τ z := by
  have hn (v) : w361913 (c v) (fun k => e k v (z v (σ k))) = w361913 (c v) (z v) :=
    (funext fun _ => w727789 fun k => by rw [hc]).trans (w373081 _ (z v) σ)
  by_cases h : ∀ v, w361913 (c v) (z v) = τ v
  · rw [w073928 c T fun v => (hn v).trans (h v), w073928 c T h, w857491, w857491]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [w202643 c T h, w202643 c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

def w501822 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (w152394 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem w122768 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : w731238 I j)
    (v : w992292 E) :
    w501822 g (w315550 s I E j r i ω v) = w315550 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem w780538 (g : Equiv.Perm (Fin (2 ^ j))) (z : w992292 E → w152394 ρ κ I j) :
    w158275 s I E j (fun v => w501822 g (z v)) = w158275 s I E j z := by
  unfold w158275
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := w731238 I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← w122768, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → w152394 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => w501822 (g k))

theorem w699638 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ w188700 (w136502 s I E j n τ) := fun x =>
  w576857 σ (fun k _ => w501822 (g k)) (fun k => w780538 (g k)) (fun _ _ _ => rfl) x

theorem w484661 (b : Bool) {x x' : w992292 E → Fin n → w152394 ρ κ I j}
    (hx : w136502 s I E j n τ x ≠ 0) (hx' : w136502 s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := w401990 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := w401990 hx'
  obtain ⟨σ, hσ⟩ := w000300 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show w501822 (g k) (w315550 s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [w122768, hg k]
  cases b <;> simp only [v498322, v493246, w315550, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem w580724 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → w731238 I j}
    (h : v493246 s E r i ω (.inl false) = v493246 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [v493246, w315550, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => w731238.w899790 (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem w578343 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → w731238 I j}
    (h : v493246 s E r i ω (.inl true) = v493246 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [v493246, w315550, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => w731238.w899790 (h' k).2⟩

theorem w529570 (j : ℕ) : 0 < v489123 j := Real.sqrt_pos.2 (by positivity)

theorem w837916 (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    w420562 E j L = w892039 (fun e : E => e * v489123 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem w500221 (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (w646646 : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : w136502 s I E j n τ ≠ 0) :
    w462933 (w136502 s I E j n τ) (fun e : E => e * v489123 j) (M * v489123 j)
      (w188700 (w136502 s I E j n τ)) (w794991 _) := by
  have hw := (w529570 j).le
  refine ⟨h, mul_nonneg w646646 hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    obtain ⟨r', i', ω', -, rfl⟩ := w401990 hx'
    obtain ⟨rfl, rfl⟩ := w580724 ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    obtain ⟨r', i', ω', -, rfl⟩ := w401990 hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (w529570 j)
    funext k
    have h1 := congrFun he k
    simp only [v493246, w315550, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, w731238.w622120 (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := w484661 b hx hx'
    exact ⟨⟨_, w699638 σ g⟩, e⟩

end w357961.v174784.w693706
