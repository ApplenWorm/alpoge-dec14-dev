module

public import P.M96105
public import P.M87757

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706

def w188700 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def w794991 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : w188700 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (w188700 T).subtype

theorem w576857 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : v804236 c T n τ (fun v k => e k v (z v (σ k))) = v804236 c T n τ z := by
  have w810971 (v : V) : w361913 (c v) (fun k => e k v (z v (σ k))) = w361913 (c v) (z v) := by
    rw [← w373081 (c v) (z v) σ]
    exact funext fun _ => w727789 fun k => by rw [hc]
  by_cases h : ∀ v, w361913 (c v) (z v) = τ v
  · rw [w073928 _ _ h, w073928 _ _ fun v => (w810971 v).trans (h v), w857491, w857491,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [w202643 _ _ h, w202643 _ _ fun h' => h fun v => (w810971 v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

def w501822 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (w152394 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem w122768 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : w731238 I j) (v : w992292 E) :
    w501822 g (w315550 s I E j r i ω v) = w315550 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem w780538 (g : Equiv.Perm (Fin (2 ^ j))) (z : w992292 E → w152394 ρ κ I j) :
    w158275 s I E j (fun v => w501822 g (z v)) = w158275 s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = w315550 s I E j r i ω ↔ (fun v => w501822 g (z v)) = w315550 s I E j r i (g • ω) := by
    simp only [funext_iff, ← w122768, Equiv.apply_eq_iff_eq]
  by_cases hz : z = w315550 s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → w152394 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => w501822 (g k))

theorem w699638 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ w188700 (w136502 s I E j n τ) :=
  w576857 σ (fun k _ => w501822 (g k)) (fun k => w780538 (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem w221123 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → w731238 I j) (v : w992292 E) : move σ g (v493246 s E r i ω v) =
      v493246 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => w122768 ..

theorem w484661 (b : Bool) {x x' : w992292 E → Fin n → w152394 ρ κ I j} (hx : w136502 s I E j n τ x ≠ 0)
    (hx' : w136502 s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := w401990 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := w401990 hx'
  obtain ⟨σ, hσ⟩ := w000300 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (w221123 ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [v498322] at hk <;> simp only [v493246, w315550, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem w580724 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → w731238 I j}
    (h : v493246 s E r i ω (.inl false) = v493246 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, v493246, w315550, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => w731238.w899790 (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem w578343 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → w731238 I j}
    (h : v493246 s E r i ω (.inl true) = v493246 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, v493246, w315550, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => w731238.w899790 (funext (h k).2)⟩

theorem w529570 (j : ℕ) : 0 < v489123 j := Real.sqrt_pos.2 (by positivity)

theorem w837916 (E : Finset ℝ) (j : ℕ) (L : ℝ) : w420562 E j L = w892039 (fun e : E => e * v489123 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem w500221 (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (w646646 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : w136502 s I E j n τ ≠ 0) : w462933 (w136502 s I E j n τ) (fun e : E => e * v489123 j) (M * v489123 j)
      (w188700 (w136502 s I E j n τ)) (w794991 _) where
  ne := h
  w625194 := mul_nonneg w646646 (w529570 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (w529570 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (w529570 j).le⟩
  w030617 x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    obtain ⟨r', i', ω', -, rfl⟩ := w401990 hx'
    obtain ⟨rfl, rfl⟩ := w580724 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    obtain ⟨r', i', ω', -, rfl⟩ := w401990 hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [v493246, w315550, ← hi]
    rw [w731238.w622120 (hmono _ (le_of_mul_le_mul_right hee (w529570 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := w484661 b hx hx'
    ⟨⟨_, w699638 σ g⟩, hg⟩

end w357961.v174784.w693706
