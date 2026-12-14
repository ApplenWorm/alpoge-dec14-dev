module

public import P.M12343
public import P.M72641

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {ι X w613442 w881715 : Type} [Fintype X]

def w899098 (z : X) : ℕ := Fintype.equivFin X z
lemma w815024 : (w899098 : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma w572574 (z : X) : w899098 z < card X := Fin.is_lt _

def w449639 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, w527648 (w899098 y) (a (ρ y)) (a y)

lemma w836875 (ρ : Equiv.Perm X) : (∀ y i, w449639 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, w527648 (w899098 y) (b (ρ y)) (b y)) ↔ b = w449639 ρ) ∧
    ∀ y z, w449639 ρ y 0 = w449639 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := v516095 ρ⁻¹ w899098 w815024 w572574
  have w560602 : ∀ b : X → Fin 3 → ℕ, (∀ y, w527648 (w899098 y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => w527648 (w899098 (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (w560602 a).2 rfl
  obtain rfl : w449639 ρ = a := (w560602 _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, w527648 (w899098 y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, w449639 ρ y 1 = n → ∃ u, w449639 ρ u 1 = 0 ∧ w449639 ρ u 0 = w449639 ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold w527648 at this
      obtain ⟨u, u1, w780697, w991243⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, w991243.of_apply_right⟩
  refine ⟨a1, w560602, fun y z h => ?_⟩
  obtain ⟨u, u1, w780697, w991243⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact w991243.symm.trans v3

omit [Fintype X] in
lemma w347282 {μ σ : X → X} (hμ : μ.Involutive) (w955580 : ∀ z, μ z ≠ z) (w186996 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => w955580 z h.symm
  | one => exact fun z h => w186996 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def v992182 (μ σ : X → X) (z : X) : F := v777704 (w449639 (μ ∘ σ) z 0 < w449639 (μ ∘ σ) (μ z) 0)

lemma w853784 {μ σ : X → X} (hμ : μ.Involutive) (w955580 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (w186996 : ∀ z, σ z ≠ z)
    (z : X) : v992182 μ σ (μ z) = v992182 μ σ z + 1 ∧ v992182 μ σ (σ z) = v992182 μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := w836875 (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, w449639 (μ ∘ σ) (μ (σ y)) 0 = w449639 (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : w449639 (μ ∘ σ) z 0 ≠ w449639 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact w347282 hμ w955580 w186996 hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [v992182, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma w189274 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, w843220 (a · i))
    (hb : ∀ i, w843220 (b · i)) : w646382 (400 * (w + 1)) fun x =>
      v777704 (w527648 e (fun i => w733006 fun t => b x (i, t)) fun i => w733006 fun t => a x (i, t)) := by
  have v : w843220 fun z : ι ⊕ Unit → F => z (.inr ()) := .v910903 _
  have z : ∀ i : Fin w, w843220 fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, w843220 fun _ : ι ⊕ Unit → F => w687516 w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).w876644 (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).w876644 (κ := ι ⊕ Unit) Sum.inl
  have test := w242364 v (w782360 (w195602 w (B 1) z (A 1) (.const 1)) (w195602 w (A 2) z (B 2) (.const 1)))
    (w782360 (w195602 w c z (A 0) (.const 0)) (w782360 (w195602 w z z (A 1) (.const 0)) (w195602 w z z (B 2) (.const 0))))
  simp only [w591477] at test
  refine w550935 (w243959 (w782360 (w782360 (w195602 w (B 0) z (A 0) (.const 0)) (v810778.w285766.w452360 w (A 0) c (.const 0) v)) test)
    (fun x _ => v777704 (w733006 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : w733006 (0 : Fin w → F) = 0 := by simp [w410035]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, w042790 he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, w381184, w527648]
  eta_reduce
  generalize (w733006 fun t => a x (0, t)) = a0, (w733006 fun t => a x (1, t)) = a1, (w733006 fun t => a x (2, t)) = a2,
    (w733006 fun t => b x (0, t)) = w277002, (w733006 fun t => b x (1, t)) = w747348, (w733006 fun t => b x (2, t)) = w583709, (u () = 1) = g
  clear test
  grind

lemma w118530 [Fintype w613442] [Fintype w881715] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → w613442 → F}
    {S : (ι → F) → X → w881715 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, w843220 (T · z k)) (hS : ∀ z k, w843220 (S · z k))
    (hr : ∀ z, w843220 (r · z)) (hr' : ∀ z, w843220 (r' · z)) (ho : ∀ z, w843220 (o · z)) (μ σ : (ι → F) → X → X) :
    v747052 (fun x => w427199 (T x) (r x) (μ x) ∧ w427199 (S x) (r' x) (σ x))
      (20000 * card X * (card w613442 + card w881715 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = v992182 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, w051011, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, w843220 (U n · z i) := fun _ _ _ => .v910903 _
  have f1 := w440802 hX.le (fun z k => (hT z k).w876644 Sum.inl) (fun z => (hr z).w876644 Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := w440802 hX.le (fun z k => (hS z k).w876644 Sum.inl) (fun z => (hr' z).w876644 Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have w207706 := w624417 fun z => w782360 (w189274 ((w572574 z).trans hX) (u 0 z) (u 2 z))
    (v810778.w285766.w452360 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).w876644 Sum.inl))
  refine (v747052.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).v873474 ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).v873474 (v747052.v376620 w207706 fun _ _ => .rfl))) (fun x t => w687516 w (w449639 (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card w613442 = k, card w881715 = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := w836875 (Function.Involutive.toPerm _ h.1.w236211 * Function.Involutive.toPerm _ h.2.w236211)
  have w479862 : ∀ y i, w733006 (w687516 w (w449639 (μ x ∘ σ x) y i)) = w449639 (μ x ∘ σ x) y i := fun y i => w042790 ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, v992182, w381184]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, w733006 (fun t => b (0, z, i, t)) = w449639 (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => w733006 fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (w348184 (e0 z i)) t, (e1 ..).trans (congrFun (w348184 (e0 _ i)) t),
      (e2 ..).trans (congrFun (w348184 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, w479862]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end w357961.v810778.v335278
