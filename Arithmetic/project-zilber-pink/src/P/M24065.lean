module
public import P.M45971
public import P.M64431

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w357961.w080701 w357961.w080701.v724198 w357961.w080701.w063112

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def w006034 [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → w131897 → ZMod m) (V : σ → w131897 → O) : Prop :=
  w369767 (fun o α => E α o) ∧ ∀ α, v780494 (fun o => E α o ≠ f (V α o)) ≤ τ

namespace w492073

theorem w665673 {Γ Δ : Type} {Y : w131897 → Δ} {Z : w131897 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    w704569 Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev w130799 (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : w778835 D n ≃ ZMod n × w130799 D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def w518727 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def w400912 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : w130799 D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def w127465 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × w130799 D j₀ n)) : w778835 D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - w400912 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem w838957 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem w054898 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × w130799 D j₀ n)) :
    (w127465 b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - w400912 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [w127465, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (w838957 _ _)]

theorem w522330 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × w130799 D j₀ n)) (j : {j // j ≠ j₀}) : w127465 b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [w127465, split, j.2]

theorem w730723 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (w127465 b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := w522330 b ρ j₀ u n (e, k, r) j
    have h2 := w522330 b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have w573381 := congrArg (fun x : w778835 D n => (x j₀).val) h
  simp only [w054898] at w573381
  set a := (u⁻¹ * (e - w400912 b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - w400912 b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) w573381
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) w573381
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem w659557 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × w130799 D j₀ n)) :
    ρ (w136914 b (w127465 b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((w127465 b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [w522330]
  unfold w136914
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, w054898, map_zsmul, hu, zsmul_eq_mul]
  change _ + w400912 b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem w481749 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : w778835 D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = w127465 b ρ j₀ u n ((u : ZMod m) * a + w400912 b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [w127465, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [w127465, Equiv.apply_symm_apply]
    rfl

def w005858 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × w130799 D j₀ n ≃ ZMod m × (Fin (n / m) × w130799 D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + w400912 b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - w400912 b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end w492073

open w492073 in
theorem w577091 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → w778835 D (q α)}
    (hX : w369767 fun o α => X α o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → w131897 → ZMod m) (Q : (α : σ) → w131897 → Θ α) (dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e) ∧
        w369767 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, v780494 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, w095346⟩ := hρ
  set u := w095346.unit
  have hu : ρ (b j₀) = (u : ZMod m) := w095346.unit_spec.symm
  let φ := (w518727 fun α => (split j₀ (q α)).symm).symm
  let w505485 : w131897 → ((α : σ) → w778835 D (q α)) := fun o α => X α o
  let w859325 : w131897 → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let w840385 : w131897 → ((α : σ) → w130799 D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (w505485 o) = (w859325 o, w840385 o) := fun o => rfl
  have w286148 : w369767 (v908891 w859325 w840385) := w523873 hX φ
  obtain ⟨w171588, w417225, w555993⟩ := w250976.1 w286148
  have w687071 : Indep (v908891 w859325 w840385) Z :=
    hXZ.mono (w665673 (fun x => φ x) fun o => (hφ o).symm) (w656511 Z)
  have h1 : Indep Z (v908891 w840385 w859325) :=
    (w687071.mono (w665673 (fun p => (p.2, p.1)) fun _ => rfl) (w656511 Z)).symm
  have w796827 : Indep w859325 (v908891 Z w840385) := (Indep.v084743 h1 w555993.symm).1.symm
  have w429363 : Loc (v908891 Z w840385) := w863886 w512847 w417225.1 Prod.mk
  obtain ⟨E', Q', w089491, hind, hpr⟩ := w327327 w171588 w429363 w796827 hm
  let w992674 : w131897 → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : w131897 → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => w859325 o α), (fun α => E' α o), (fun α => Q' α o))
  have w714018 : Indep w992674 w840385 :=
    hind.mono (w665673 (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (w240671 Z w840385)
  have w238598 : w369767 (v908891 w992674 w840385) := w250976.2 ⟨w089491, w417225, w714018⟩
  have hTR : Indep (v908891 T w840385) Z := by
    have h2 : Indep T (v908891 w840385 Z) :=
      hind.mono (w656511 T) (w665673 (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep w840385 Z :=
      hXZ.mono (w665673 (fun x α j => x α j.1) fun _ => rfl) (w656511 Z)
    exact (Indep.v084743 h2 h3).1
  let ψ := w518727 fun α => w005858 b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × w130799 D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + w400912 b ρ j₀ (w840385 o α), fun α o => (Q' α o, w840385 o α),
    fun α => w127465 b ρ j₀ u (q α), fun α => w730723 b ρ j₀ u (q α),
    fun α e θ => w659557 b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact w523873 w238598 ψ
  · refine hTR.mono (w665673 (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + w400912 b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (w656511 Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (w505485 o)).symm
  · refine le_trans (w344807 fun o w713276 => ?_) (hpr α)
    intro hB
    exact w713276 (w481749 b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end w883580.Field
