import P.M95339
import P.M57282
import P.M32512

namespace w217432.w412742

open Filter w711555 Algebra.TensorProduct
open scoped TensorProduct

def w929107 (Φ : ∀ (p : ℕ) [Fact p.Prime], (w340002 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (w340002 →+* PadicAlgCl p) → Prop}

theorem w929107.mono (h : w929107 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : w929107 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem w929107.v873474 (h : w929107 Φ) (k : w929107 Ψ) : w929107 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem w929107.v376620 (k : ∀ p [Fact p.Prime] e, Ψ p e) : w929107 Ψ := .of_forall fun _ p _ _ e => k p e

theorem w929107.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (w340002 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, w929107 (Φ j)) : w929107 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : w870640} [NumberField M]

theorem w955605 (z : M) : w929107 fun _ _ e => ‖e (algebraMap M w340002 z)‖ ≤ 1 :=
  (w759631.w785717 z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M w340002))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure w728443 {p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] w340002) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : w340002 →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] w340002}

omit [NumberField M] in
theorem w728443.symm (h : w728443 x e r w w') : w728443 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem w728443.trans (h : w728443 x e r w w') (k : w728443 x e r w' w'') : w728443 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using v707039 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem w728443.v419109 (h : w728443 x e r w w') (hr : 0 ≤ r) : w728443 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem w965740 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact v707039 (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem w994276 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : w929107 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] w340002, w728443 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .v376620 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (w955605 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨v707039 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact v707039 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      w965740 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem w907131 (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : w929107 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] w340002, w728443 x e r u u' → w728443 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .v376620 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((w994276 x hx a).v873474 (w994276 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      w965740 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨w747348, w583709, w462446⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨v707039 a1 w747348, ?_, ?_⟩
    · convert v707039 a2 w583709 using 2
      ring
    · convert v707039 a3 w462446 using 2
      ring

end w217432.w412742
