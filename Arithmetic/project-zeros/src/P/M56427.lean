module

public import P.M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w883257
open v747052
universe u
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def v645707 (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ v089970 M.W k x = 0 ∧ v089970 M.W p x = y

private theorem w049889 {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem v645707.gen {U} (hU : U ∈ 𝒰) : v645707 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem v645707.v906890 : v645707 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem v645707.map (t : Matrix κ ι R) {A : M.Sub ι} (h : v645707 𝒰 A) : v645707 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, w963817, and_assoc]⟩

theorem v645707.v663963 (t : Matrix κ ι R) {B : M.Sub κ} (h : v645707 𝒰 B) : v645707 𝒰 (B.v663963 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), w996693 R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.v205885, hB, w668979, w015096, w237600, w680580, add_zero,
    add_neg_eq_zero, w491894, w049889, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.v909321, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem v645707.v479243 {A B : M.Sub ι} (h : v645707 𝒰 A) (h' : v645707 𝒰 B) : v645707 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.v836936, Submodule.mem_sup, hA, hB, w668979, w015096, w237600, add_zero,
    zero_add, w049889, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem v645707.v467638 {A B : M.Sub ι} (h : v645707 𝒰 A) (h' : v645707 𝒰 B) : v645707 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.v105341, Submodule.mem_inf, hA, hB, w668979, w015096, w237600, w680580,
    add_zero, zero_add, add_neg_eq_zero, w049889, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem w889969 {A : M.Sub ι} (h : v968609 𝒰 ι A) : v645707 𝒰 A := by
  induction h with
  | gen hU => exact v645707.gen hU
  | bot => exact v645707.v906890
  | inf _ _ ha hb => exact ha.v467638 hb
  | sup _ _ ha hb => exact ha.v479243 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.v663963 t

theorem v645707.fin {A : M.Sub ι} (h : v645707 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.v361912 U ⊓ Sub.v663963 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, w996693 R e'.symm * k * w996693 R g, p * w996693 R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.v501117]
  simp only [Sub.v105341, Submodule.mem_inf, Sub.v089462, Sub.v205885, Sub.v254729,
    Submodule.mem_bot, w963817, w491894]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end w357961.w883257
