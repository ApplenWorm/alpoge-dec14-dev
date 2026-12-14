import P.M04418
import P.M46860
import P.M77653

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w117227
open Matrix MvPolynomial Filter Topology w581521.H
open w810138.F (w340002 v343061)
open w228282 (w978083)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
variable {D : w063846} (C : D.v410370) {𝒰 : Ultrafilter ℕ} {y : ℕ → w295602 D.n ℝ} {c₁ : Fin (C.r 3)}

theorem w843952 (dq : w810138.w527224.w721935) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : w978083 w340002 𝒰 (fun m => v343061 (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ v343061 (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (w428646 h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.w344779 _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (w924825 h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have w309973 := dq _ _ D.X (C.θ 3) w340002 w657967 fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (v080436.w392296 C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (w309973 k P hP v)
      rintro Q ⟨w087246, w105579, w358612⟩
      refine (h Q w105579).2 (.of_forall fun m => ?_)
      show eval (v343061 (C.θ 3) c₁ (y m)) Q = 0
      rw [v080436.w489201, v080436.w615984 w087246, w358612 _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [v080436.w489201, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem w593362 {M a : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} (w160042 : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : w295602 D.n ℝ) (i : Fin (C.r 3)) :
    v066965 C M 𝒜 c₀ x (.inr (0, c₁, i)) = v343061 (C.θ 3) c₁ x i := by
  show v343061 (C.θ 3) c₁ (w343542 (𝒜 0) *ᵥ x) i = _
  rw [w160042, L.w261683, one_mulVec]

theorem lift (lim : w228282.w719631) (w499190 : w681056) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : w295602 D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : w978083 w340002 𝒰 (fun m => v343061 (C.θ 3) c₁ (y m)) (v343061 (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ}
    (w160042 : 𝒜 0 = 1) (lv : w816164 M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → w295602 D.n ℝ,
      w978083 w340002 𝒰 (fun m => v066965 C M 𝒜 c₀ (x m)) (v066965 C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        v343061 (C.θ 3) c₁ (x m) = v343061 (C.θ 3) c₁ (y m) ∧ w810138.w478944 (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, w079641⟩ := w499190 D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ w340002 𝒰 _ w657967).2 _ h).2 _ (v066965 C M 𝒜 c₀ p) fun j =>
    w012919 (fun t ht => (le_sup_right : _ ≤ w340002 ⊔ _) (Subfield.subset_closure ht)) (w079641 c₁ j p1)
  have h2 : w978083 w340002 𝒰 z (v066965 C M 𝒜 c₀ p) := w230990 hz .inr
  obtain ⟨q, w087246, -⟩ := lv.2.1
  obtain ⟨T, T1, w074002⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans w087246)).1.model.w344779 p hp
  have e1 := (w924825 h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 w074002 i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = v343061 (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (w951696 hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (w593362 C w160042 c₀ p i)
  have w694113 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ v066965 C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ w340002 𝒰 _ w657967).2 _ h2).1, e1] with m w747348 w583709
    exact l1 _ (w853200.2 fun Q e => (w201548 _ Q).symm.trans (w747348 _ (w228282.w919769.v109832.2 ⟨Q, rfl⟩) ((w201548 _ Q).trans e))) ⟨T, T1, w583709⟩
  obtain ⟨x, hx⟩ := w694113.choice
  refine ⟨x, w214809 h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m w747348 w583709 w462446
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (w593362 C w160042 c₀ (x m) i).symm.trans ((congrFun w747348.2.2 _).trans (w583709 i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero w462446 w462446 ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨w747348.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' w462446, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end w581521.Z.w117227
