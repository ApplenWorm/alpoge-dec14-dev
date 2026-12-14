import P.M35156
import P.M31999

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w892357 w810138.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}

theorem w088002 {n : ℕ} (γ δ : w473129 n) (y : w295602 n ℝ) : v089970 (δ * γ) y = v089970 δ (v089970 γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [v089970, this, mulVec_mulVec]
theorem w765056 {n : ℕ} (y : w295602 n ℝ) : v089970 1 y = y := by
  have : (1 : w473129 n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [v089970, this, one_mulVec]
theorem w129485 (x : B.P r) : v481252 1 1 x = x := Prod.ext (w228282.v834731 _) (w765056 _)
theorem w873907 (a : w481439) {γ γ' : w810138.w467740 (g + r)} (h : w228282.w419489 γ) (h' : w228282.w419489 γ') (δ δ' : w473129 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    v481252 (γ' * γ) (δ' * δ) x = v481252 γ' δ' (v481252 γ δ x) := Prod.ext (w228282.w963817 a.G a.l h h' hx.1) (w088002 _ _ _)
theorem w764554 (a : w481439) {γ : w810138.w467740 (g + r)} (h : w228282.w419489 γ) (δ : w473129 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    v481252 γ⁻¹ δ⁻¹ (v481252 γ δ x) = x := by rw [← w873907 a h (w228282.w208700 a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, w129485]
theorem w912113 (lv : F.w249175) (D : w063846) {M' : ℕ} (h : M' ∣ M) : D.w499190 M ≤ D.w499190 M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem w884074 {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ w059429 M W := ⟨1, one_mem _, 1, one_mem _, x, h, (w129485 x).symm⟩
theorem w253176 {W W' : Set (B.P r)} (h : W ⊆ W') : w059429 M W ⊆ w059429 M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem w568053 (a : w481439) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ w059429 M W) : ∃ x ∈ W, x ∈ w059429 M {z} ∧ z ∈ w059429 M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (w764554 a (w228282.w822929 a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem w573963 (a : w481439) {W : Set (B.P r)} (hW : W ⊆ B.X r) : w059429 M (w059429 M W) ⊆ w059429 M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (w873907 a (w228282.w822929 a.l u') (w228282.w822929 a.l u) _ _ (hW c)).symm⟩
theorem w625678 (a : w481439) {l : B.L r} {x : B.P r} (h : w668408 l x) (u : w228282.v482476 g 𝔲 ≤ l.1) : w240665 𝔲 x ≤ l :=
  ⟨sup_le (h.1.w731507 a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem w031880 (w749342 : w432984) (l1 : w436873) (w419095 : w228282.w642562.w886607 𝔲) {γ : w810138.w467740 (g + r)} (h : w228282.w419489 γ) {δ : w473129 B.D.n} (h' : δ ∈ B.D.w499190 3)
    {x : B.P r} (hx : x ∈ B.X r) : v481252 γ δ x ∈ B.X r ∧ v481252 γ δ '' v460018 (w240665 𝔲 x) x = v460018 (w240665 𝔲 (v481252 γ δ x)) (v481252 γ δ x) ∧
      w457948 (w240665 𝔲 (v481252 γ δ x)) (v481252 γ δ x) = w457948 (w240665 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (w749342 g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, w823203⟩ := t2 (w240665 𝔲 x)
  obtain ⟨-, -, w748634, w874698, w673434⟩ := w823203 x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 w419095 x hx).1).1
  rw [w673434 𝔲 rfl] at w748634 w874698
  exact ⟨(t1 x hx).1, w748634, w874698⟩
theorem w892357.w812906.move {l : B.L r} {w271382 t} {x z : B.P r} {x'} (l1 : w436873) (h : w812906 l w271382 t x x') (hz : z ∈ v460018 l x) : w812906 l w271382 t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {w060384 : Set A → Prop} (n1 : w966260) (no : w937705 X 𝓕)
theorem w156225 {W Z : Set A} (h : w060384 Z) (s : W ⊆ Z) : w316019 X 𝓕 w060384 W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem w523262 {W Z : Set A} (h : IsLeast {Z | w060384 Z ∧ W ⊆ Z} Z) : w316019 X 𝓕 w060384 W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (w156225 h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem w920557 (w060384 : Set A → Prop) {V W₀ : Set A} (h : w989219 X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ w061664 X 𝓕 w060384 V W ∧ w316019 X 𝓕 w060384 W ≤ w316019 X 𝓕 w060384 W₀ := by
  have w236842 : BddAbove (dim X 𝓕 '' {W | w989219 X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ w316019 X 𝓕 w060384 W ≤ w316019 X 𝓕 w060384 W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w247127, w187560, w850106, w392929⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) w236842
  refine ⟨W, w187560, ⟨w247127, w850106, fun W' u v w => lt_of_le_of_lt w392929 (not_le.1 fun z => ?_)⟩, w392929⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W w247127).2 W' u v) (not_lt.2 ((le_csSup w236842 ⟨W', ⟨u, w187560.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem w014075.w354024 (G : w228282.w486896) (k : w228282.w582045) (S : w014075) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.v714144 w340002 p, S.w627172 w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.w344779 p hp
  obtain ⟨e, he⟩ := G.f.w861669 (Finset.univ.image (v343061 S.θ c₀ p))
  have m : ∀ c, v343061 S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (v343061 S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, w838305, L, f1, -, f2⟩ := he _ (v343061 S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (w228282.w229980 w340002 T) (by
      simp only [map_prod, eval_X, v343061]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, w228282.Over w340002 P → eval (v343061 S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have w210557 : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → w228282.Over w340002 P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [w228282.w949402, w228282.w145791 u, v, mul_zero])
  obtain ⟨w, w247127, w187560, w850106⟩ := w228282.w286968 (c₀ := c₀) S.model S.v974390
    (by
      have := z (MvPolynomial.X c₀ - 1) (w228282.v109832.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [v343061, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using w838305⟩ fun j P u o v => w210557 j P u o (v p hp)
  refine ⟨w, ⟨w247127, ?_⟩, (w228282.w918285 k.hRK (S.model.ne w w247127)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := w210557 j P u o v
    rw [← w850106, w228282.w949402, w228282.w145791 u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero w187560))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← w850106]; exact (div_div_div_cancel_right₀ w187560 _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact w228282.w996827 (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := w340002))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end w175273
