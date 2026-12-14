import P.M23627
import P.M99357
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace v286093
open w810138.F

theorem w660881 (p2 : w260135) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (w097175 : v827334 X θ 𝒯)
    {𝒞 : Set (Set A)} (w : w810138.F.w989219 X (w357546 θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, w810138.F.v556251 X (w357546 θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have w355409 : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨w355409 a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v w573381 nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 w097175).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (w573381 ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem w729383 (p2 : w260135) (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (alg : w655437) : G.w993623 := by
  classical
  intro D M κ _ θ 𝒯 m0 w894543 b
  have w743629 := fun U y o => (alg D M κ θ 𝒯 m0 w894543 b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact w743629 U y o, fun W w => ?_⟩, fun W 𝒞 w => w660881 p2 b.model w⟩
  have w355409 : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.w496948 U y ∧ W ⊆ w059429 (D.w499190 M) (D.v460018 U y) ∧ D.w457948 U y = m :=
    ⟨_, ⊤, y₁, ⟨w355409 h₁, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩, fun v h => w828154 _ _ ⟨w355409 h, L.w889875⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.w499190 M, ∀ x ∈ D.v460018 U y ∩ v089970 γ '' D.v460018 U' y', ∃ V ≤ U, D.w496948 V x ∧
      D.v460018 U y ∩ v089970 γ '' D.v460018 U' y' = D.v460018 V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := v159054 lv w599009 (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.w733777 ((w497427 D U y o).1 x hx.1).1 ((w497427 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← w898133 hx.1.2, ← w898133 hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.w442435.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.w442435.le a.2).1⟩, a.1, (L.w442435.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := w660881 p2 b.model w ((Set.to_countable
    {γ ∈ D.w499190 M | (D.v460018 U y ∩ v089970 γ '' D.v460018 U' y').Nonempty}).image
      fun γ => w059429 (D.w499190 M) (D.v460018 U y ∩ v089970 γ '' D.v460018 U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (w743629 V x a).1) fun v w573381 => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s w573381
    obtain ⟨δ', a', x', hx', f⟩ := s' w573381
    have m : x ∈ D.v460018 U y ∩ v089970 (δ⁻¹ * δ') '' D.v460018 U' y' :=
      ⟨hx, x', hx', by rw [w963817, ← f, ← w963817, inv_mul_cancel, v834731]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨w148394, em⟩ := (w497427 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((w497427 D V x a).2.1 U w148394 fun v h => ⟨h.1, w627527 le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [w898133 hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, w573381, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset w573381).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (w963817 _ _ _).symm⟩
end v286093

end w581521
