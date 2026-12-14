module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w112133
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494

theorem w300627 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
    {a : L →+* w687479} {ψ : K →+* F} {g : ℕ} (hL : w282408) (hB : w202453) (hψ : w475692 a ψ)
    (m : w219925 L K g) (σ : w687479 →+* ℂ) :
    m.w484065 (σ.comp a) = w144350 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis w713276 σ).symm

theorem w918089 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
    {a : L →+* w687479} {ψ : K →+* F} {g : ℕ} (hL : w282408) (hB : w202453) (hψ : w475692 a ψ)
    (m : w219925 L K g) (hm : m.v703907) : v024771 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr w713276, fun σ => ?_⟩
  rw [← w300627 hL hB hψ m σ]
  exact hm _

theorem w370779 (k : w997902) (K : w186652) [NumberField K] (A : w864268 K)
    (m : w219925 K A.v777681 A.dim) (hm : m.v703907) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F) (ψ : A.v777681 →+* F),
      w475692 (algebraMap K w687479) ψ ∧ w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      v024771 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ v489386 A (algebraMap K w687479) ψ A.dim := by
  have K₀ := k.tow872074
  obtain ⟨R, C, w512847⟩ := k.w997868
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := w512847 0 K A
  obtain ⟨M₀, w411912, hω⟩ := K₀.w349535
  have hM : 0 < 2 * n * M₀ A.dim := by have := w411912 A.dim; positivity
  have w717726 : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.w652783 _ _ hM τ w717726 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ w717726 hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ w717726 hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.w273570 E F a j _ φ₀ x₀ sp
  have r := w918089 K₀.w566188 K₀.w009575 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.w269093.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.w537401 _ _ hM τ w717726 hτ E x hx K F A _ u ψ j hg' b⟩

end w439130.w611278.v274497.w112133
