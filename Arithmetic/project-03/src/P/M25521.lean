module
public import P.M53833
public import P.M86639

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

private def w080267 : v819083 w687479 where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem w601305 : w183708 := by
  intro K₀ hB hS hP hI ⟨R, C, w512847⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, w511153⟩ := w892818.w744370 (algebraMap K w687479) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.v777681) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := w892818.w918089 K₀.w566188 K₀.w009575 hψ m hm
    exact ⟨w687479, _, _, ψ, w080267, hψ, w511153, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [w080267.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := w512847 0 K A
  obtain ⟨M₀, w411912, hω⟩ := K₀.w349535
  have hM : 0 < 2 * k * M₀ A.dim := by have := w411912 A.dim; positivity
  have w717726 : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.w652783 _ _ hM τ w717726 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ w717726 hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ w717726 hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.w273570 E F a j _ φ₀ x₀ sp
  have r := w892818.w918089 K₀.w566188 K₀.w009575 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ w717726 hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, w609610⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.w827251 K (algebraMap K w687479)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.w269093.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p w609610, hG⟩

end w439130.w611278.w561494
