module
public import P.M32837

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial w304926

theorem w302423 : w757297 := by
  intro hC hT hG hM X b s d K 𝒟 ζ x S 𝒯 L _ Γ w hΓ hw hζ hζ' hx
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (w932981 s) K).injective
  have inv : ∀ φ {a c}, 𝒯.v220501 (false, φ) = a → (a, c) ∈ Γ → w (false, φ) = c ∧ c ≠ 0 ∧ (a⁻¹, c⁻¹) ∈ Γ := by
    rintro φ _ c rfl h
    have h1 : ((𝒯.v220501 (false, φ))⁻¹, w (true, φ)) ∈ Γ := (hw (true, φ)).2
    have h2 : (𝒯.v220501 (false, φ) * (𝒯.v220501 (false, φ))⁻¹, c * w (true, φ)) ∈ Γ := Γ.mul_mem h h1
    rw [mul_inv_cancel₀ (hw _).1] at h2
    have h3 := w915665 hΓ h2 Γ.one_mem
    exact ⟨w915665 hΓ (hw _).2 h, left_ne_zero_of_mul_eq_one h3, eq_inv_of_mul_eq_one_right h3 ▸ h1⟩
  have w044465 : (ζ, w w354657) ∈ Γ := (hw w354657).2
  have w322294 : ∀ i, (x i, w (w132744 i)) ∈ Γ := fun i => (hw (w132744 i)).2
  have w899098 := fun i => inv (.inr (.inr (.inr (.inl (i, false))))) rfl (w322294 i)
  have w111935 := fun i => inv (.inr (.inr (.inr (.inl (i, true))))) (a := 1 - x i) (c := 1 - w (w132744 i)) rfl
    (Γ.sub_mem Γ.one_mem (w322294 i))
  have eg : ∀ i j, ∃ c, (𝒟.D j (x i), c) ∈ Γ := fun i j => by
    by_cases h : 𝒟.D j (x i) = 0
    · exact ⟨0, h ▸ Γ.zero_mem⟩
    · have h1 : (w892626 (𝒟.D j (x i)), _) ∈ Γ := (hw (false, .inr (.inr (.inr (.inr (.inl (i, j))))))).2
      rw [w892626, if_neg h] at h1
      exact ⟨_, h1⟩
  choose g hg using eg
  generalize w w354657 = ζ' at hζ' w044465 ⊢
  generalize hx' : (fun i => w (w132744 i)) = x'
  simp only [congrFun hx'] at w322294 w899098 w111935
  obtain ⟨t1, t2⟩ := hT K L Γ ζ ζ' x x' (fun i j => 𝒟.D j (x i)) g w044465 fun i => ⟨w322294 i, (w899098 i).2.2, hg i⟩
  obtain ⟨g1, g2⟩ := hG K 𝒟.D ζ x hζ
  have bs : ∀ c : v719381 d, c.w466165 ζ' x' g ≠ 0 →
      c.v929462 ζ x ≠ 0 ∧ c.v929462 ζ' x' ≠ 0 ∧ ((c.v929462 ζ x)⁻¹, (c.v929462 ζ' x')⁻¹) ∈ Γ := fun c hc => by
    have h0 : c.v929462 ζ x ≠ 0 := fun h => hc (funext fun j => hΓ _ (by
      have := (t1 c).2.2 j
      rwa [← g1, h, map_zero] at this))
    exact ⟨h0, (inv (.inr (.inr (.inl c))) (if_neg h0) (t1 c).1).2⟩
  obtain ⟨A, hA⟩ := hM L g fun j => by
    obtain ⟨P, hP⟩ := hx j
    refine ⟨fun i => aeval x' (pderiv i P), funext fun l => ?_⟩
    have h1 := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.mul_mem (w409726 w322294 (pderiv i P)) (hg i l)
    have h2 := hC K _ (𝒟.D l) x P
    rw [hP, 𝒟.coord] at h2
    refine w915665 hΓ (a := if l = j then 1 else 0) ?_ ?_
    · rw [h2, Finset.sum_apply]
      rwa [Prod.ext (Prod.fst_sum (s := Finset.univ)) (Prod.snd_sum (s := Finset.univ)) (y := (_, _))] at h1
    · rw [Pi.single_apply]
      split_ifs
      exacts [Γ.one_mem, Γ.zero_mem]
  refine ⟨g, A, ⟨hζ', fun i => ⟨(w899098 i).2.1, fun h => (w111935 i).2.1 (by rw [h, sub_self])⟩, fun c hc => (bs c hc).2.1⟩,
    hA, fun H hH => ?_⟩
  have hb := fun a => bs (H a) fun h => hH (Matrix.det_eq_zero_of_row_eq_zero a fun j => by
    rw [Matrix.of_apply, h, smul_zero, Pi.zero_apply])
  have pj := t2 H fun a => (hb a).2.2
  have w271445 : v882934 ζ x (fun i j => 𝒟.D j (x i)) H ≠ 0 := fun h => hH (hΓ _ (h ▸ pj))
  have v0 : ∀ a, (H a).val ζ x ≠ 0 := fun a => pow_ne_zero _ (hb a).1
  have w743629 : ∀ a, w342508 ζ x (H a) = (H a).val ζ x := fun a => if_neg (v0 a)
  have p0 : ∏ a, (H a).val ζ x ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => v0 a
  have w797778 : 𝒟.det (fun a => w342508 ζ x (H a)) =
      (∏ a, (H a).val ζ x) * v882934 ζ x (fun i j => 𝒟.D j (x i)) H := by
    simp only [w743629]
    exact g2 H fun a => (hb a).1
  obtain ⟨π, hπ⟩ := 𝒯.full H (w797778 ▸ mul_ne_zero p0 w271445)
  refine ⟨⟨_, hπ⟩, π, fun a => (inv (.inr (.inl (H (π a)))) (w743629 _) (t1 _).2.1).1, ?_⟩
  have h1 : ((∏ i, w342508 ζ x (H (π i))) / 𝒟.det fun i => w342508 ζ x (H (π i)), _) ∈ Γ :=
    (hw (w787979 ⟨_, hπ⟩ 2)).2
  have h2 : (𝒟.det fun i => w342508 ζ x (H (π i))) =
      ((Equiv.Perm.sign π : ℤ) : K) * 𝒟.det fun a => w342508 ζ x (H a) :=
    Matrix.det_permute π (Matrix.of fun a i => 𝒟.D i (w342508 ζ x (H a)))
  rw [h2, w797778, Equiv.prod_comp π fun a => w342508 ζ x (H a)] at h1
  simp only [w743629] at h1
  refine w915665 hΓ (a := 1) ?_ Γ.one_mem
  convert Γ.pow_mem (Γ.mul_mem h1 pj) 2 using 1
  refine Prod.ext ?_ rfl
  show 1 = (_ / _ * _ : K) ^ 2
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> push_cast <;> field_simp

end w439130.w966260.w930355
