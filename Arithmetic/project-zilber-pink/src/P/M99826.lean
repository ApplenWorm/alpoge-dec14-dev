import P.M21856

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix w810138
variable {g r M : ℕ}

theorem w700094 {𝔲 : Sub r} {β β' : w247873 g r M →₀ ℕ} : w843587 𝔲 β β' ↔ ∑ j, β j = ∑ j, β' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((β j : ℚ) - β' j) * j.1.elim 0 (w693447 S) = 0 := by
  have q : ∀ (S : Matrix (Fin r) (Fin r) ℚ) (o : Option (w892880 r)), v821038 o ⬝ᵥ S *ᵥ v821038 o = o.elim 0 (w693447 S) := fun S o => by
    cases o
    exacts [zero_dotProduct _, rfl]
  rw [w843587, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  refine and_congr_right fun _ => forall₂_congr fun S _ => ?_
  rw [Finsupp.sum_fintype _ _ fun _ => by simp, Finsupp.sum_fintype _ _ fun _ => by simp]
  simp only [q, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]

theorem w882941 : w315270 := by
  refine fun g => ⟨1, one_pos, fun M _ _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => w700094.1 (D.hom i i')⟩⟩
  classical
  let p : w247873 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : w247873 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : w843587 𝔲 p n := w700094.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have w097175 : ∀ (β : w247873 g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, w228282.co M T j ^ β j) * ∏ j, w228282.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [v974137.θ, v454453, fun β : w247873 g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => w228282.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have w586492 : ∏ j, w228282.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ w586492]
  refine (congrArg₂ (· / ·) (w097175 p a ha) (w097175 n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end w228282.w642562.K
