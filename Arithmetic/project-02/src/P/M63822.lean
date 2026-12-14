import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w387556

theorem w620754 (f : ℤ[X]) (d : ℕ) (α : Fin d → ℂ) (_hd : f.natDegree = d)
    (hr : w905247 f α) :
    MvPolynomial.map (algebraMap ℤ ℂ) (f.homogenize d) =
      MvPolynomial.C (algebraMap ℤ ℂ f.leadingCoeff) *
        ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1) := by
  rw [← Polynomial.homogenize_map]
  unfold w905247 at hr
  rw [hr, Polynomial.homogenize_C_mul]
  congr 1
  have h1 := Polynomial.homogenize_finsetProd (s := Finset.univ)
    (p := fun i => X - C (α i)) (n := fun _ => 1) (by intro i _; simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.homogenize_sub, Polynomial.homogenize_X one_ne_zero, Polynomial.homogenize_C]
  simp

theorem w872339 {S : Type} [CommRing S] [Algebra ℂ S] (f : ℤ[X]) (d : ℕ)
    (α : Fin d → ℂ) (hd : f.natDegree = d) (hr : w905247 f α) (u v : S) :
    MvPolynomial.eval₂ (Int.castRingHom S) ![u, v] (f.homogenize d) =
      algebraMap ℂ S (algebraMap ℤ ℂ f.leadingCoeff) * ∏ i, (u - algebraMap ℂ S (α i) * v) := by
  have hc : Int.castRingHom S = (algebraMap ℂ S).comp (algebraMap ℤ ℂ) := RingHom.ext_int _ _
  rw [hc, ← MvPolynomial.eval₂_map, w620754 f d α hd hr, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod]
  simp

theorem w207523 {d : ℕ} (l : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) = ∏ i, l i ^ (d - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j) (by intro i j; simp)]
  simp_rw [Finset.prod_const, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

theorem w826781 {d : ℕ} (l : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) ^ 2 = (∏ i, l i) ^ (2 * d - 2) := by
  calc ∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j) ^ 2
      = (∏ i, ∏ j ∈ Finset.Ioi i, (l i * l j)) ^ 2 := by simp [Finset.prod_pow]
    _ = (∏ i, l i ^ (d - 1)) ^ 2 := by rw [w207523]
    _ = (∏ i, l i) ^ (2 * d - 2) := by
        rw [Finset.prod_pow, ← pow_mul]
        congr 1
        omega

end w387556

theorem w387556 : w782898 := by
  intro hD f d x y V α hd hr hxy hV hV0
  have hf := w387556.w872339 (S := ℂ) f d α hd hr (x : ℂ) (y : ℂ)
  have w170526 : (V : ℂ) = f.leadingCoeff * ∏ i, ((x : ℂ) - α i * y) := by
    have h := MvPolynomial.eval₂_comp_left (Int.castRingHom ℂ) (RingHom.id ℤ) ![x, y]
      (f.homogenize d)
    have e1 : (Int.castRingHom ℂ).comp (RingHom.id ℤ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    have e2 : (Int.castRingHom ℂ) ∘ ![x, y] = ![(x : ℂ), (y : ℂ)] := by
      ext i; fin_cases i <;> simp
    rw [e1, e2, hf] at h
    have h' : ((MvPolynomial.eval ![x, y] (f.homogenize d) : ℤ) : ℂ) = _ := h
    rw [hV, h']
    simp
  have w370992 : (V : ℂ) ≠ 0 := by exact_mod_cast hV0
  have hl : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    have h := w370992
    rw [w170526] at h
    intro i
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)
  have hlc : (f.leadingCoeff : ℂ) ≠ 0 := by
    have h := w370992
    rw [w170526] at h
    exact left_ne_zero_of_mul h
  have w029106 : f ≠ 0 := by
    intro h
    simp [h] at hlc
  obtain ⟨a, b, hab⟩ := hxy
  have w609838 : (a : ℂ) * x + b * y = 1 := by exact_mod_cast hab
  set β : Fin d → ℂ := fun i => (α i * a + b) / (x - α i * y) with w499597
  have hβ : ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y)) := by
    intro i j
    simp only [w499597]
    have hi := hl i
    have hj := hl j
    rw [div_sub_div _ _ hi hj]
    congr 1
    linear_combination (α i - α j) * w609838
  set g : ℤ[X] := MvPolynomial.eval₂ (algebraMap ℤ ℤ[X]) ![C x * X - C b, C y * X + C a]
    (f.homogenize d) with w799495
  have hg : g.map (algebraMap ℤ ℂ) = C (V : ℂ) * ∏ i, (X - C (β i)) := by
    have h := MvPolynomial.eval₂_comp_left (Polynomial.mapRingHom (algebraMap ℤ ℂ))
      (algebraMap ℤ ℤ[X]) ![C x * X - C b, C y * X + C a] (f.homogenize d)
    have e1 : (Polynomial.mapRingHom (algebraMap ℤ ℂ)).comp (algebraMap ℤ ℤ[X]) =
        Int.castRingHom ℂ[X] := RingHom.ext_int _ _
    have e2 : (Polynomial.mapRingHom (algebraMap ℤ ℂ)) ∘ ![C x * X - C b, C y * X + C a] =
        ![C (x : ℂ) * X - C (b : ℂ), C (y : ℂ) * X + C (a : ℂ)] := by
      ext1 i; fin_cases i <;> simp
    rw [e1, e2, w387556.w872339 (S := ℂ[X]) f d α hd hr] at h
    rw [Polynomial.coe_mapRingHom] at h
    rw [w799495, h, w170526, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, eq_intCast]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : C ((x : ℂ) - α i * y) * C (β i) = C (α i * a + b) := by
      rw [← C_mul, w499597]
      congr 1
      field_simp [hl i]
    rw [mul_sub, hc]
    simp only [map_sub, map_mul, map_add, map_intCast]
    ring
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have hmonic : (∏ i, (X - C (β i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hgd : g.natDegree = d := by
    rw [← natDegree_map_eq_of_injective hinj, hg, natDegree_C_mul w370992,
      natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have w961830 : g.leadingCoeff = V := by
    apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hg, leadingCoeff_mul, leadingCoeff_C,
      hmonic.leadingCoeff, mul_one, eq_intCast]
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mp (w961830 ▸ hV0)
  have w840286 : w905247 g β := by
    unfold w905247
    rw [w961830, hg, eq_intCast]
  refine ⟨w170526, g, β, hgd, w961830, ?_, ?_, hβ⟩
  · apply hinj
    rw [(hD ℤ ℂ g d β hg0 w840286).2, (hD ℤ ℂ f d α w029106 hr).2, w961830]
    simp_rw [hβ, div_pow, Finset.prod_div_distrib]
    rw [w387556.w826781 (fun i => (x : ℂ) - α i * y), eq_intCast, w170526, mul_pow]
    have hP : (∏ i, ((x : ℂ) - α i * y)) ^ (2 * d - 2) ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hl i)
    rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hP]
    simp
  · intro i
    rw [mem_rootSet]
    refine ⟨hg0, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hg]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]

end w439130.w705092.v746865
