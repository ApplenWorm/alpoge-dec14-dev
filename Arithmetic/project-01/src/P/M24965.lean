import P.M93984
import P.M62632
import P.M73521
set_option autoImplicit false

namespace w675311.B
open MvPolynomial Set w341306 w990954

theorem w815072 : w639336 → w617922 := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top w357546 w113447 O w628036 w983405 l' S' ι κ w726451
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := w628036 }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have w868890 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have w790841 : ∀ i j, x' i j ∈ O := fun i j => w868890 i j ▸ (w726451 i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (w868890 i _).trans (div_self (w726451 i).2.1)
  have w400965 : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, v081207 φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have w804753 : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [w868890, w868890, div_div_div_cancel_right₀ (w726451 i).2.1]
  have w991243 := fun i => (w726451 i).1
  have v2 := fun i => w588463.v791575 (w726451 i).2.2.2
  simp only [← hx] at v2
  simp only [← w868890]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (w588463.w614634 (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (w357546.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => w588463.w951576 δ φ (fun c => v407508 _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => w400965 i _) (v2 i).1 fun j h => by
        by_cases w271445 : j = l' i
        · rw [w271445, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((w991243 i j).2 ⟨w271445, u⟩)
          exact s (i, r)
      refine w588463.w958323 δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [w804753, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (w588463.w093941 _ fun r v => w357546.dual r (.inl v)).trans hΔ.symm
  refine w588463.fin d1 ?_
  obtain ⟨D', M, m1, w066881, w894543⟩ := v761929 D _ (dt.trans_ne d1)
  simp only [dt] at w894543
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (v015178 G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have w247127 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have w187560 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have w850106 : ∀ i, (eval₂ φ (x' i) (v015178 G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := w348245 (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (w247127.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [w804753]
      exact div_mem (IntermediateField.subset_adjoin k W (w187560 i j)) (IntermediateField.subset_adjoin k W (w187560 i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine w683302 (B := Algebra.adjoin k W) (le W ?_) (o.w499379 k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => w006465 _ Algebra.subset_adjoin ?_) fun O' w726233 => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [w983405 i, w790841 _ _, (v2 i).2]
  · have w738747 : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => w357546.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono w247127 ((hy i).1 u))
        rw [this.trans (w066881 r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have w374330 := fun i => v959090 (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono w247127 (hφ c))
      (fun c => w006465 _ (w247127.trans Algebra.subset_adjoin) (forall_mem_range.2 w738747) _ (hφ c)) (fun j => Algebra.subset_adjoin (w187560 i j))
      (fun j => G (ι i j)) (κ i) (fun j => w400965 i _) rfl (v2 i).1 (Algebra.subset_adjoin (w850106 i)) fun j h => by
        by_cases w271445 : j = l' i
        · rw [w271445, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((w991243 i j).2 ⟨w271445, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from w066881 r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [w738747 i, (w374330 _).1 _, (w374330 i).2]
  · obtain ⟨u, mu, v⟩ := w113447 O' w726233
    refine ⟨u, mu, ?_⟩
    rw [w740347.w196953.J.w707046, w894543, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end w675311.B
