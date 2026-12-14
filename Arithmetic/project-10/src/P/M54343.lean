module
public import P.M44687

@[expose] public section

namespace w439130.w966260.w930355

theorem w727433 : w485880 := by
  intro K L _ _ Γ d s ζ ζ' x x' g g' hζ hx
  have add : ∀ {a b : K} {a' b' : L}, (a, a') ∈ Γ → (b, b') ∈ Γ → (a + b, a' + b') ∈ Γ := fun h h' => Γ.add_mem h h'
  have mul : ∀ {a b : K} {a' b' : L}, (a, a') ∈ Γ → (b, b') ∈ Γ → (a * b, a' * b') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have pow : ∀ {a : K} {a' : L} (n : ℕ), (a, a') ∈ Γ → (a ^ n, a' ^ n) ∈ Γ := fun n h => Γ.pow_mem h n
  have sum : ∀ {ι : Type} (t : Finset ι) {f : ι → K} {f' : ι → L}, (∀ i, (f i, f' i) ∈ Γ) →
      (∑ i ∈ t, f i, ∑ i ∈ t, f' i) ∈ Γ := fun t f f' h => by
    have := Γ.sum_mem (t := t) fun i _ => h i
    rwa [Prod.ext (Prod.fst_sum (s := t)) (Prod.snd_sum (s := t)) (y := (_, _))] at this
  have prod : ∀ {ι : Type} (t : Finset ι) {f : ι → K} {f' : ι → L}, (∀ i, (f i, f' i) ∈ Γ) →
      (∏ i ∈ t, f i, ∏ i ∈ t, f' i) ∈ Γ := fun t f f' h => by
    have := Γ.prod_mem (t := t) fun i _ => h i
    rwa [Prod.ext (Prod.fst_prod (s := t)) (Prod.snd_prod (s := t)) (y := (_, _))] at this
  have w013419 : ∀ (c : Fin 3) i, (w228258 c (x i), w228258 c (x' i)) ∈ Γ ∧
      (w172581 c (x i), w172581 c (x' i)) ∈ Γ := fun c i => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact ⟨(hx i).1, Γ.one_mem⟩
    · exact ⟨Γ.sub_mem Γ.one_mem (hx i).1, Γ.neg_mem Γ.one_mem⟩
    · refine ⟨(hx i).2.1, ?_⟩
      have := pow 2 (hx i).2.1
      rw [inv_pow, inv_pow] at this
      exact Γ.neg_mem this
  have base : ∀ b : v719381 d, (b.v929462 ζ x, b.v929462 ζ' x') ∈ Γ := fun b => by
    refine add (sum _ fun j => mul (pow _ hζ) (w013419 _ _).1) ?_
    split_ifs
    exacts [Γ.one_mem, Γ.zero_mem]
  have w466165 : ∀ (b : v719381 d) j, (b.w466165 ζ x g j, b.w466165 ζ' x' g' j) ∈ Γ := fun b j => by
    simp only [v719381.w466165, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum _ fun i => mul (mul (pow _ hζ) (w013419 _ _).2) ((hx _).2.2 j)
  refine ⟨fun b => ⟨base b, pow _ (base b), w466165 b⟩, fun H hH => ?_⟩
  simp only [v882934, Matrix.det_apply', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  exact sum _ fun π => mul (intCast_mem Γ _) (prod _ fun i => mul (mul (natCast_mem Γ _) (hH _)) (w466165 _ i))

end w439130.w966260.w930355
