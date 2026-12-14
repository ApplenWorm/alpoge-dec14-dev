module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w620100 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : v129527 (w080701.w702044 p) dep}
    {γ γ' : ℝ} (h : Q ∈ w271546 p dep (w080701.w702044 p) 1 γ) (hγ : γ ≤ γ') : Q ∈ w271546 p dep (w080701.w702044 p) 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private theorem w786542 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : w199037 p (fun _ : ι => n) (w080701.w702044 p) (X l) ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 1 := by
  have h := w952297 (p := p) (K := w080701.w702044 p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (w080701.w702044 p) l)
  exact w606670.2 fun a ha => (w423200.1 h a ha).trans_le (by norm_num)

private theorem w294949 {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (w080701.w702044 p) (fun _ : κ => n) r (w199037 p (fun _ : κ => n) (w080701.w702044 p) (X j)) ^ l ∈
      w783971 p (w080701.w702044 p) n k r := by
  have h := w952297 (p := p) (K := w080701.w702044 p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (w080701.w702044 p) j).pow l)
  refine Submodule.mem_map.2 ⟨w199037 p (fun _ : κ => n) (w080701.w702044 p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine w910113.2 fun a ha => ?_
    rw [w423200.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine w606670.2 fun a ha => ?_
    rw [w423200.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem w976126 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (w080701.w702044 p) (fun _ : w689035 R => n) (w881762 p n R F)
        (w199037 p (fun _ : w689035 R => n) (w080701.w702044 p) (X (Sum.inl 1))) =
      w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 1)) -
        w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 3)) *
          w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : w881762 p n R F (Sum.inl 1) =
      w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 1) -
        w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 3) *
          w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 4) := by
    simp [w881762, w549034]
  have hX : (w317477 p (fun _ : w689035 R => n) (w080701.w702044 p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : v973332 fun _ : w689035 R => n) := by
    simp only [w317477, WittVector.coeff_mk, h0, dite_true]
    rfl
  have w000881 : ∀ q : ℕ, ev (w080701.w702044 p) (fun _ : w689035 R => n) (w881762 p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : v973332 fun _ : w689035 R => n) ^ q) =
        WittVector.constantCoeff (w881762 p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (w695311 _ _))
  simp only [w199037, aeval_X]
  rw [hX]
  refine (w000881 _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem w653976 {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : v129527 (w080701.w702044 p) fun _ : w502142 R => n} (hn : 1 ≤ n) (w284538 : K ≤ k)
    (hB : B ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((k - K : ℕ) : ℝ)) :
    w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (w080701.w702044 p) {w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 3)) ^ K} ⊔
        w783971 p (w080701.w702044 p) n k (w881762 p n R F)) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
  set y := w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 1)) with hy
  set a := w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 3)) with ha
  set b := w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 4)) with hb
  set ρ := ev (w080701.w702044 p) (fun _ : w689035 R => n) (w881762 p n R F)
    (w199037 p (fun _ : w689035 R => n) (w080701.w702044 p) (X (Sum.inl 1))) with hρ
  have w694965 : ρ = y - a * b := w976126 hn F
  have hab : a * b = -ρ + y := by
    rw [w694965]
    ring
  have w759487 : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : v129527 (w080701.w702044 p) fun _ : w502142 R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [w759487]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (w620100 (w294710 (w539713 (w786542 hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have w895501 := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (w294949 hn (w881762 p n R F) (Sum.inl 1) (by omega) (by omega)))
      (w620100 (w294710 (w539713 (w786542 hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem w206180 : w416914 := by
  intro p _ n k R K F B hn w284538 hB
  simp only [MvPolynomial.map_X]
  exact w653976 F hn w284538 hB

end w439130.v447140
