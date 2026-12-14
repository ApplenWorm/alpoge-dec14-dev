module

public import P.M13033

@[expose] public section

namespace w439130.V.w052580

open NumberField Module w439130.V.w618655

private lemma w586498 {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : v992012 g P) : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma w211533 {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 he hb, hz⟩

private lemma w392457 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma w337037 (P : w351061.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.w372658 y := by
  unfold w351061.Pair.w372658
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma w611117 (h : w394550) : Monotone (w137081 h) := by
  intro a b hab
  unfold w137081
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma w181509 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : w713249 G) :
    w713249 G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, w513829, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, w513829.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => w211533 (hG g) (hx i),
    fun i => w586498 (hG g) (hρ i), w586498 (hG g) hinv⟩

private lemma w883628 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : w513902 G) : w513902 G' := by
  unfold w513902 at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf w619423 F x hx hxb with h1 | h1
  · exact Or.inl (w211533 (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (w392457 F)

private lemma w931339 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : w056610.w910345 G) : w056610.w910345 G' := by
  unfold w056610.w910345 w056610.w375652 at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (w211533 (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (w337037 P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (w392457 F)

theorem w837052 : w512183 := by
  intro w005232 hcp w890153 w238146 w605113 w109217 w792596 w287743 hsmooth w371573 w997551 w637352 w592256 w197245
    w365541 hreg w896376 w947525 hjc hwe w295639 w492371
  refine ⟨w605113 w005232 (w238146 w997551), fun h => ?_⟩
  obtain ⟨w023423, -, w896999⟩ := hwe
  obtain ⟨-, -, w911605, -, -, -, -, -, w192477, -, -⟩ := w947525 _ w023423
  have w188908 : ∀ b, w214750.w958404 b ≤ w056610.w685127 b := fun b => by
    have := w192477 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => w056610.w685127 b + w137081 h b
  have w864562 : w767388 G₀ := ⟨fun a b hab => add_le_add (w911605.1 hab) (w611117 h hab),
    fun b => (w911605.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, w453135, -, -, -, hlift, w723954, -, -⟩ := w947525 G₀ w864562
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := w453135 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have w022586 : ∀ j, 1 ≤ j → v074912.v602443 G₀^[j] := fun j hj =>
    (w896999 _ fun b => (w188908 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).w505422.1
  have w385515 : v074912.v602443 G₀ :=
    (w896999 _ fun b => (w188908 b).trans (Nat.le_add_right _ _)).w505422.1
  have w899232 : Lift G₀ G₀^[99] := ⟨w864562, fun _ => le_rfl⟩
  have w887976 : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have w284238 : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : w713249 G₀^[99 ^ 2] :=
    w287743 w637352 w005232 h _ _ w887976 (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (w022586 99 (by norm_num)) (w295639 _ _ w899232 w385515) (w792596 _ _ w899232)
      (w109217 w005232 _ _ w899232)
  have hlv : w056610.w910345 G₀^[99 ^ 2] :=
    w931339 (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) w492371.2.2.1
  have hbl : w513902 G₀^[99 ^ 3] :=
    w371573 w592256 w197245 w365541 hsmooth hreg w896376 _ _ w284238 (w022586 _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp w492371.1 (w890153 hcp h)
  exact ⟨hjc G₀ hcomp, w181509 (fun b => w723954 2 (by norm_num) b) hres,
    w883628 (fun b => w723954 3 (by norm_num) b) hbl⟩

end w439130.V.w052580
