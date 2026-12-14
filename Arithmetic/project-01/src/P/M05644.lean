import P.M43795
set_option autoImplicit false

namespace w456828.B.w472507
open MvPolynomial w901613 w439130.V.w618655
open Fintype (card)

theorem w615984 {K σ : Type} [Field K] [Fintype σ] {P : MvPolynomial σ K} {k : ℕ} (hP : P.IsHomogeneous k) (s : K) (x : σ → K) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d.degree = k := by_contra fun h => (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, this]
  ring
variable {K τ : Type} [Field K] {ν e : ℕ} {t : τ → K} {Y : Set (v954643 K ν)}
theorem w676138 (n : ¬ w536890 e t) {H : MvPolynomial (Fin ν ⊕ τ) ℤ} (h0 : H ≠ 0) (b : v992012 e H) : ∃ G : v514832 K ν, G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ x : v954643 K ν, x 0 ≠ 0 → aeval (Sum.elim (fun a => x a.succ / x 0) t) H = 0 → eval x G = 0 := by
  let Ψ : MvPolynomial (Fin ν ⊕ τ) ℤ →ₐ[ℤ] v514832 K ν := aeval (Sum.elim (fun a => X a.succ) fun s => C (t s) * X 0)
  let G := ∑ j ∈ Finset.range (H.totalDegree + 1), X 0 ^ (e - j) * Ψ (homogeneousComponent j H)
  have g : G.IsHomogeneous e := IsHomogeneous.sum _ _ _ fun j m => by
    have := (isHomogeneous_X_pow (0 : Fin (ν + 1)) (e - j)).mul ((homogeneousComponent_isHomogeneous j H).aeval
      (Sum.elim (fun a => X a.succ) fun s => C (t s) * X 0) (n := 1) (by
        rintro (a | s); exacts [isHomogeneous_X .., isHomogeneous_C_mul_X ..]))
    rwa [one_mul, Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans b.1)] at this
  have k : ∀ {A : Type} [CommRing A] (f : v514832 K ν →+* A) (f' : _ →+* A), f (X 0) = 1 → (∀ i, f (Ψ (X i)) = f' (X i)) → f G = f' H := fun f f' o r => by
    simp only [G, map_sum, map_mul, map_pow, o, one_pow, one_mul]
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    exact RingHom.congr_fun (f := f.comp Ψ.toRingHom) (ringHom_ext' (Subsingleton.elim _ _) r) H
  refine ⟨G, fun z => ?_, g, fun x x0 z => ?_⟩
  · have := k (aeval (R := K) (Fin.cons 1 X : Fin (ν + 1) → MvPolynomial (Fin ν) K)).toRingHom
      ((MvPolynomial.map (aeval t).toRingHom).comp (sumAlgEquiv ℤ (Fin ν) τ).toAlgHom.toRingHom) (by simp) (by rintro (a | s) <;> simp [Ψ])
    obtain ⟨a, r⟩ := exists_coeff_ne_zero ((map_ne_zero_iff _ (sumAlgEquiv ℤ (Fin ν) τ).injective).2 h0)
    rw [z, map_zero] at this
    exact n ⟨_, r, (w283160 _ τ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H b a, (coeff_map (aeval t).toRingHom _ a).symm.trans
      (congrArg (fun p : MvPolynomial (Fin ν) K => p.coeff a) this.symm)⟩
  · have := (w615984 g (x 0)⁻¹ x).symm.trans ((k (eval ((x 0)⁻¹ • x)) (eval₂Hom (algebraMap ℤ K) (Sum.elim (fun a : Fin ν => x a.succ / x 0) t)) (by simp [x0])
      (by rintro (a | s) <;> simp [Ψ, x0, div_eq_inv_mul])).trans ((aeval_eq_eval₂Hom _ H).symm.trans z))
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero x0))
theorem v122109 [Fintype τ] (c : w660822) (n : ¬ w536890 e t) {k : ℕ} (l : e + (ν + card τ) ≤ k) (g : v893965 (T 12 k) Y) :
    ∃ x ∈ Y, x 0 ≠ 0 ∧ ¬ w536890 e (Sum.elim (fun a : Fin ν => x a.succ / x 0) t) := by_contra fun o => by
  have b := (Set.encard_le_encard (s := {H : MvPolynomial (Fin ν ⊕ τ) ℤ | H ≠ 0 ∧ v992012 e H}) (t := {H | v992012 e H})
    fun _ h => h.2).trans (c (Fin ν ⊕ τ) e)
  have f := Set.finite_of_encard_le_coe b
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_sum, Fintype.card_fin] at b
  choose! G w586492 g1 g2 using fun H (h : H ∈ f.toFinset) => w676138 n (f.mem_toFinset.1 h).1 (f.mem_toFinset.1 h).2
  refine g ⟨X 0 * ∏ H ∈ f.toFinset, G H, _, mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 w586492), (isHomogeneous_X ..).mul
    (IsHomogeneous.prod _ _ (fun _ => e) g1), ?_, fun x m z => ?_⟩
  · rw [Finset.sum_const, smul_eq_mul]
    have b' : f.toFinset.card ≤ T 8 k := w161764 b
    have e' : e ≤ T 8 k := w718892 8
    exact w560616 2 8 (Le.add (.v458496 (by decide)) (Le.mul (.v570375 b') (.v570375 e')))
  · rw [map_mul, eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at z
    exact o ⟨x, m, z.1, fun ⟨H, a, a', r⟩ => z.2 H (f.mem_toFinset.2 ⟨a, a'⟩) (g2 H (f.mem_toFinset.2 ⟨a, a'⟩) x z.1 r)⟩
theorem v918387 (c : w660822) : w526387 := fun K τ _ _ ν n e t Y h g => by
  induction n with
  | zero => exact ⟨Fin.elim0, (·.elim0), mt (w876644 (Sum.elim id fun p => p.1.elim0) (Function.LeftInverse.injective (g := .inl) (by
      rintro (a | p); exacts [rfl, p.1.elim0])) (by rintro (a | p); exacts [rfl, p.1.elim0])) h⟩
  | succ n ih =>
    obtain ⟨y, a, b⟩ := ih fun ⟨G, m, p, q, r, s⟩ => g ⟨G, m, p, q, w161764 r le_rfl (by rw [add_mul]; omega), s⟩
    obtain ⟨x, m, x0, z⟩ := v122109 c b (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega) g
    refine ⟨Fin.cons x y, Fin.cases ⟨m, x0⟩ a, mt (w876644 (τ := Fin ν ⊕ τ ⊕ Fin n × Fin ν) (Sum.elim (.inr ∘ .inl) fun p => Fin.cases (.inl p.2) (fun i => .inr (.inr (i, p.2))) p.1)
      (Function.LeftInverse.injective (g := Sum.elim (fun a => .inr (0, a)) (Sum.elim .inl fun p => .inr (p.1.succ, p.2))) ?_) ?_) z⟩ <;>
    · rintro (s | ⟨i, s⟩)
      exacts [rfl, Fin.cases rfl (fun _ => rfl) i]

end w456828.B.w472507
