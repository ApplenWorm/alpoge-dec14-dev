import P.M68779
import P.M40629

set_option autoImplicit false
namespace w858682.w105255
open MvPolynomial w955610 E291425 Matrix w740347 w456828 w456828.C.w193593 w439130.V.w618655 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] w456828.w731930

theorem w858843 (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (w938509 le_rfl).trans ((w746912 _ _).trans (w249048 (by
  have a := v032406 (w896229 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from w896229 8 g)
  have c : 65536 ≤ T 8 g := w896229 8 g
  exact le_trans (by omega) (a.trans_eq (w835149 8 _).symm)) 1))
theorem w676138 (al : w655437) (w959335 : w288750) (lo : w025473) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : w963519 ℚ D (w ∘ S)) (h : B.w889322 g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, w272355 ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, v992012 (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → w799124 D (a γ) e (w874281 · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have w253539 : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.v570375 (w433651 0 g)
  have w969539 : g + g + (g + g) ≤ T 8 g := w560616 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, w272355 ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [w684456, map_one, div_one] using w103851 al h (by omega) lam (w180293 (by omega) (w727740 (inl (S i)))) (w180293 g.zero_le w313180) (by simp)
  obtain ⟨U, u1, w780697, w991243⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (w272355 ℚ _ _) e).mp (t _), (congrArg (w272355 ℚ _ _) e).mp (ty _)]⟩
  have w113447 : g ≤ T (50 * T 8 g) (T 8 g) := (w433651 8 g).trans (w433651 _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 w780697 w113447 ⊢
  choose m hm using fun (u : U) i => w673033 ((w780697 u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.v570375 ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (w765902 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).v558824 (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).v558824 (by omega)
  have w426023 : w527511 D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have w022695 : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → w527511 D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← w743612, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (w107538 (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => w648733 (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (w527511 D (w ∘ S)) fun u => w527511 D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact w560616 5 0 ((d2 _).add (((d2 _).v558824 (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, w648733]
    · exact w180293 (le_trans (by norm_num) (w896229 6 d)) (w727740 _)
    refine w180293 ?_ (w863732 fun μ => w528888 (w727740 _) (w863732 fun l => w180293 ((mul_one _).trans_le (μ l).2.le) (w590029 (w727740 _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact w560616 3 0 ((Le.add Le.v952775 ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨w426023.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => w253539 i)), w022695 _ _ _ (w684456 _ _)⟩
    exact ⟨(w780697 u u.2).1, w022695 _ _ _ fun i => (w646945 _ _ _).trans (by simp only [w684456, w660582]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (w527511 D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := w991243 O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (w780697 u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, w450000⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := w959335 ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (w253539 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (w253539 i)
  exact ⟨by simp [w426023, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) w450000], y⟩

end
end w858682.w105255
