import P.M63038
import P.M71471
import P.M60002
set_option autoImplicit false
namespace w258468.w758792.S
open MvPolynomial Set

theorem w684822 (w534013 : w258468.S.w465822) (w613083 : w258468.S.w665212) (w471864 : w258468.S.w803537) (w680848 : w258468.S.w305891) : w258468.S.w611102 := by
  intro va k _ _ _ L _ _ N δ X ξ cut w902116 top
  classical
  have w791763 := w471864 va k L N δ X ξ cut w902116 top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at w791763
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at w791763 c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 w780697 using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => v477196 (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 w617143 w020316 w209388 using fun i => w534013 k _ _ (T i) (t1 i)
  refine (w361913 _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (w617143 i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => w680848 k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (w209388 i Z z)
      fun p m b => (t2 i p b).1 ((w020316 i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (v952775 c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at w780697 v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((w780697 _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, w225860, w, tb, w504903, hw⟩ := w791763 W g ⟨W.val⟩
  obtain ⟨a, b, a1, w747348, w277002, e⟩ := hw W.val
  obtain ⟨f1, f2, w207706⟩ := v075138 tb w504903
  rw [show W.val ∘ w = _ from funext e] at f1 f2 w207706
  obtain ⟨R, r1, r2, w080042⟩ := w613083 k L N δ X ξ cut w902116 top c c2 _ a b a1 w747348 f1 f2
  rw [← hD] at w080042
  have w085426 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [w747348, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le w225860⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans w080042)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => w177215 V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (w085426 o) γ m)) ξ,
      (w611470 _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp w080042 γ m), monomial_le_degreeOf none m⟩)⟩
  have q : w258468.S.w022064 (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne w277002
  obtain ⟨Z, z, m⟩ := (w020316 i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 w207706 r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (w792774 _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.w909576 k W) w207706).mpr g⟩, w207706⟩
end w258468.w758792.S
