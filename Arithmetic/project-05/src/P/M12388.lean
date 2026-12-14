module
public import P.M45519
public import P.M45269

@[expose] public section

noncomputable section
namespace w387988.w430892.w146430
open MvPolynomial

variable (S : w192698)

theorem w199482 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.v294081 S.E) :
    S.Integral O a := by
  classical
  have hx := w473788.v294081.w627354 a
  obtain ⟨o, -, ho⟩ := hx.v283658
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (w278155.w257732 S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem w837566 (w889387 : w353635) (w257914 : w766761) (w460165 : w267093)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (w926297 : S.w966096 O) {p : ℕ} (hp : p.Prime)
    (w175621 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.v294081 S.E)} (w157548 : v140306 H)
    {A : Set (S.G.v294081 S.E)} {τ : S.E ≃ₐ[S.k] S.E} (w993450 : w038048 O 1 τ)
    (w157987 : ∀ b, b ∈ H ↔ S.v089970 τ b ∈ H) (hτ2 : ∀ u : S.G.v294081 S.E, p ^ 2 • u = 0 → S.v089970 τ u = u)
    (w807303 : ∀ x ∈ A, S.v089970 τ x ∈ A) (w537724 : ∀ x ∈ A, IsOfFinAddOrder (S.v089970 τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.v294081 S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.v089970 τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, w093746⟩ := w889387 S O w926297
  obtain ⟨-, hL⟩ := w257914 S O w926297
  have w267001 : ∀ b ∈ H, S.v089970 τ b ∈ H := fun b hb => (w157987 b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.v089970 τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := w157548 (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.v089970 τ y - y = S.v089970 τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (w267001 h hh) hh
  have w841855 : ∀ j : ℕ, ∀ x ∈ A, (S.v089970 τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (w807303 x hx)
  intro x hx
  have hxi := w199482 S hΛ O x
  have hd : S.v089970 τ x - x ∈ H₁ :=
    (w093746 _ ((hH _).2 (w278155.w223840 S w993450 hxi)) x ((hH _).2 hxi)).2
      (w278155.w717376 S w993450 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (w537724 x hx)
  obtain ⟨e, he⟩ := w278155.w807547 S hp w175621 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    w278155.w967854 w460165 H (S.v089970 τ) w267001 hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := w157548 p hp.ne_zero _ hj2
  have hu : (S.v089970 τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (w841855 j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end w387988.w430892.w146430
