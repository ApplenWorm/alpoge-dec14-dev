import P.M02216
import P.M50168

set_option autoImplicit false
noncomputable section
namespace w299695.U.w602770
open w810138 MvPolynomial

theorem w857667 (w456038 : F.v575289) (w475049 : F.v952115) (w595371 : F.w738794) (w457948 : v824674) {g M ω R : ℕ} {𝒯} {W : Set (w300491 g)} (lv : w816164 g M 𝒯)
    (hR : w524132 R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : w239815 Set.univ M (w293545 M W) ω W) :
    w350593 Set.univ M (w731930 11 R) W := by
  classical
  have w097175 := w457948 g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ w499241 g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (w097175.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((w475049 _ _ _ _ _ w097175).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have w377185 : w293545 M W = _ := (w595371 _ _ _ _ _ w097175).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := w456038 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 w377185.le
  rw [← w377185] at a2
  have N : Fintype.card (w529675 g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, w814753 M τ c₀ ≠ 0 → aeval (F.v343061 (w814753 M) c₀ τ) P = 0) → P ∈ F.w255389 (w814753 M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.w255389 (w814753 M) c₀ W = 𝔭 at pr hz hj mem
  generalize w293545 M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | w042895 Set.univ (w731930 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f w085608 d hf => by_contra fun w971534 => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', w747348, w583709, w462446⟩ := X.w249050 (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.v343061, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, w066881⟩, -⟩, w182631⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, w066881.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.w835049 w066881 (w814753 M τ c₀)⁻¹ (w814753 M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (w814753 M τ ∘ _) P = 0 from w182631 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (w097175.ne τ h.1) hf ((ev f).2 w085608) w971534
  refine w462446 (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), w747348⟩, fun _ => trivial⟩, (ev f').1 w583709⟩)
  have w702372 : ∀ i, Le i R R := fun _ => .v570375 le_rfl
  have w900349 : ∀ i, Le i R (Fintype.card (w529675 g M)) := fun _ => .v570375 N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.v570375 (a2.trans N)) .v952775
  have w079641 : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .v952775
  exact ((w079641 8).mul (((w702372 7).pow (w900349 7)).mul ((Le.add (((w079641 2).mul ((w079641 1).mul .v952775)).mul ((w900349 4).mul (w702372 4))) .v952775).pow
    (l1 6))))

theorem w425964 (w456038 : F.v575289) (w475049 : F.v952115) (w595371 : F.w738794) (w457948 : v824674) : w602770 := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := w857667 w456038 w475049 w595371 w457948 lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, w938564 hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end w299695.U.w602770
