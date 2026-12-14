import P.M06581
import P.M19377

open w403962.v724242 w403962.w732699
namespace w595962.w325710

open NumberField v531393

theorem w943316 {β S : ℕ → ℕ} (s : ∀ n, w179268 (β n) n (S n)) :
    w591331 β (fun n => (w657636 (β n) (S n)).factorial) fun n k =>
      w979895 (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd w739387 ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) w739387
  have : NeZero (w019135 (w752377 A) k) :=
    ⟨by unfold w019135 w100696; positivity⟩
  obtain ⟨e, he⟩ := v219035.1 root
  obtain ⟨F⟩ := ((w700985 K).2 A e).1
  obtain ⟨χ, hχ⟩ := (w700985 K).1
  obtain ⟨_, hE, inv⟩ := (s n).w692453 K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.w575774 hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (w657636 (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : v748001 (w752377 A) k (w511088 A (e.comp (algebraMap K w687479)))
    (w523151 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).w569673 (w660788 (β n) k) K A e _ F d₁ d₂ hK good _
    (w660788 (w752377 A) k) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, w561058, classes, table⟩ :=
    w823227 (X := X) w700985 w842965
    w719430 w348252 cover d₂ hn hK.1 ((w788670 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [w979895]
  refine ⟨m, C, valid, small, w561058, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.w499241,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, w896139, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end w595962.w325710
