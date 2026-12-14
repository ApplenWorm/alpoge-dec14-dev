import P.M40825
import P.M87072
import P.M18145
import P.M80873
set_option autoImplicit false

noncomputable section
namespace w249175.P.v667774
open Module NumberField
open w439130.w611278 (w864268 w219925)

theorem w814753 (he : w249175.v931748) (hk : w249175.w678707) : w535948 fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), w632181 (w123946.w972854 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : w242173.K.w529675 (Fin g) R → L), w595962.v760179 i y (w595962.w071700 R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ w457948 R H w636601 L _ _ i y hy
  obtain ⟨κ, w269957, hy⟩ := hy
  obtain ⟨j, hj⟩ := w665443.w721285 e i
  have w971033 : ∀ b : w242173.K.w529675 (Fin g) R, w242173.K.v749107 b = w123946.v382633 (w123946.w837989 b) := fun b =>
    Prod.ext (funext fun i => by simp [w242173.K.v749107, w123946.v382633, w123946.w837989]) (funext fun i => by simp [w242173.K.v749107, w123946.v382633, w123946.w837989])
  have eq : ∀ b, κ * i (y b) = w242173.K.w385834 W (w242173.K.v749107 b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (w242173.K.w529675 (Fin g) R)
  have val : ∀ b, w123946.w972854 4 ε θ ((1 / 4 : ℚ) • w123946.w837989 (σ.symm (σ b))) 0 = 1 * θ (w123946.w837989 b) := fun b => by
    have p0 : w123946.w837989 (0 : w242173.K.w529675 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [w123946.w837989]) (funext fun i => by simp [w123946.w837989])
    have e0 : ε 0 = 1 := e.injective (by rw [w457948.ex]; simp [w242173.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • w123946.w837989 b = w123946.w837989 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : w123946.w419095 0 (w123946.w837989 b) = 0 := by simp [w123946.w419095]
    rw [σ.symm_apply_apply, w123946.w972854, p0, e1, add_zero, e2, e0]
  have hz : w249175.ht (fun b : w242173.K.w529675 (Fin g) R => θ (w123946.w837989 b)) ≤ H :=
    ((hk (Fin n × w242173.K.w529675 (Fin g) 4) _ (fun p => w123946.w972854 4 ε θ ((1 / 4 : ℚ) • w123946.w837989 (σ.symm p.1)) p.2) fun b => θ (w123946.w837989 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (w636601 n fun k => (1 / 4 : ℚ) • w123946.w837989 (σ.symm k))
  have hy' : w249175.ht (j ∘ y) ≤ H := by
    rcases w665443.v477196 e (y := j ∘ y) (z := fun b => θ (w123946.w837989 b)) (c := c) w269957
      (fun b => by rw [Function.comp_apply, hj, eq, w971033, w457948.w456816]; try ring) with q | q
    · exact ((hk _ _ (fun b : w242173.K.w529675 (Fin g) R => θ (w123946.w837989 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : w186652} [NumberField K] {A : w864268 K} {ω : w219925 K A.v777681 A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : w439130.w611278.v274497.w716735 K A ω H) : w439130.w611278.v274497.w716735 K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end w249175.P.v667774

open Module NumberField w249175.P.v667774 in
theorem w249175.P.rel (w317480 : w249175.w422593) (w918809 : w249175.w846485) (w297448 : w249175.w364420) (w511153 : w249175.w696546) (w341858 : w249175.w677804) (w757149 : w249175.w752352) (w447999 : w249175.w289329) (can : w249175.w809085)
    (reg : w249175.w672629) (w822188 : w249175.w350861) (w661475 : w249175.w573538) (w799927 : w249175.w533007) (he : w249175.v931748) (hk : w249175.w678707) (w715738 : w249175.w188430) (w763651 : w249175.w937554)
    (fd : w595962.v274497.w195693) : w249175.w243048 := by
  intro w525791 w938749 K _ A m c w586492
  obtain ⟨s, z, w617143, w020316, w209388⟩ := w317480 K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero w586492
  have M0 : 0 < v836415 (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z w020316 M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, w228561⟩ := @w297448 s.e.toAlgebra _ _ s.k _ z w020316 M0.ne' dvd_rfl f free
  have rep := z.w799957
  rw [w617143] at free dep law w228561 rep
  obtain ⟨w321856⟩ := w511153 K A m c s f n n0 free dep law w228561
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := w715738 _ s.e s.W s.κ s.ε s.θ s.w457948
  obtain ⟨Z, w223984, y2, w501625, w822701, w372155, w556408, w620099, w273586, w189549⟩ := v284890 w661475.1 w661475.2.1 w661475.2.2.1 w661475.2.2.2.2.1 gp d0 s.fd.2
    (w763651 K A m c s T x τ ρ pt w586492).le.1 (w839332.w075445 A.dim) ((w799927 A.dim).1 gp).2.1 ((w799927 A.dim).2 _ d0)
  have last : ∀ t : ℝ, v129616 {P | c.v599583 P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := w341858 K A m c s w586492 t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := w757149 K A m c s w586492 t _ t0 G J
    have w951349 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have w685942 := w918809 K s.k (v836415 (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => w951349 w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := w839332.w031609 e
        have w623820 : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have w807418 : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have w087246 : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at w087246
          exact lt_irrefl _ w087246
        exact w209388 (w670872 le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w w623820 γ hγ ⟨p, hp, e, h1, h2⟩ n P (w807418 n a) b) fun n ζ a b =>
            w579535 v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@w525791 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n w321856 w586492 ω _ r (w447999 K A m c s w586492 _ J ω r))⟩
    exact fin w223984 y2 w501625 w822701 w372155 w556408 w620099 w273586 w189549 t0 a1 g2 (w826084 S (fun w => Ideal.absNorm w.asIdeal) w951349 M0) w685942
      (w814753 he hk _ s.e s.W s.κ s.ε s.θ s.w457948 _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (w822188 K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.v599583 P))
  · obtain ⟨-, t, N, w314287, b, h⟩ := reg _ c.v599583 _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (w938749 K A m c).1 l
    obtain ⟨w802905, w538570⟩ := last t (w822188 K A _ _ N w314287 (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨w802905.trans b, fun ω q => mono b (w538570 ω q)⟩
