import P.M48317
import P.M99568
import P.M25815
import P.M54537
import P.M58074
set_option autoImplicit false

open w872523 in
theorem w249175.P.w957873.w569646 (w641078 : w906669) (w125672 : w167898) (w314679 : w191386) (num : w872523.w181703) {h R : ℕ} {k : w810138.w645496.w870640} {W : w810138.w300491 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (w628036 : w872523.Over k W) : ∃ N ≤ w872523.w857491 99 R (Module.finrank ℚ k),
      w872523.Proj (w872523.Hom (.w708695 (-w810138.w040329 W)) (.w708695 (-w810138.w040329 W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, w942729⟩ := w641078 h R k W sc fd w628036
  obtain ⟨w641148, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : v930430 ℝ (1 : w810138.v460876 h ℤ) * -w810138.w040329 W = -w810138.w040329 W * v930430 ℝ (1 : w810138.v460876 h ℤ) := by
    rw [w872523.P.v162158.w856003, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (w314679 (w810138.w613553 h) h R _ _ (-w810138.w040329 W) w641148 hR
    ((w314679 (w810138.w613553 h) h R 0 W _ w641148 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ w628036.1).1 γ) red.1).2 ⟨red, w125672 h R _ _ 𝔥 w641148 hR adm w942729⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ w641148 (by omega) (by omega) (num.1 9 16 17 R _ _ w641148 (by omega) (by omega) le_rfl)), pr⟩

open w249175.P.w538980 w249175.P.w957873 Matrix Module in
theorem w249175.P.w619158 (w296462 : w249175.w828721) (w641078 : w872523.w906669) (w125672 : w872523.w167898) (w314679 : w872523.w191386) (adj : w872523.w243231) (nm : w872523.w181703) : w249175.w942839 := by
  intro h e W c ε θ w457948 k fd lv U hU
  have s : W ∈ w810138.w499241 h := w457948.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, w872523.Proj (w872523.Hom (.w708695 (-w810138.w040329 W)) (.w708695 (-w810138.w040329 W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := w569646 w641078 w125672 w314679 nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (w700363 w457948 k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (w296462 _ e W c ε θ w457948 k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (v952775 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (w810138.w613553 h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = w810138.w805591 W *ᵥ fun i => (v i : ℂ) :=
    ⟨(w810138.w805591 W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => w066893 s ((ho a).symm.trans (q.trans (ho b)))
  have w136914 := w872523.P.w623878.w926364 s
  obtain ⟨y, w983405, H⟩ := w885355 (w872523.P.v162158.w007224 (.w708695 (-w810138.w040329 W))) w136914.2.1.1 w136914.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ w136914).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, w249175.P.w538980.v508012, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (w872523.P.w515290.w881317 s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := w239205.T.w407663.w803498.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (w676205 W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [v054026, w242173.K.w502884]) hU
  have hb := (w872523.P.v162158.w007224 _ _).1 w983405
  obtain ⟨M, hM⟩ := w873203 (w872523.P.w515290.w881317 s) (w066893 s) w301611 hb
  have pd := ((w810138.w550940 _).1 W s).2.2.1
  have w942729 := w750059 s hb hM fun x => (w098123 pd (w583767 s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, v858588 y, M, pr.1, hN, ⟨M, w942729⟩, w978296 y, w942729.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
