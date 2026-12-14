import P.M15504

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {𝔱 V : w508236 D.n} {N d : ℕ} {z : w295602 D.n ℤ} {f : Polynomial ℤ}

theorem w566004 (w102136 : w722121 → w108477) (w378702 : w621504) (w953442 : w978735) (w408590 : v512523) (w083718 : w970650) (wf : v855993) (w265582 : w413910) (w902116 : w802107) (st : w775030) (ta : w878625) (w695023 : w705103)
    (sl : w792789) (w176001 : w334611) (w398810 : w608183.w164138) (S : w911996) : w002631 S := by
  intro ch ty w059429 f₀ D
  obtain ⟨c₁, ch⟩ := w102136 ch
  obtain ⟨c₂, w059429⟩ := w059429 D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨w319233, w398810⟩ := w398810 ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * w319233 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h w338389 => ?_⟩
  have w093127 := (ty D U y G.w336717.1).1
  obtain ⟨s1, -, w624511⟩ := st D U y G.w336717.1.1
  obtain ⟨w942729, -, cm, -⟩ := w624511 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, w032096, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.w336717.1.1 F T le
  obtain ⟨fd, fr, w022064, st'⟩ := w397363 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := w086941 F₁
  have w506766 := w398810 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.w455305.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.w455305.2.2.2.2 _ (w022064 σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, w271599, w246440, w059429⟩ := w059429 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨w036891, nb, w807418⟩ := G.w336717.2
  obtain ⟨⟨Ω, w138154, w802905, w511153⟩, -⟩ := wf D.L e _ (w084195 D.mem) w942729 w032096
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * w036891 := ⟨_, rfl⟩
  have w042049 := h.1
  have w575353 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.w566004.1; have := w807418.1; rw [hr]; positivity
  have w450000 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => w338389 _ (w802905 ω.2)
  choose l u _ l1 w079641 w166225 w285968 using fun ω : Ω => ch (w239167 F₁ ⊓ w239167 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (w248003.B.w455086 le_sup_left) (w248003.B.w455086 le_sup_right)⟩ (fun ρ m => ⟨w183225.2 fun a i => (congrArg (τ ω)
      (w183225.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (w239167 K).mul_mem ((w239167 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(w378702 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (w378702 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have w269440 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' w123008 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, w221971, -⟩ := sl D U y e w123008 _ z' f' d' G.w336717.1.1 F T' le'
    have lv := w043570 v.hp.1 w042049 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have w517423 := w043570 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin w083718 (a := w871141 (w277309 (w (3 * N)).1)) (a' := (w871141 (w277309 (w' (3 * N)).1))⁻¹) w942729 w032096 w511153 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := w086941 (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', w685942, w412269⟩, -⟩ := w953442 _ (u ω) (F₁ ⊔ K)
    have w721150 : ∀ {A : w870640}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ w239167 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (w412269 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (w183225.1 j a m))
    exact v791119 w408590 w265582 w902116 st w695023 w176001 R G w093127 F s s' h h' T T' w032096 ca' w221971 w807418 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (w269440 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (w269440 ω) cn
      (fun W => w059429 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (w079641 ω)) lv w517423 w685942
      (w183225.2 fun a m => (w721150 le_sup_right (w166225 ω).2 a m).trans (w183225.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => w721150 le_sup_left (w166225 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have w702372 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have w850354 := Real.log_nonneg q0
    have w277002 : (0 : ℝ) ≤ B := B.cast_nonneg
    have w223984 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (w506766.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.w566004.2.1.trans ‹_›)) (w271599.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have w501625 := Real.log_le_log (Nat.cast_pos.2 w575353) (Nat.cast_le.2 y2)
    have w822701 := Real.log_le_log (by positivity) (Nat.cast_le.2 (w246440.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at w501625 w822701
    have w372155 : ((w239167 F₁ ⊓ w239167 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((w378702 F₁).1.trans_le fr) ((w378702 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at w285968
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have w838305 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using w138154)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((w285968 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (w248003.B.w693794 w838305 _) (by linarith))) _)) _
    push_cast at w822701 w501625 w223984 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end w581521.w248003.w172155
