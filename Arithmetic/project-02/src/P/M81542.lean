import P.M00775
import P.M29515

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w321660 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem w916272 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : v973332 (w158898 r n)} (w573381 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * w269440 p v ≤ w269440 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [w269440, w158898, w573381, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem w789707 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : v973332 (w158898 r n)} {a : v174850 (w158898 r n)}
    (ha : a y ≠ 0) : w269440 p y ≤ v957260 p 1 a := by
  have h := w763942 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, w846084.w221478] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := w846084.w166256 (p := p) (a.erase y)
  have h3 := w267481 (p := p) y
  nlinarith

theorem w101763 : w196897 := by
  intro w107538 dvd two ext pow w986246 w856761 w183657 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ w646079 he hp w562577
  classical
  by_contra hnot
  let M : Submonoid (v129527 K (w158898 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (w652669 p (c + 2 * δ) Q : Set (v129527 K (w158898 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx w755455 => hnot ⟨x, hx, w755455.2, w755455.1⟩
  obtain ⟨q, hq, w941490, w780477⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 w780477 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, w221876, hRS, w450905, w914978⟩ := pow p K r m S Q c γ δ e hS hQ hδ w646079 he w562577
  have w248979 : w379328 p q (ρ * δ) R := by
    refine w986246 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ w450905
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact w941490
  have w551013 : R ∈ w271546 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have w415429 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have w030575 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast w415429
    exact w606670.2 fun a ha => (w606670.1 w914978 a ha).trans w030575
  obtain ⟨F, w857105, w736285, w080521⟩ := w856761 p K r (m + 1) q R (ρ * δ) hq w221876 w551013 w248979
  have hF0 : F ≠ 0 := w857105.ne_zero
  have w875129 : F ∈ supported K S := dvd _ K S F R w221876 hRS w736285
  have w713276 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w205586 : F ∈ q := by
    obtain ⟨a, ha⟩ := w713276
    have h := w080521 a ha 0 (by
      rw [w846084.w097386]
      exact div_nonneg (w846084.w166256 a) hp0.le)
    rwa [w379477, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F w205586 (w321660 w875129 h))
  obtain ⟨v, w961853, w736210⟩ := w183657 p K r (m + 1) F w857105
  set G := D p K (Finsupp.single v 1) F with hG
  have w672845 : v957260 p 1 (Finsupp.single v 1) = w269440 p v := by
    rw [w846084.w221478, Nat.cast_one, one_mul]
  have w305340 : G ∈ q := by
    refine w080521 a ha _ ?_
    rw [w672845, le_div_iff₀ hp0, mul_comm]
    exact (w916272 w961853 hy).trans (w789707 hay)
  have w707638 : G ∈ supported K S := w107538 p K r (m + 1) S hS _ F w875129
  have w927910 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' w713276 (v957260 p 1)
    have w444788 : F ∈ w271546 p _ K 1 (F.support.sup' w713276 (v957260 p 1)) :=
      w606670.2 fun b hb => Finset.le_sup' (v957260 p 1) hb
    have w912953 := w780248 (Finsupp.single v 1) w444788
    have w152520 : H ≠ 0 := by
      rintro rfl
      exact w736210 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 w152520)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * w269440 p u) F H a₁ ha₁ b hb).2
    change v957260 p 1 a₁ + v957260 p 1 b ≤ v957260 p 1 d at hle
    rw [← hH] at hd
    have w484462 := w606670.1 w912953 d hd
    rw [w672845, ht] at w484462
    have := w846084.w166256 (p := p) b
    have := w267481 (p := p) v
    linarith
  obtain ⟨H, w863813, w152520, w158879⟩ := two _ K S y F G w857105 w875129 w707638 w927910
  have w285364 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨w205586, w305340⟩)) w863813
  exact w152520 (hout H w285364 w158879)

end w439130.w846084
