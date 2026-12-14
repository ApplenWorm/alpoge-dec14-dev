import P.M72315
import P.M28350
import P.M97001
import P.M08072

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : w560912 S} {α m : ℕ}

private theorem w791119 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + w585940 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [w250781]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, w121448, zero_add]
  · rintro (_ | n)
    · exact Or.inr (w250781 _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem w794014 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, w403795 p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (w403795.w576146 hΦ t c h hj)) (sum_mem hc)

private theorem w473871 [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, w403795 p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, w403795 p Φ α κ m (a i))
    (hh : ∀ i, w403795 p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    w403795 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      w403795 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← w388815 (p := p) hΦ] at *
  exact w334850 c _ κ δ g a h P (w467265 hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section w767491

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : w759676.w440855 K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem w945301 [CharP (w759676.w049458 R s m) p] (E :
    w759676.w727860 p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : w560912 (w759676.w049458 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, w202215 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (w759676.w761600 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := w303274 p m y ξ j (w202215 p m E)
  set a : Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with w112074
  set h : Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
    fun o => w585940 p 0 (fun k => (z o).coeff (k + 1)) with w362091
  have hz : z = a + h := funext fun o => (w791119 (z o)).symm
  have w333658 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, w403795 p Ψ α' 0 m (w220534 p K (w759676.w049458 R s m) x) := by
    intro α' x k _
    rw [w220534, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (w800569 0 _ (w738484 Φ _))
  have ha : ∀ α' o, w403795 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [w112074, WittVector.teichmuller_coeff_zero, w333658]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using w800569 1 _ this
    · rw [w112074, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, w403795 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [w362091, w121448]
    rcases o with _ | i
    · change w581790 j (w202215 p m E) k ∈ _
      by_cases hkj : k < j
      · rw [w581790, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [w581790, ite_eq_right hkj]; exact zero_mem _
    · change w581790 j (w175993 m R i) k ∈ _
      by_cases hkj : k < j
      · rw [w581790, ite_eq_left hkj, w175993, dite_eq_left (by omega)]
        refine hΨ ?_ (w563723 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ w549586 g E.i₀ i := by
          unfold w549586; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [w581790, ite_eq_right hkj]; exact zero_mem _
  have w190862 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [w362091, w121448, z, w303274, w581790]
  have w676923 : E.P.totalDegree ≤ g := E.w015335.le
  have w795580 : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (w585398 o E.P).trans w676923
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      w265716 Ψ (g : ℤ) m (w759676.w761600 p K a Q) := by
    intro Q hQ k hk
    have := (w473871 hΨ (α := 0) (w220534 p K (w759676.w049458 R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => w403795.v665726) Q hQ).1 k hk
    simpa [w759676.w761600] using this
  have w184068 : (w759676.w761600 p K a E.P).coeff 0 = 0 := by
    rw [w071838 (IsScalarTower.toAlgHom K R (w759676.w049458 R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [w112074, w333658, MvPolynomial.algebraMap_eq]) E.P, E.w712243, map_zero]
  have hPa : w403795 p Ψ α ((g : ℤ) - α) m (w759676.w761600 p K a E.P) :=
    w403795.w968619 hΨ (hI _ w676923) w184068
  set b : Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
      fun o => w759676.w761600 p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with w846561
  set vb : Option (Fin s) → WittVector p (w759676.w049458 R s m) :=
    fun o => w585940 p 0 (fun k => (b o).coeff (k + 1)) with w624205
  have w802162 : ∀ o, w403795 p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => w403795.w282900 hΨ ?_
    rintro (_ | k) hk
    · simpa [w846561] using hI _ (w795580 o) 0 (Nat.zero_le _)
    · rw [w846561, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, w403795 p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => w403795.w968619 hΨ ?_ (w250781 _ _)
    rintro (_ | k) hk
    · rw [w624205, w250781]; exact zero_mem _
    · rw [w624205, w121448]; exact hI _ (w795580 o) (k + 1) hk
  set rem := eval₂ (w220534 p K (w759676.w049458 R s m)) (a + h) E.P - eval₂ (w220534 p K
      (w759676.w049458 R s m)) a E.P -
    ∑ o, eval₂ (w220534 p K (w759676.w049458 R s m)) a (pderiv o E.P) * h o
  have hR : w403795 p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (w473871 hΨ (w220534 p K (w759676.w049458 R s m)) (hc α) (ha α) hh E.P w676923).2
  have hsplit : w759676.w761600 p K z E.P = w759676.w761600 p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (w220534 p K (w759676.w049458 R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (w791119 (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, w759676.w761600]
    abel
  have h2 : w403795 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    w403795.v078602 hΨ fun o _ => (w802162 o).mul hΨ (hh o)
  have h3 : w403795 p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    w403795.v078602 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine w794014 hΨ _ _ hjm (fun o _ => (w802162 o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [w846561, w704070, w190862, mul_zero]; exact zero_mem _
  have w915672 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := w794014 hΨ (Finset.univ : Finset (Fin 4))
    ![w759676.w761600 p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact w915672
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem w478965 [CharP (w759676.w049458 R s m) p] (E : w759676.w727860 p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : w560912 (w759676.w049458 R s m)} (hΨ : Monotone Ψ.F)
    (w800569 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (w563723 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.w608686 ^ p ^ (j + 1)) * w202215 p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      w202215 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := w945301 E hα hΨ w800569 w563723 hj fun k hk => (IH k hk (by omega)).2
  have w721173 : ∀ o, w465624 p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := w585398 o E.P; have := E.w015335; omega)
      (w147286 Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have w344452 : E.w608686 * E.u = -E.u' := by
    have := E.w625676
    simp only [w759676.w727860.w608686]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with w603913
  set S := ∑ i, C (w465624 p E (some i) ^ q) * w175993 m R i j
  set T := (w759676.w761600 p K (w303274 p m y ξ j (w202215 p m E)) E.P).coeff (j + 1)
  have key : C (E.w608686 ^ q) * w202215 p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [w234163, w608930, ← w344452, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, w175993, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * w465624 p E (some E.i₀) = -1 := by
        have := E.w896026; simp only [w465624]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (w800569 _ _ (w992719 Φ (neg_mem Φ.one_mem) q)) (w563723 _))
      simp [w549586]
    · have hC := w800569 _ _ (w992719 Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (w721173 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (w563723 _))
      simp only [w549586, ite_eq_right hi, w603913]; push_cast; ring
  have w000959 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (w800569 _ _ (w992719 Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [w603913]; push_cast; nlinarith
  have h1 : C (E.w608686 ^ q) * w202215 p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS w000959)
  refine ⟨h1, ?_⟩
  have e : w202215 p m E j = C (E.w094605 ^ q) * (C (E.w608686 ^ q) * w202215 p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, w376939, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (w800569 _ _ (w992719 Φ (w782932 E hg) q)) h1)
  rw [w603913]; push_cast; ring

end w767491

theorem w526287 {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    w759676.w440855 K R s H}
    {y : R} {ξ : Fin s → R} (E : w759676.w727860 p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → w759676.w049458 R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.w608686 ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (w759676.w761600 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => w202215 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    w935169 E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← w082560]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (w759676.w049458 R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (w759676.w049458 R s m) p := charP_of_injective_algebraMap' K p
  exact (w478965 E hα (w213167 Φ m g α E.i₀) (w501555 Φ m g α E.i₀)
    (w982819 Φ m g α E.i₀) hg j j.isLt).1

end w403962.w506519
