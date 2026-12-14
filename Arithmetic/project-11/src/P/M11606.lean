import P.M31974
import P.M28462
import P.M97001
import P.M05823

section

noncomputable section

namespace w403962.w820376.w057328.w250240

open MvPolynomial w548559 w357961.w560388.w846893 w820376.v758221
  w820376.v758221.w031176

section w090445

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def w756643 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def w171756 (m k : ℕ) (l : Fin s) : w759676.w049458 F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def w738048 (m : ℕ) (e : ℕ → Fin s → w759676.w049458 F s m) (l : Fin s) : WittVector p
    (w759676.w049458 F s m) :=
  w759676.w058437 p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def w857413 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (w756643 p f).det)⁻¹ * algebraMap _ F ((w756643 p f).adjugate i l)) ^ p ^ (k + 1)

def w014578 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → w759676.w049458 F s m) (k : ℕ) (i : Fin s) : w759676.w049458 F
        s m :=
  ∑ l, C (w857413 p f k i l) * (w171756 m k l -
    (eval₂ (w220534 p K (w759676.w049458 F s m))
        (fun l' => v463352.v159054 k (w738048 (K := K) p m e l')) (f l)).coeff (k + 1))

def w397947 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    w759676.w049458 F s m :=
  v758221.w031176.w719803 (w014578 p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem w162797 (m : ℕ) {e e' : ℕ → Fin s → w759676.w049458 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    v463352.v159054 k (w738048 (K := K) p m e l) = v463352.v159054 k (w738048 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [v758221.w031176.w599059, v758221.w031176.w599059]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem w828965 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    w397947 (F := F) p f m k = w014578 p f m (w397947 p f m) k := by
  unfold w397947
  refine v758221.w031176.w615627 _ (fun e e' k h => ?_) k
  unfold w014578
  have ht : (fun l' => v463352.v159054 k (w738048 (K := K) p m e l')) =
      fun l' => v463352.v159054 k (w738048 (K := K) p m e' l') :=
    funext (w162797 p m h)
  rw [ht]

omit [CharP K p] in
theorem w678324 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : w560912 S)
    (w434792 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (w055743 : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (w220534 p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : w560912 (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ w403795 p Ψ a γ (j + 1) w := fun a =>
    ⟨w220285 p w434792 a (j + 1), w467265 w434792, fun _ _ => w388815 w434792⟩
  obtain ⟨Ψ₁, w615786, w857824⟩ := ball α
  obtain ⟨w280407, w778414, w341983⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have w863238 : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (w857824 γ w).2 (w403795.w282900 w434792 h)
  have w718504 : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w ∈ w280407.F γ :=
    fun γ w h => (w341983 γ w).2 (w403795.w282900 w434792 h)
  have shift : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (w857824 _ w).2 (w403795.w968619 w434792 h h0)
  have w062246 : ∀ (γ : ℤ) w, w ∈ w280407.F γ → w265716 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (w341983 γ w).1 h k hk
  have w760891 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → w265716 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, w265716 Ψ 0 (j + 1) (w220534 p K S r) := by
    intro r k _
    rw [zero_mul, w220534, WittVector.map_coeff]
    exact hc _
  set c := w220534 p K S with w215133
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => w863238 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ w280407.F 0 := fun r => w718504 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have w518885 : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w863238 _ _ (w760891 _ _ (w055743 o))
  have ha₀ : ∀ o, a o ∈ w280407.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w718504 _ _ (w760891 _ _ (w055743 o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (w857824 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with w532320
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, w035530⟩ := w334850 c Ψ₁ κ β g a h P w615786 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have w933932 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ w280407.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (w334850 c w280407 κ 0 g a 0 Q
      w778414 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, w654578⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have w430147 : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (v758221.w031176.w585398 o P).trans hP
  have w345153 : ∀ o, w265716 Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [w654578]; exact w760891 _ _ (by simpa using w062246 _ _ (w933932 _ (w430147 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (w062246 _ _ (sub_mem (w933932 _ (w430147 o)) (w718504 _ _ (w345153 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, w654578]
    exact sub_eq_zero.2 rfl
  obtain ⟨w189907, hp1, hp2, hp3, w431311⟩ : ∃ w189907 : Bool × Option (Fin s) → WittVector p S,
      w189907 (false, none) = eval₂ c a P ∧
      w189907 (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, w189907 (false, some o) = tt o * h o) ∧
      (∀ o, w189907 (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, w189907 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun w215611 => w189907 (true, w215611)),
      Fintype.sum_option (fun w215611 => w189907 (false, w215611)), hp1, hp2]
    simp only [hp3, w431311]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have w374946 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have w814361 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      w403962.w403795 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (w189907 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (w857824 _ _).1 hPa
    · rw [hp3]
      exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (w863238 _ _ (w345153 o)) (hh₁ o)))
    · rw [hp2]; exact (w857824 _ _).1 (w615786 (by linarith) w035530)
    · rw [w431311]; exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have w120650 := w403795.w576146 w434792 Finset.univ w189907 hball le_rfl
  have w499190 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact w434792 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((w857824 γ w).1 hw (j + 1) le_rfl)
  have w639332 : ∀ x, (w189907 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := w062246 _ _ (w933932 P hP) (j + 1) le_rfl
      exact w434792 (mul_le_mul_of_nonneg_right (by rw [w374946]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, w654578, w548559.w704070, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact w499190 _ _ w035530 (by push_cast at h3 ⊢; linarith)
    · rw [w431311]; exact w499190 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have w687996 : (∑ x, w189907 x).coeff (j + 1) - ∑ x, (w189907 x).coeff (j + 1) +
      ∑ x, (w189907 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (w434792 hle w120650) (sum_mem fun x _ => w639332 x)
  rw [sub_add_cancel] at w687996
  rw [show b = a + h from funext w518885, hsum]
  exact w687996

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem w627621 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (w759676.w049458 F s m) p] (Ψ : w560912
        (w759676.w049458 F s m))
    (w434792 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (w759676.w049458 F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (w857413 p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → w171756 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, w397947 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have w235021 : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have w073504 : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have w532320 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [w828965, w014578]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine w678324 p Ψ w434792 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [v758221.w031176.w599059, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [v758221.w031176.w599059, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have w825786 : n' < m := by omega
    have e : (w738048 (K := K) p m (w397947 (F := F) p f m) l').coeff (n' + 1) =
        w397947 (F := F) p f m n' l' := by
      change (if h : n' < m then w397947 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [w825786, dite_true]
    rw [e]
    convert ih n' (by omega) w825786 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [v758221.w031176.w599059, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end w090445

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem w101709 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (w759676.w092630 p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem w656950 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (w759676.w092630 p K x P) =
      w759676.w092630 p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem w491902 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (w662867 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, w662867, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem w586860 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (w658321 : F →+* L) (x : Fin s → WittVector p L)
    (w195420 : ∀ a : MvPolynomial (Fin s) K, w658321 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (w756643 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ w658321
        (fun v : Fin s × Fin m => (w759676.w092630 p K x (f v.1)).coeff (v.2 + 1))
      (w397947 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (w759676.w092630 p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : w759676.w049458 F s m →+* L := eval₂Hom w658321 y with hφ
  have w063781 : ∀ Q, eval₂ w658321 y Q = φ Q := fun Q => rfl
  have w744408 : ∀ r, φ (C r) = w658321 r := fun r => eval₂_C _ _ _
  have w249483 : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have w285175 : ∀ r : K, w658321 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, w195420,
      MvPolynomial.algebraMap_eq, aeval_C]
  have w428092 : ∀ w : WittVector p K, WittVector.map φ (w220534 p K (w759676.w049458 F s m) w) =
      w220534 p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [w220534, w220534, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, w744408, w285175]
  set w155750 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with w774950
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [w063781]
  have w763468 : ∀ l', v463352.v159054 k (x l') =
      WittVector.map φ (v463352.v159054 k (w738048 (K := K) p m (w397947 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, v758221.w031176.w599059, v758221.w031176.w599059]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [w744408, w195420, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then w397947 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← w063781, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := w416825 p (w220534 p K L) x
  have w220781 : ∀ l, φ ((eval₂ (w220534 p K (w759676.w049458 F s m))
      (fun l' => v463352.v159054 k (w738048 (K := K) p m (w397947 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (w220534 p K L) (fun l' => v463352.v159054 k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext w428092
    · funext l'
      exact (w763468 l').symm
  have w513829 : ∀ l l', (eval₂ (w220534 p K L) x (pderiv l' (f l))).coeff 0 = w155750 (w756643 p f l l') :=
    fun l l' => w101709 p x _
  have w352298 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (w220534 p K L) (fun l' => v463352.v159054 k (x l')) (f l)).coeff (k + 1) =
      ∑ l', w155750 (w756643 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [w513829] at h
    change (eval₂ (w220534 p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have w662867 : ((w756643 p f).adjugate.map w155750) * ((w756643 p f).map w155750) = w155750 (w756643 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix w155750) (Matrix.adjugate_mul (w756643 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [w828965, w014578, map_sum]
  have w220495 : ∀ l, φ (C (w857413 p f k i l) * (w171756 m k l -
      (eval₂ (w220534 p K (w759676.w049458 F s m))
        (fun l' => v463352.v159054 k (w738048 (K := K) p m (w397947 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((w155750 (w756643 p f).det)⁻¹ * ((w756643 p f).adjugate.map w155750) i l) ^ p ^ (k + 1) *
        ∑ l', ((w756643 p f).map w155750) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, w220781, w744408, w171756]
    simp only [hk, ↓reduceDIte]
    rw [w249483, w352298, w857413, map_pow, map_mul, map_inv₀, w195420, w195420]
    rfl
  simp only [w220495]
  exact w491902 p (k + 1) _ hΔ _ _ w662867 _ i

def w797221 (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem w770542 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (w756643 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((w759676.w092630 p K (w797221 p s) (f v.1)).coeff (v.2 + 1)))
        (w397947 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have w994600 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp w994600
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let w229205 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (w797221 p s l)
  have hx0 : ∀ l, (w229205 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [w229205, w797221, WittVector.map_coeff]
  have w000881 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (w229205 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have w195420 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (w229205 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, w000881]
    rfl
  have w870431 : aeval (fun l => (w229205 l).coeff 0) (w756643 p f).det ≠ 0 := by
    rw [← w195420]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((w759676.w092630 p K (w797221 p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (w759676.w092630 p K w229205 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (w759676.w092630 p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (w797221 p s l)) (f v.1)).coeff _
    rw [← w656950, WittVector.map_coeff]
    rfl
  rw [hy, w586860 p f _ w229205 w195420 w870431 m k hk i]
  change (WittVector.map (algebraMap U L) (w797221 p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end w403962.w820376.w057328.w250240
