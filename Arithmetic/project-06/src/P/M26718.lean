module
public import P.M14627

@[expose] public section

noncomputable section

namespace w439130.w966260.v052606

namespace w031176

open MvPolynomial w548559

section w397142

def w719803 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then w719803 step k else 0) j
termination_by j

theorem w615627 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (w424931 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    w719803 step j = step (w719803 step) j := by
  rw [w719803]
  exact w424931 _ _ _ fun k hk => by simp [hk]

end w397142

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem w992719 (Φ : w943908 K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem w900671 (Φ : w943908 K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have w728137 : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      simpa using Φ.mul (w992719 Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (w728137 b.support))

theorem w585398 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem w071838 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (w059637 p K b Q).coeff 0 = f (w733208 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (w220534 p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem w599059 {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (v463352.v159054 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def w303274 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → w632181 R s m) (o : Option (Fin s)) :
    WittVector p (w632181 R s m) :=
  o.elim (v821038 p (C y) fun k : Fin m => e k) fun i => v821038 p (C (ξ i)) fun k => X (i, k)

theorem w487694 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → w632181 R s m) (o : Option (Fin s)) :
    (w303274 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem w381660 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → w632181 R s m) {n : ℕ}
    (hn : n < m) : (w303274 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem w950017 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → w632181 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (w303274 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : w632181 R s m) else 0) = _
  simp [hn]

theorem w939252 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → w632181 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    v463352.v159054 j (w303274 p y ξ m e o) = v463352.v159054 j (w303274 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [w599059, w599059]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : w943908 K R s H} {y : R} {ξ : Fin s → R}

def w279590 (E : v883623 p K Φ g y ξ) (m : ℕ) (e : ℕ → w632181 R s m) (j : ℕ) : w632181 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (w303274 p y ξ m e (some i)).coeff (j + 1) +
      (w059637 p K (fun o => v463352.v159054 j (w303274 p y ξ m e o)) E.P).coeff (j + 1))

def w758340 (E : v883623 p K Φ g y ξ) (m : ℕ) : ℕ → w632181 R s m :=
  w719803 (w279590 p E m)

theorem w617167 (E : v883623 p K Φ g y ξ) (m : ℕ) (e e' : ℕ → w632181 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : w279590 p E m e j = w279590 p E m e' j := by
  unfold w279590
  have ht : (fun o => v463352.v159054 j (w303274 p y ξ m e o)) = fun o => v463352.v159054 j (w303274 p y ξ m e' o) :=
    funext (w939252 p y ξ h)
  rw [ht]
  rfl

theorem w338612 (E : v883623 p K Φ g y ξ) (m j : ℕ) :
    w758340 p E m j = w279590 p E m (w758340 p E m) j :=
  w615627 _ (w617167 p E m) j

theorem w678324 (hW : w048226 p) (hT : w738273) [CharP R p] (E : v883623 p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : w560912 (w632181 R s m)) (w434792 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → w632181 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (w059637 p K (fun o => v463352.v159054 j (w303274 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, w615786, w857824⟩, hI₁, w873329⟩ := hW (w632181 R s m) Ψ α (j + 1) w434792
  obtain ⟨⟨w280407, w778414, w341983⟩, hI₀, -⟩ := hW (w632181 R s m) Ψ 0 (j + 1) w434792
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have w863238 : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (w857824 γ w).2 (hI₁ γ w h).1
  have w718504 : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w ∈ w280407.F γ := fun γ w h => (w341983 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, w265716 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (w857824 _ w).2 ((hI₁ γ w h).2 h0)
  have w062246 : ∀ (γ : ℤ) w, w ∈ w280407.F γ → w265716 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (w341983 γ w).1 h k hk
  have w760891 : ∀ (γ : ℤ) (t : w632181 R s m), t ∈ Ψ.F γ →
      w265716 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, w265716 Ψ 0 (j + 1) (w220534 p K (w632181 R s m) r) := by
    intro r k _
    rw [zero_mul, w220534, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, w220534 p K (w632181 R s m) r ∈ Ψ₁.F 0 := fun r => w863238 0 _ (hcst r)
  have hc₀ : ∀ r, w220534 p K (w632181 R s m) r ∈ w280407.F 0 := fun r => w718504 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (w632181 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (w632181 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (v463352.v159054 j (w303274 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have w518885 : ∀ o, v463352.v159054 j (w303274 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, w599059, w487694]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have w821773 : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w863238 _ _ (w760891 _ _ (w821773 o))
  have ha₀ : ∀ o, a o ∈ w280407.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact w718504 _ _ (w760891 _ _ (w821773 o))
  have w555566 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : w632181 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine w434792 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (w549586 g E.i₀ i : ℤ) := by
      unfold w549586; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (w857824 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with w532320
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [w599059]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [w381660           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [w950017           p y ξ e i hnm]
          convert w555566 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := w220534 p K (w632181 R s m) with w215133
  have w235021 : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have w455624 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have w782627 : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have w795580 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, w035530⟩ := hT (WittVector p K) (WittVector p (w632181 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P w615786 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) w795580
  have w933932 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ w280407.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (w632181 R s m)) (Option (Fin s)) c w280407 1 0 (g - 1) a 0 Q
      w778414 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := w071838 p (IsScalarTower.toAlgHom K R (w632181 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (w062246 _ _ (w933932 E.P w795580)) hP0
  obtain ⟨tt, w654578⟩ : ∃ tt : Option (Fin s) → WittVector p (w632181 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have w430147 : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (w585398 o E.P).trans w795580
  have w345153 : ∀ o, w265716 Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [w654578]; exact w760891 _ _ (by simpa using w062246 _ _ (w933932 _ (w430147 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (w062246 _ _ (sub_mem (w933932 _ (w430147 o)) (w718504 _ _ (w345153 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, w654578]
    exact sub_eq_zero.2 rfl
  obtain ⟨w189907, hp1, hp2, hp3, w431311⟩ : ∃ w189907 : Bool × Option (Option (Fin s)) → WittVector p (w632181 R s m),
      w189907 (false, none) = eval₂ c a E.P ∧
      w189907 (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, w189907 (false, some o) = tt o * h o) ∧
      (∀ o, w189907 (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, w189907 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun w215611 => w189907 (true, w215611)),
      Fintype.sum_option (fun w215611 => w189907 (false, w215611)), hp1, hp2]
    simp only [hp3, w431311]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      w403795 p Ψ α (-(2 * g : ℤ)) (j + 1) (w189907 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (w857824 _ _).1 (w615786 (by linarith) hPa)
    · rw [hp3]
      exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (w863238 _ _ (w345153 o)) (hh₁ o)))
    · rw [hp2]; exact (w857824 _ _).1 (w615786 (by linarith) w035530)
    · rw [w431311]; exact (w857824 _ _).1 (w615786 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have w120650 := w873329 (-(2 * g : ℤ)) _ Finset.univ w189907 hball (j + 1) (by omega) le_rfl
  have w499190 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine w434792 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((w857824 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have w639332 : ∀ x, (w189907 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact w499190 _ _ hPa (by linarith)
    · rw [hp3, w654578, w548559.w704070]
      simp [hh, w599059]
    · rw [hp2]; exact w499190 _ _ w035530 (by linarith)
    · rw [w431311]; exact w499190 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have w687996 : (∑ x, w189907 x).coeff (j + 1) - ∑ x, (w189907 x).coeff (j + 1) + ∑ x, (w189907 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (w434792 hle w120650) (sum_mem fun x _ => w639332 x)
  rw [sub_add_cancel] at w687996
  show (eval₂ c (fun o => v463352.v159054 j (w303274 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => v463352.v159054 j (w303274 p y ξ m e o)) = a + h from funext w518885, hsum]
  exact w687996

theorem w015135 (hW : w048226 p) (hT : w738273) [CharP R p] (E : v883623 p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : w560912 (w632181 R s m)) (w434792 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * w758340 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have w167635 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have w795580 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have w513159 : ∀ o, w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => w900671 Φ _ hc0 _ w167635 ((w585398 o E.P).trans w795580)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (w513159 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have w432643 : E.M * E.M' = 1 := by
    simp only [v883623.M, v883623.M']
    linear_combination
      (E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, w758340 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (w992719 Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, w432643, one_pow, map_one, one_mul] at h3
    refine w434792 (le_of_eq ?_) h3
    push_cast; ring
  have hr := w678324 p hW hT E hα hg Ψ w434792 hC hX (w758340 p E m) hj he
  have w036682 : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [v883623.M']
    linear_combination (-E.u') * E.hu
  rw [w338612, w279590, ← mul_assoc, mul_neg, ← map_mul, w036682,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [w950017 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have w807921 : w549586 g E.i₀ i = 4 * g := by simp [w549586, hi]
      rw [w807921] at hx
      refine w434792 (le_of_eq ?_) (Ψ.mul (hC _ _ (w992719 Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (w513159 (some i))
        rwa [hg'] at this
      have w128653 : w549586 g E.i₀ i = 8 * g := by simp [w549586, hi]
      rw [w128653] at hx
      refine w434792 ?_ (Ψ.mul (hC _ _ (w992719 Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (w434792 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (w992719 Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem w882736 [CharP K p] (hL : w568536 p) (E : v883623 p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (w059637 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (w758340 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : w632181 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have w063781 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have w744408 : ∀ r, φ (C r) = f r := fun r => by rw [← w063781, eval₂_C]; rfl
  have w249483 : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← w063781, eval₂_X]
  have w428092 : ∀ w : WittVector p K, WittVector.map φ (w220534 p K (w632181 R s m) w) = w220534 p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [w220534, w220534, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, w744408, AlgHom.commutes]
  have w055743 : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have w763468 : ∀ o, v463352.v159054 j (o.elim Y x) =
      WittVector.map φ (v463352.v159054 j (w303274 p y ξ m (w758340 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, w599059, w599059]
    split_ifs with hn
    · rcases n with _ | n
      · rw [w487694, w744408, w055743]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [w381660           p y ξ _ hnm, ← w063781]
          exact ih n (by omega) hnm
        · rw [w950017           p y ξ _ i hnm, w249483]
          rfl
    · rw [map_zero]
  have w745081 := hL (WittVector p K) A (Option (Fin s)) (w220534 p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at w745081
  rw [show (eval₂ (w220534 p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at w745081
  have w592256 : eval₂ (w220534 p K A) (fun o => v463352.v159054 j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (w220534 p K (w632181 R s m)) (fun o => v463352.v159054 j (w303274 p y ξ m (w758340 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext w428092).symm
    · funext o; exact w763468 o
  have w378092 : ∀ o, (eval₂ (w220534 p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    w071838 p f _ _ w055743 _
  rw [w592256, WittVector.map_coeff, Fintype.sum_option] at w745081
  simp only [w378092, Option.elim_none, Option.elim_some] at w745081
  have hq : (f E.u * f (w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [w338612, w279590, w063781]
  unfold w059637
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, w744408]
  simp only [w950017 p y ξ _ _ hj, w249483]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * w745081 + (-Y.coeff (j + 1)) * hq

end Witt

end w031176

open MvPolynomial w031176 in
theorem w483559 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w090059 p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => w758340 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    w882736 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, w434792, hΨ, w800569, w563723⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (w015135 p hW hT E hg hα Ψ w434792 w800569 w563723 j j.2)

end w439130.w966260.v052606
