module
public import P.M35342
public import P.M10417
public import P.M02230
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (k) in
def w143574 (p : ℕ) (x : F) (ε : v921748 k F → F) : Prop :=
  ε ∈ w365380 k F ∧ ∀ P : v921748 k F,
    P.1 (x ^ (p - 1) + w093574 k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * w963748 k x P)

theorem w508460 {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem w143574.w404241 (hx : w903725 k x) (hg : 2 ≤ w236986 k F)
    {ε : v921748 k F → F} (hε : w143574 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ w943667 k x n) (he0 : e ≠ 0) :
    ∃ η ∈ w943667 k x j, w081683 k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := w963748 k x with hW
  set Z : w385141 k F := w269440 k e + (n : ℤ) • W with w512847
  have w019127 : 0 ≤ Z := (w756711 he0).1 he
  have w000035 : W.degree = 2 * (w236986 k F : ℤ) - 2 := (w408814 hx).1
  have hα : e ^ m • ε ∈ w365380 k F := (w365380 k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := w813036 hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have w304012 : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with w502788
  have w806057 : ∀ P : v921748 k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [v921748.w719894 P he0, w512847, Finsupp.add_apply, Finsupp.smul_apply, w042603, smul_eq_mul]
    congr 1
    ring
  have w337904 : ∀ P : v921748 k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [w502788, mul_sub, mul_div_cancel₀ _ w304012]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, w806057 P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have w197245 : ∀ P : v921748 k F, P.1 (w093574 k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have w323015 : 0 ≤ Z P := w019127 P
    rcases w323015.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (w337904 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (w953014 hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (w218014 hx P (w337904 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + w093574 k x hh with hθ
  have w254123 : θ ∈ w169090 (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + w093574 k x (ε P)) - w093574 k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (w019127 P)
      rw [← hW]
      linarith
    · refine (w197245 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have w795580 : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have w031579 : Z.degree = (n : ℤ) * W.degree := by
      rw [w512847, map_add, w559978, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, w031579, w000035, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [w947708 w795580, Submodule.mem_bot] at w254123
  exact w991780 p hx hh w254123

theorem w143574.w871979 (hx : w903725 k x) (hg : 2 ≤ w236986 k F)
    {ε : v921748 k F → F} (hε : w143574 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ w943667 k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : w943667 k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, w081683 k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := w060696 hx ((w365380 k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have w441061 : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, w713276⟩ := hε.w404241 hx hg hp hj he he0
  exact w713276 (by rw [hswap, ← hφ]; exact w441061 (hη hh))

end w439130.w250134
