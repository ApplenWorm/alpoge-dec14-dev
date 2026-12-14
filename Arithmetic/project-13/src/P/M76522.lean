import P.M85428

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w612872)
open w439130.w000119.w851393 (w434807 w685179 w378666 w293803 v224228)

namespace w748091

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def w366165 (ω : w667447 r → ℝ) (lam : ℝ) (x : WittVector p (v129527 K (w049505 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ w271546 p (w049505 r m) K ω (lam * p ^ j / p ^ m)

theorem w579604 {ω : w667447 r → ℝ} {γ γ' : ℝ} {Q : v129527 K (w049505 r m)}
    (h : Q ∈ w271546 p (w049505 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ w271546 p (w049505 r m) K ω γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

theorem w366165.mono {ω : w667447 r → ℝ} {lam w952561 : ℝ} {x : WittVector p (v129527 K (w049505 r m))}
    (h : w366165 p K r m ω lam x) (hle : lam ≤ w952561) : w366165 p K r m ω w952561 x := fun j hj =>
  w579604 (h j hj) (by gcongr)

variable {ω : w667447 r → ℝ}

theorem w366165.mul (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (v129527 K (w049505 r m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K r m ω lam x) (hy : w366165 p K r m ω mu y) :
    w366165 p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (w049505 r m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).1

theorem w366165.add (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (v129527 K (w049505 r m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K r m ω lam x) (hy : w366165 p K r m ω mu y) :
    w366165 p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (w049505 r m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).2.1

theorem w366165.v121055 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (v129527 K (w049505 r m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K r m ω lam x) (hy : w366165 p K r m ω mu y) :
    w366165 p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (w049505 r m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).2.2

theorem w366165.const (hW : w685179) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    w366165 p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (w049505 r m) m ω hω).2.2.1 c j

theorem w366165.w317477 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) (l : w667447 r) :
    w366165 p K r m ω (ω l) (w317477 p (w049505 r m) K l) :=
  (hW p K (w049505 r m) m ω hω).2.2.2 l rfl

theorem w366165.w742607 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam)
    {c : v129527 K (w049505 r m)}
    (hc : c ∈ w271546 p (w049505 r m) K ω (lam / p ^ m)) :
        w366165 p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (w049505 r m) m ω hω).2.1 c lam w605702 hc

omit [Fact p.Prime] in
theorem w366165.v925346 {lam : ℝ} {x : WittVector p (v129527 K (w049505 r m))}
    (h : w366165 p K r m ω lam x) :
    x.coeff 0 ∈ w271546 p (w049505 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem w366165.pow (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam)
    {x : WittVector p (v129527 K (w049505 r m))} (hx : w366165 p K r m ω lam x) (n : ℕ) :
    w366165 p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := w366165.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) w605702 hx

theorem w366165.v227210 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (v129527 K (w049505 r m)))
    (hf : ∀ i ∈ s, w366165 p K r m ω lam (f i)) :
    w366165 p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := w366165.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω w605702 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev w960217 : v973332 (w049505 r m) := ⟨(w667447.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def w495699 : Subring (WittVector p (v129527 K (w049505 r m))) :=
  (WittVector.map (supported K {v : v973332 (w049505 r m) | v ≠ w960217 r m}).val.toRingHom).range

theorem w250939 {x : WittVector p (v129527 K (w049505 r m))} :
    x ∈ w495699 p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : v973332 (w049505 r m) | v ≠ w960217 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem w551056 {x : WittVector p (v129527 K (w049505 r m))} (hx : x ∈ w495699 p K r m)
    (j : ℕ) :
    w960217 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (w250939.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem w501549 (c : WittVector p K) :
    WittVector.map (C : K →+* v129527 K (w049505 r m)) c ∈ w495699 p K r m :=
  w250939.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem w566695 {l : w667447 r} (hl : l ≠ w667447.beta) :
    w317477 p (w049505 r m) K l ∈ w495699 p K r m :=
  w250939.2 fun j => by
    simp only [w317477, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : v973332 (w049505 r m) => v.1.1) he)
    · exact zero_mem _

theorem w795616 {c : v129527 K (w049505 r m)}
    (hc : c ∈ supported K {v : v973332 (w049505 r m) | v ≠ w960217 r m}) :
    WittVector.teichmuller p c ∈ w495699 p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w003493 [CharP K p] (hInv : w434807) (y : WittVector p (v129527 K (w049505 r m))) :
    ∃ w : WittVector p (v129527 K (w049505 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : w667447 r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → w366165 p K r m ω lam y →
        w366165 p K r m ω (m * lam) w) ∧
      (y ∈ w495699 p K r m → w ∈ w495699 p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (w049505 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam w605702 hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam w605702 hω hy j hj
  · intro hy
    refine w250939.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v w573381 => ?_
      rintro rfl
      exact h3 (w960217 r m) (fun i _ => w551056 hy i) j hj w573381
    · exact zero_mem _

theorem w116072 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (w317477 p (w049505 r m) K w667447.v198511 -
        WittVector.map C (θ u) * w317477 p (w049505 r m) K w667447.w136368) := by
  simp [w151515, w454515, eval₂_prod]

theorem w578755 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    w479220 p K r m (w673526 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        w317477 p (w049505 r m) K w667447.beta ^ r * w317477 p (w049505 r m) K w667447.v537254 := by
  rw [w116072]
  simp [w479220, w673526, w597723, eval₂_prod]

theorem w309837 [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511]
            (w612872 (v224228 p K m g₀) (fun w => v224228 p K m (θ w)) v)) =
      (w207692 p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (v129527 K (w049505 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (v129527 K (w049505 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, w207692, map_mul, map_prod]
  simp [w612872, v224228, iterateFrobenius_def, w199037, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (v129527 K (w049505 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : w667447 r → ℝ}

theorem w841009 (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ w191924 q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem w582062 : τ w667447.w136368 ≤ w191924 q r τ := le_max_left _ _

theorem w728671 : τ w667447.v198511 ≤ w191924 q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem w002539 (hq : 1 ≤ q) :
    r * τ w667447.beta + τ w667447.v537254 ≤ q * w191924 q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ w667447.beta + τ w667447.v537254) / q ≤ w191924 q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem w966828 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    w366165 p K r m τ (w191924 q r τ) (w317477 p (w049505 r m) K w667447.v198511 -
      WittVector.map C θ * w317477 p (w049505 r m) K w667447.w136368) := by
  have h := (w366165.w317477 (p := p) (K := K) (m := m) hW hτ w667447.v198511).v121055 hW hτ (hτ _)
    (by simpa using hτ w667447.w136368) ((w366165.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (w366165.w317477 hW hτ w667447.w136368))
  refine h.mono (max_le w728671 ?_)
  simpa using w582062

theorem w160343 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    w366165 p K r m τ (((q : ℝ) - 1) * w191924 q r τ) (w207692 p K r m g₀ θ v) := by
  have hχ := w841009 (q := q) hτ
  have h := (w366165.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (w366165.v227210 hW hτ hχ (Finset.univ.erase v) _ fun u _ => w966828 hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem w023988 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    w366165 p K r m τ (q * w191924 q r τ)
        (w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := w841009 (q := q) hτ
  have h := (w366165.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (w366165.v227210 hW hτ hχ Finset.univ _ fun u _ => w966828 hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [w116072]
  exact h

theorem w855405 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    w366165 p K r m τ (q * w191924 q r τ)
      (WittVector.map C c * w317477 p (w049505 r m) K w667447.beta ^ r * w317477 p
          (w049505 r m) K w667447.v537254) := by
  have hb : 0 ≤ (r : ℝ) * τ w667447.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((w366165.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((w366165.w317477 hW hτ w667447.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (w366165.w317477 hW hτ w667447.v537254)
  exact h.mono (by linarith [w002539 (τ := τ) hq])

theorem w638767 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    w366165 p K r m τ (q * w191924 q r τ)
      (WittVector.map C c * w479220 p K r m (w673526 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * w191924 q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (w841009 hτ)
  have hb : 0 ≤ (r : ℝ) * τ w667447.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [w578755, ← map_pow]
  have h1 := (w366165.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (w023988 hW hτ g₀ θ)
  have h2 := ((w366165.w317477 (p := p) (K := K) (m := m) hW hτ w667447.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (w366165.w317477 hW hτ w667447.v537254)
  have h3 := h1.v121055 hW hτ (by linarith) (by linarith [hτ w667447.v537254]) h2
  have h4 := (w366165.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (w002539 hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : w667447 r → ℝ}

theorem w651919 (hW : w685179) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (v129527 K (w049505 r m))} (θ : WittVector p K)
    (hy : w366165 p K r m τ (((q : ℝ) - 1) * w191924 q r τ) y)
    (hw : w366165 p K r m τ (m * (((q : ℝ) - 1) * w191924 q r τ)) w)
    (hY : w366165 p K r m τ (q * w191924 q r τ) Y)
    (w512847 : w366165 p K r m τ (q * w191924 q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ w271546 p (w049505 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * w191924 q r τ) / p ^ m) ∧
    w366165 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p (w049505 r m) K w667447.w136368) ∧
    w366165 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p
          (w049505 r m) K w667447.w136368) +
        Y * w) ∧
    w366165 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ) (Z * w) := by
  have hχ : 0 ≤ w191924 q r τ := w841009 hτ
  have w094685 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * w191924 q r τ := mul_nonneg w094685 hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * w191924 q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * w191924 q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * w191924 q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ w271546 p (w049505 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * w191924 q r τ) / p ^ m) := by
    have := w539713 hy.v925346 (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (w366165.w742607 hW hτ h1 hc).mul hW hτ h1 (hτ _) (w366165.w317477 hW hτ w667447.w136368)
  have hL' : w366165 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p (w049505 r m) K w667447.w136368) :=
    hL.mono (by nlinarith [w582062 (q := q) (τ := τ)])
  have w638798 := hY.mul hW hτ h3 h2 hw
  have w193155 := w512847.mul hW hτ h3 h2 hw
  have w257143 := (w366165.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, w193155.mono (le_of_eq (by ring))⟩
  refine (w257143.add hW hτ (by linarith) (by linarith) w638798).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem w002869 (hW : w685179) (w192164 : w378666) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (v129527 K (w049505 r m))} (θ : WittVector p K)
    (hy : w366165 p K r m τ (((q : ℝ) - 1) * w191924 q r τ) y)
    (hw : w366165 p K r m τ (m * (((q : ℝ) - 1) * w191924 q r τ)) w)
    (hY : w366165 p K r m τ (q * w191924 q r τ) Y)
    (w512847 : w366165 p K r m τ (q * w191924 q r τ) Z)
    (P : v129527 K (w158898 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ w271546 p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        w293803 p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p (w049505 r m) K w667447.w136368,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p
                (w049505 r m) K w667447.w136368) +
              Y * w]
          ![0, Z * w] ∈
      w271546 p (w049505 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * w191924 q r τ) := by
  obtain ⟨hc, hL, hx1, w193155⟩ := w651919 hW hτ hq θ hy hw hY w512847
  have hχ : 0 ≤ w191924 q r τ := w841009 hτ
  have w094685 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ := mul_nonneg (by nlinarith) hχ
  have w800715 := w192164 p K (w049505 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p (w049505 r m) K w667447.w136368,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * w317477 p
          (w049505 r m) K w667447.w136368) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine w579604 (w294710 (w539713 hc (p ^ m * D - N₀)) w800715) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * w191924 q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * w191924 q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * w191924 q r τ * (N₀ / p ^ m)) =
        w191924 q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, w193155 j hj⟩

end Root

end w748091
end w439130.w906888.w042895.w851393
