import P.M63488
import P.M81211

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

namespace w276381

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w412098 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem w282860 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) : Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w062064 (x y : ℝ) : w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

theorem w398150 {M M' N N' : Submodule K (v129527 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : v129527 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y := fun _ hQ => w282860 hQ h

theorem w622983 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (hQ : Q ∈ w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * w271546 p dep K ω x * w271546 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact w398150 le_rfl (w062064 x y) h1

theorem w120390 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ w271546 p dep K ω x) (hQ : Q ∈ M * w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact w622983 M hQ hP

theorem w619949 (A B : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ A * w271546 p dep K ω x) (hQ : Q ∈ B * w271546 p dep K ω y) : P * Q ∈ (A * B) * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * w271546 p dep K ω x * (B * w271546 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact w398150 le_rfl (w062064 x y) h1

theorem w200781 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep} (hP : P ∈ M * w271546 p dep K ω x) (h : x ≤ y) :
    P ∈ M * w271546 p dep K ω y :=
  w398150 le_rfl (w579604 h) hP

theorem w665658 (M : Submodule K (v129527 K dep)) {P : v129527 K dep} (hP : P ∈ M) : P ∈ M * w271546 p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (w860551 (p := p) (ω := ω))

theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _)) (ih fun i w368838 => h i (Finset.mem_insert_of_mem w368838))

end gen

section w917188
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w999174 {α : Type} [DecidableEq α] (M : Submodule K (v129527 K dep)) (A : α → Submodule K (v129527 K dep))
    (y : α → v129527 K dep) {a b c e β : ℝ} (w195375 : e + a ≤ β) (w117257 : b ≤ β) (w877520 : c ≤ β)
    (hA : ∀ i, A i ≤ w271546 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * w271546 p dep K ω a ⊔ M * w271546 p dep K ω b) (hc : ∀ i, y i ∈ w271546 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ w271546 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * w271546 p dep K ω (S.card * a) ⊔ M * w271546 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact w860551
    · have h1 : (1 : v129527 K dep) ∈ (1 : Submodule K (v129527 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (w860551 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨w615803, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => w282860 (w294710 (hA j hx) (w615803 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v w573381 => w294710 (w615803 hu) w573381) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + y j * w838305 := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact w200781 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w200781 _ (w622983 M hy2 w442253) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
    · exact w200781 _ (w120390 M (hc j) hx2) (by push_cast; nlinarith)

theorem w741668 (U : Fin 2 → v129527 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem w198534 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem w206469 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → v129527 K dep) (hU : ∀ i, U i ∈ w271546 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ w271546 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [w741668]
  refine Submodule.smul_mem _ _ (w282860 (w294710 (w539713 (hU 0) _) (w539713 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast w198534 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem w615887 (M : Submodule K (v129527 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : v129527 K dep}
    (hu : u ∈ w271546 p dep K ω e) (hu' : u' ∈ w271546 p dep K ω e) (hd : u - u' ∈ M * w271546 p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * w271546 p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ w271546 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i w368838 => w282860 (w294710 (w539713 hu i) (w539713 hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 w368838
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using w622983 M hd hs

theorem w755583 (M : Submodule K (v129527 K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → v129527 K dep)
    (hU : ∀ i, U i ∈ w271546 p dep K ω e) (hU' : ∀ i, U' i ∈ w271546 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * w271546 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * w271546 p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [w741668, w741668, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast w198534 hh hs
  refine add_mem (w200781 M (w622983 M (w615887 M he (hU 0) (hU' 0) (hd 0) _) (w539713 (hU 1) _)) ?_)
    (w200781 M (w120390 M (w539713 (hU' 0) _) (w615887 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end w917188

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w811878 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : w199037 p dep K f ∈ w271546 p dep K 1 δ :=
  w270500.w123060 (w952297 h0 hf)

theorem w359670 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem v691712 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem w069757 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : w300491 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (w199037 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (w317477 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [w317477, WittVector.coeff_mk]
  rw [w199037, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem w694853 {r m : ℕ} (l : v574918 r) : w199037 p (w049505 r m) K (X l) = (w317477 p (w049505 r m) K l).coeff 0 ^ p ^ m := by
  rw [w199037, aeval_X]
  show (w317477 p (w049505 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def w248260 (r : ℕ) : Fin 2 → MvPolynomial (v574918 r) K := ![X v574918.a, X v574918.c - X v574918.a]
variable (K) in
def w688738 (r : ℕ) : Fin 2 → MvPolynomial (v574918 r) K := ![X v574918.v599770 ^ r * X v574918.v604374, X v574918.v641011 ^ r * X v574918.w277002]

theorem w327590 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (w158898 2 (m + 1)) (w472556 p K r m) (w199037 p (w158898 2 (m + 1)) K h) = w199037 p (w049505 r m) K (aeval (w688738 K r) h) := by
  have key : (ev K (w158898 2 (m + 1)) (w472556 p K r m)).comp (w199037 p (w158898 2 (m + 1)) K) =
      (w199037 p (w049505 r m) K).comp (aeval (w688738 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, w069757]
    fin_cases i
    · simp only [w472556, w688738, Fin.zero_eta, Matrix.cons_val_zero]
      rw [v691712, map_mul, map_pow, ← v691712, ← v691712, map_mul, map_pow, w694853, w694853]
      ring
    · simp only [w472556, w688738, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [v691712, map_mul, map_pow, ← v691712, ← v691712, map_mul, map_pow, w694853, w694853]
      ring
  exact DFunLike.congr_fun key h

theorem w566739 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (v574918 r) K) = w248260 K r 0 - w688738 K r 0 := by
  simp [rel, w248260, w688738]

theorem w443630 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (v574918 r) K) = w248260 K r 1 - w688738 K r 1 := by
  simp [rel, w248260, w688738]
  ring

theorem w633298 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    w368838 K d r h i = rename (fun y => (y, i)) (aeval (w248260 K r) h) := by
  rw [w359670, w368838]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [w248260]

theorem w533024 {r : ℕ} (j : Fin 2) : (w248260 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem w950046 {r : ℕ} (j : Fin 2) : (w688738 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem w745605 {r m : ℕ} (j : Fin 2) : w199037 p (w049505 r m) K (w248260 K r j) ∈ w271546 p (w049505 r m) K 1 1 := by
  simpa using w811878 (p := p) (dep := w049505 r m) (fun _ => Nat.le_add_left 1 m) (w533024 (K := K) (r := r) j)

theorem w886605 {r m : ℕ} (j : Fin 2) : w199037 p (w049505 r m) K (w688738 K r j) ∈ w271546 p (w049505 r m) K 1 ((r : ℝ) + 1) := by
  simpa using w811878 (p := p) (dep := w049505 r m) (fun _ => Nat.le_add_left 1 m) (w950046 (K := K) (r := r) j)

end copy

section w091031
variable {p : ℕ} [Fact p.Prime]

theorem w197488 (hR : w633485) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (w357961.w080701.w702044 p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    w199037 p (w049505 r m) _ (aeval (w248260 _ r) h) - w199037 p (w049505 r m) _ (aeval (w688738 _ r) h) ∈
      w635708 p (w357961.w080701.w702044 p) r m k * w271546 p (w049505 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [w359670, w359670]
  refine w755583 _ (by positivity) _ _ (fun i => w282860 (w745605 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => w886605 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show w248260 (w357961.w080701.w702044 p) r ((fun i => i) ⟨0, by omega⟩) - w688738 _ r ((fun i => i) ⟨0, by omega⟩) =
      w248260 _ r 0 - w688738 _ r 0 from rfl, ← w566739]
    exact w665658 _ (hR p r m k 2 hk)
  · rw [show w248260 (w357961.w080701.w702044 p) r ((fun i => i) ⟨1, by omega⟩) - w688738 _ r ((fun i => i) ⟨1, by omega⟩) =
      w248260 _ r 1 - w688738 _ r 1 from rfl, ← w443630, map_add]
    exact w665658 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end w091031

section w762476
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w762476 {Q : v129527 K (w049505 r m)} (ω : v574918 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v604374}) A) (h2 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.w277002}) A)
    (h3 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v599770}) B) (h4 : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v641011}) B)
    (h5 : Q ∈ w271546 p (w049505 r m) K (w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ)) 0) :
    Q ∈ w271546 p (w049505 r m) K ω (ω v574918.v604374 * A + ω v574918.w277002 * A + ω v574918.v599770 * B + ω v574918.v641011 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω v574918.v604374 * w502878 {v574918.v604374} x + ω v574918.w277002 * w502878 {v574918.w277002} x + ω v574918.v599770 * w502878 {v574918.v599770} x +
      ω v574918.v641011 * w502878 {v574918.v641011} x + (∑ y, ω y) * w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω v574918.v604374) (w270500.w014659 {v574918.v604374} x)
    have w570428 := mul_nonneg (hω v574918.w277002) (w270500.w014659 {v574918.w277002} x)
    have w074350 := mul_nonneg (hω v574918.v599770) (w270500.w014659 {v574918.v599770} x)
    have w809400 := mul_nonneg (hω v574918.v641011) (w270500.w014659 {v574918.v641011} x)
    have w888237 := mul_nonneg hS (w270500.w014659 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x)
    by_cases hx : x ∈ ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011} : Finset (v574918 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : w502878 {v574918.v604374} (v574918.v604374 : v574918 r) = 1 := by simp [w502878]
        rw [this] at n1 ⊢; linarith
      · have : w502878 {v574918.w277002} (v574918.w277002 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w570428 ⊢; linarith
      · have : w502878 {v574918.v599770} (v574918.v599770 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w074350 ⊢; linarith
      · have : w502878 {v574918.v641011} (v574918.v641011 : v574918 r) = 1 := by simp [w502878]
        rw [this] at w809400 ⊢; linarith
    · have : w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x = 1 := by
        show (if x ∈ ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ : Finset (v574918 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at w888237 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine w606670.2 fun a ha => ?_
  have e : v957260 p (fun x => ω v574918.v604374 * w502878 {v574918.v604374} x + ω v574918.w277002 * w502878 {v574918.w277002} x + ω v574918.v599770 * w502878 {v574918.v599770} x +
      ω v574918.v641011 * w502878 {v574918.v641011} x + (∑ y, ω y) * w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ) x) a =
      ω v574918.v604374 * v957260 p (w502878 {v574918.v604374}) a + ω v574918.w277002 * v957260 p (w502878 {v574918.w277002}) a + ω v574918.v599770 * v957260 p (w502878 {v574918.v599770}) a +
      ω v574918.v641011 * v957260 p (w502878 {v574918.v641011}) a + (∑ y, ω y) * v957260 p (w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ)) a := by
    simp only [w412098, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w456038 := mul_le_mul_of_nonneg_left (w606670.1 h1 a ha) (hω v574918.v604374)
  have w475049 := mul_le_mul_of_nonneg_left (w606670.1 h2 a ha) (hω v574918.w277002)
  have w303567 := mul_le_mul_of_nonneg_left (w606670.1 h3 a ha) (hω v574918.v599770)
  have w824431 := mul_le_mul_of_nonneg_left (w606670.1 h4 a ha) (hω v574918.v641011)
  have w353047 := mul_le_mul_of_nonneg_left (w606670.1 h5 a ha) hS
  have := w946431 (p := p) hle a
  rw [e] at this
  linarith

end w762476

theorem w324390 {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (w355979 m * (l + s)) + 2 * (w355979 m * (l + 2 * s * r)) ≤ w932453 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : w355979 m * (l + 2 * s * r) ≤ w355979 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (w355979 m * (l + s)) + 2 * (w355979 m * (l + 2 * s * r))
      ≤ 2 * (w355979 m * (l + s)) + 2 * (w355979 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (w355979 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (w355979 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = w932453 r s l m := by unfold w932453; ring

def w274057 (r s l m : ℕ) (τ : v574918 r → ℝ) : ℝ :=
  τ v574918.v604374 * ((w355979 m * (l + s) : ℕ) : ℝ) + τ v574918.w277002 * ((w355979 m * (l + s) : ℕ) : ℝ) +
    τ v574918.v599770 * ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ) + τ v574918.v641011 * ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ)

def w444281 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : v574918 r → ℝ) : Set (v129527 (w357961.w080701.w702044 p) (w049505 r m)) :=
  {Q | Q ∈ (Submodule.span (w357961.w080701.w702044 p) {w569591 p _ r m v574918.v034202 ^ (w355979 m * (l - (2 * s + 1)))} ⊔
      w635708 p (w357961.w080701.w702044 p) r m k) * w271546 p (w049505 r m) _ 1 (w932453 r s l m) ∧
    Q ∈ w271546 p (w049505 r m) _ 1 (w932453 r s l m) ∧ Q ∈ w271546 p (w049505 r m) _ τ (w274057 r s l m τ)}

section w556202
variable {p : ℕ} [Fact p.Prime]

theorem w958935 (r m : ℕ) (j : Fin 2) :
    w548559.w265716 (w100584 p (w049505 r m) (w357961.w080701.w702044 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (w472556 p (w357961.w080701.w702044 p) r m j) := by
  have hu : ∀ y : v574918 r, w548559.w265716 (w100584 p (w049505 r m) (w357961.w080701.w702044 p) (m + 1) Finset.univ) 1 m
      (w317477 p (w049505 r m) (w357961.w080701.w702044 p) y) := fun y =>
    (w278581 (n := m + 1) Finset.univ y m).v712382 (by simp)
  fin_cases j
  · exact (((hu v574918.v599770).pow r).mul (hu v574918.v604374)).v712382 (by push_cast; ring)
  · exact (((hu v574918.v641011).pow r).mul (hu v574918.w277002)).v712382 (by push_cast; ring)

theorem w341581 (w948087 : w286607) (w138854 : w877826) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : w932453 r s l m ≤ k) (τ : v574918 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : v129527 (w357961.w080701.w702044 p) (w158898 2 (m + 1))}
    (hx : x ∈ w693388 p (w357961.w080701.w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p _ r m) x ∈
      Submodule.span (w357961.w080701.w702044 p) (w444281 p r s l m k τ) *
        w271546 p (w049505 r m) _ 1 (2 * w191955 r s l m + ((r : ℝ) + 1) * δ) := by
  have w217862 : w693388 p (w357961.w080701.w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (w357961.w080701.w702044 p) (w444281 p r s l m k τ) *
        w271546 p (w049505 r m) _ 1 (2 * w191955 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨w300491, hE, w747348, w583709, w462446, w810668, w623347⟩ := w948087 p r s l m P hr hl hp hP
    have hK := w138854 p r s l m k P w300491 hr hl hp hk hP hE
    have w446516 := w762476 (p := p) 1 (fun _ => zero_le_one) w747348 w583709 w462446 w810668 w623347
    have w966832 := w324390 s l m hr
    have w462405 : w300491 ∈ w444281 p r s l m k τ := by
      refine ⟨hK, w282860 w446516 ?_, w762476 τ hτ w747348 w583709 w462446 w810668 w623347⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (w355979 m * (l + s)) + 2 * (w355979 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (w932453 r s l m : ℝ) := by
        exact_mod_cast w966832
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : v574918 r, w569591 p _ r m y ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 1 := fun y => by
      show w199037 p (w049505 r m) _ (X y) ∈ _
      simpa using w811878 (p := p) (dep := w049505 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (w357961.w080701.w702044 p) y)
    have hab : w569591 p _ r m v574918.v599770 * w569591 p _ r m v574918.v641011 ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (1 + 1) :=
      w294710 (hX v574918.v599770) (hX v574918.v641011)
    have w397073 := w270500.w435199 (p := p) (dep := w049505 r m) (K := w357961.w080701.w702044 p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := w472556 p _ r m) (w958935 r m) hA
    rw [show (w569591 p _ r m v574918.v599770 * w569591 p _ r m v574918.v641011) ^ w191955 r s l m * w300491 *
        ev (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p _ r m) A =
        w300491 * ((w569591 p _ r m v574918.v599770 * w569591 p _ r m v574918.v641011) ^ w191955 r s l m *
          ev (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span w462405) (w282860 (w294710 (w539713 hab _) w397073) ?_)
    push_cast; linarith
  exact w217862 hx

end w556202

section w427422
variable {p : ℕ} [Fact p.Prime]

theorem w392357 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem w444601 {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : w300491 p κ (v129527 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} {j : ℕ} {x : v129527 K fun _ : ι => n}
    (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k) (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U j) *
      w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) := by
  rw [w439130.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w930010 (w901222 : w867010) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 x).map (w126839 p _ d r m i).toLinearMap ≤
      w271546 p (w225893 d r m) (w357961.w080701.w702044 p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (w901222 p d r m k i).2.2 1 x Q hQ

theorem w171138 (w901222 : w867010) (d r m k : ℕ) (i : Fin d) (S : Set (v129527 (w357961.w080701.w702044 p) (w049505 r m)))
    (a b : ℝ) {x : v129527 (w357961.w080701.w702044 p) (w049505 r m)}
    (hx : x ∈ Submodule.span _ S * w271546 p (w049505 r m) _ 1 a ⊔ w635708 p (w357961.w080701.w702044 p) r m k * w271546 p (w049505 r m) _ 1 b) :
    w126839 p _ d r m i x ∈ Submodule.span _ ((w126839 p _ d r m i).toLinearMap '' S) * w271546 p (w225893 d r m) _ 1 a ⊔
      w402618 p (w357961.w080701.w702044 p) d r m k * w271546 p (w225893 d r m) _ 1 b := by
  obtain ⟨u, hu, v, w573381, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := w392357 (w126839 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact w398150 le_rfl (w930010 w901222 d r m k i a) this
  · exact w398150 (w901222 p d r m k i).1 (w930010 w901222 d r m k i b) (w392357 _ w573381)

theorem w021655 (w901222 : w867010) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : v129527 (w357961.w080701.w702044 p) (w049505 r m)}
    (hQ : Q ∈ (Submodule.span (w357961.w080701.w702044 p) {w569591 p _ r m v574918.v034202 ^ G} ⊔ w635708 p (w357961.w080701.w702044 p) r m k) *
      w271546 p (w049505 r m) _ 1 x) :
    w126839 p _ d r m i Q ∈ (Submodule.span (w357961.w080701.w702044 p) {w199037 p (w225893 d r m) _ (X (v574918.v034202, i)) ^ G} ⊔
      w402618 p (w357961.w080701.w702044 p) d r m k) * w271546 p (w225893 d r m) _ 1 x := by
  refine w398150 ?_ (w930010 w901222 d r m k i x) (w392357 (w126839 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (w901222 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, w569591, (w901222 p d r m k i).2.1, rename_X]

theorem w786542 (d r m : ℕ) (y : v574918 r × Fin d) :
    w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X y) ∈ w271546 p (w225893 d r m) (w357961.w080701.w702044 p) 1 1 := by
  simpa using w811878 (p := p) (dep := w225893 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (w357961.w080701.w702044 p) y)

theorem w060574 {d r s l m κ k : ℕ} (τ : v574918 r → ℝ)
    (hk : d * (w932453 r s l m + w355979 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → v129527 (w357961.w080701.w702044 p) (w225893 d r m))
    (hg : ∀ i, g i ∈ w271546 p (w225893 d r m) _ 1 (w932453 r s l m) ∧
      g i ∈ w271546 p (w225893 d r m) _ (fun x => τ x.1) (w274057 r s l m τ) ∧
      g i ∈ (Submodule.span _ {w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (v574918.v034202, i)) ^ (w355979 m * (l - (2 * s + 1)))} ⊔
        w402618 p _ d r m k) * w271546 p (w225893 d r m) _ 1 (w932453 r s l m)) :
    ∏ i, g i ∈ w749925 p (w357961.w080701.w702044 p) d r m k τ (w868153 d r s l m κ τ) (v387176 d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((w355979 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (w932453 r s l m : ℝ) := Nat.cast_nonneg _
  have w942730 : (d : ℝ) * ((w932453 r s l m : ℝ) + ((w355979 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (w357961.w080701.w702044 p)
      {w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (v574918.v034202, i)) ^ (w355979 m * (l - (2 * s + 1)))} ≤
      w271546 p (w225893 d r m) _ 1 ((w355979 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (w282860 (w539713 (w786542 d r m (v574918.v034202, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (w357961.w080701.w702044 p)
      {w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (v574918.v034202, i)) ^ (w355979 m * (l - (2 * s + 1)))} *
        w271546 p (w225893 d r m) _ 1 (w932453 r s l m) ⊔ w402618 p _ d r m k * w271546 p (w225893 d r m) _ 1 (w932453 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (w999174 (w402618 p _ d r m k) _ g (β := ((w355979 m * (l - (2 * s + 1)) : ℕ) : ℝ) + w932453 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (v574918.v034202, i)) ^ (w355979 m * (l - (2 * s + 1))) =
      (∏ i, w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (w031609 r 0, i))) ^ v387176 d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine w444601 (rr := w901910 p _ d r m) (τ := fun x => τ x.1) (γ := w868153 d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (w031609 r j, i))) ^ v387176 d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg w579870 hG]
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w868153, w274057]
    push_cast; ring
  · obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (w398150 ?_ (w579604 (by nlinarith [mul_nonneg w579870 hG])) hu)
      (w398150 (le_sup_right.trans le_sup_left) (w579604 (by linarith)) w573381)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end w427422

theorem w304413 {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (w932453 r s l m + 2 * w191955 r s l m + (r + 1) * δ) ≤ w500368 d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : w932453 r s l m = 36 * (r ^ 4 * (w355979 m * (l + s))) := by unfold w932453; ring
  have hg : w191955 r s l m ≤ r ^ 4 * (w355979 m * l) := by
    unfold w191955
    calc w355979 m * ((r - 1) * l - s * r) ≤ w355979 m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (w355979 m * l) := by ring
      _ ≤ r ^ 4 * (w355979 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (w355979 m * l) ≤ r ^ 4 * (w355979 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (w355979 m * (l + s)) ≤ r ^ 4 * (w355979 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have w633919 : κ + 1 ≤ w354531 d κ (d + 1) := by
    unfold w354531
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * w354531 d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) w633919)
  have e2 : w500368 d r s l m κ / 2 = d * (50 * (r ^ 4 * (w355979 m * (l + s + 1))) + 50 * r ^ 4 * w354531 d κ (d + 1)) := by
    unfold w500368
    rw [show 100 * d * r ^ 4 * (w355979 m * (l + s + 1) + w354531 d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (w355979 m * (l + s + 1))) + 50 * r ^ 4 * w354531 d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem w823101 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (w932453 r s l m + w355979 m * (l - (2 * s + 1))) ≤ w500368 d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : w932453 r s l m = 36 * (r ^ 4 * (w355979 m * (l + s))) := by unfold w932453; ring
  have h0 : w355979 m * (l - (2 * s + 1)) ≤ r ^ 4 * (w355979 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (w355979 m * (l + s)) ≤ r ^ 4 * (w355979 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : w500368 d r s l m κ = d * (100 * (r ^ 4 * (w355979 m * (l + s + 1))) + 100 * (r ^ 4 * w354531 d κ (d + 1))) := by
    unfold w500368; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end w276381

open w276381 in
theorem w079199 : w996287 := by
  intro w733795 hR w901222 w948087 w138854 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ w632393 τ hτ
  obtain ⟨w367731, -, w934453⟩ := w733795 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have w966832 : w932453 r s l m ≤ k := by omega
  have w578897 : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have w313712 : w199037 p (w049505 r m) _ (aeval (w248260 _ r) h) ∈
      Submodule.span _ (w444281 p r s l m k τ) * w271546 p (w049505 r m) _ 1 (2 * w191955 r s l m + ((r : ℝ) + 1) * δ) ⊔
        w635708 p _ r m k * w271546 p (w049505 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := w341581 w948087 w138854 hr hl hrp w966832 τ hτ δ w632393
    rw [w327590] at hE
    rw [← sub_add_cancel (w199037 p (w049505 r m) _ (aeval (w248260 _ r) h)) (w199037 p (w049505 r m) _ (aeval (w688738 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (w197488 hR r m k w578897 h δ htd)) (Submodule.mem_sup_left hE)
  have w717103 : w199037 p (w049505 r m) _ (aeval (w248260 _ r) h) ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (δ * 1) := by
    rw [w359670]; exact w206469 zero_le_one _ (fun j => w745605 j) h δ htd
  have hyi : ∀ i, w199037 p (w225893 d r m) _ (w368838 _ d r h i) =
      w126839 p _ d r m i (w199037 p (w049505 r m) _ (aeval (w248260 _ r) h)) := fun i => by
    rw [w633298]; exact ((w901222 p d r m k i).2.1 _).symm
  have w653367 : w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ 0) =
      ∏ i, w126839 p _ d r m i (w199037 p (w049505 r m) _ (aeval (w248260 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [w249105]
  rw [w653367]
  have hg0 : (0 : ℝ) ≤ w191955 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ w932453 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w197401 := mul_nonneg hr0 w522544
  have w908940 : ∀ i, Submodule.span (w357961.w080701.w702044 p) ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ) ≤
      w271546 p (w225893 d r m) _ 1 (w932453 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (w901222 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (w999174 (w402618 p _ d r m k) (fun i => Submodule.span _ ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ))
    (fun i => w126839 p _ d r m i (w199037 p (w049505 r m) _ (aeval (w248260 _ r) h)))
    (β := (w932453 r s l m : ℝ) + (2 * w191955 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) w908940
    (fun i => w171138 w901222 d r m k i _ _ _ w313712) (fun i => (w901222 p d r m k i).2.2 1 _ _ w717103) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (w304413 s l m κ δ hd hr hδ)
  push_cast at hb
  have w590955 : ∏ i, Submodule.span (w357961.w080701.w702044 p) ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ) ≤
      w749925 p (w357961.w080701.w702044 p) d r m k τ (w868153 d r s l m κ τ) (v387176 d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine w060574 τ ((w823101 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, w850544⟩ := hg (Finset.mem_univ i)
    rw [← w850544]
    exact ⟨(w901222 p d r m k i).2.2 1 _ Q hQ.2.1, (w901222 p d r m k i).2.2 τ _ Q hQ.2.2, w021655 w901222 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (w398150 (w590955.trans le_sup_left) (w579604 ?_) hu) (w398150 le_sup_right (w579604 ?_) w573381)
  · nlinarith [mul_nonneg w579870 hK0]
  · nlinarith

end w439130.A
