module
public import P.M46287
public import P.M81211

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w167634

section w225906
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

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

theorem w200781 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep} (hP : P ∈ M * w271546 p dep K ω x)
    (h : x ≤ y) : P ∈ M * w271546 p dep K ω y :=
  w398150 le_rfl (w579604 h) hP

theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => w282860 (w294710 (hA j hx) (w615803 hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v w573381 => w294710 (w615803 hu) w573381) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + y j * w838305 := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact w200781 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w200781 _ (w622983 M hy2 w442253)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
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
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [w741668]
  refine Submodule.smul_mem _ _ (w282860 (w294710 (w539713 (hU 0) _) (w539713 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast w198534 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end w225906

theorem w359670 {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem w392357 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section w427422
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w786542 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    w199037 p (fun _ : ι => m + 1) K (X y) ∈ w271546 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using w270500.w123060 (w952297 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def w444281 (r m k G : ℕ) (c γ : ℝ) (τ : w667447 r → ℝ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    Set (v129527 K (w049505 r m)) :=
  {Q | Q ∈ (Submodule.span K {w569591 p K r m w667447.lead ^ G} ⊔ w635708 p K r m k ρ) *
      w271546 p (w049505 r m) K 1 c ∧ Q ∈ w271546 p (w049505 r m) K 1 c ∧ Q ∈ w271546 p (w049505 r m) K τ γ}

theorem w118570 {r m k G g : ℕ} {c γ κ : ℝ} {τ : w667447 r → ℝ}
    {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)} {y β : v129527 K (w049505 r m)}
    (hβ : β ∈ w271546 p (w049505 r m) K 1 1) {n : ℕ} (w300491 A : Fin n → v129527 K (w049505 r m))
    (h1 : y - ∑ j, β ^ g * w300491 j * A j ∈ w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 c)
    (h2 : ∀ j, A j ∈ w271546 p (w049505 r m) K 1 κ ∧ w300491 j ∈ w444281 p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (w444281 p K r m k G c γ τ ρ) * w271546 p (w049505 r m) K 1 (g + κ) ⊔
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * w300491 j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * w300491 j * A j = w300491 j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (w282860 (w294710 (w539713 hβ g) (h2 j).1) (by simp))

theorem w365139 {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] f) ∈ w271546 p (w049505 r m) K 1 ((δ : ℝ) * 1) := by
  rw [w359670]
  refine w206469 zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact w786542 m w667447.w136368
  · exact w786542 m w667447.v198511

theorem w070115 (w901222 : w867010) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    w126839 p K d r m i (w569591 p K r m w667447.w136368 ^ A *
        w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (h i))) =
      w199037 p (w025609 d r m) K (w891719 K d r A h i) := by
  have e1 : w569591 p K r m w667447.w136368 ^ A * w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (h i)) =
      w199037 p (w049505 r m) K (X w667447.w136368 ^ A * aeval ![X w667447.w136368, X w667447.v198511] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (w901222 p K d r m 0 (fun _ _ => 0) i).2.1, w891719, w368838, map_mul, map_pow, rename_X,
    w359670]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end w427422

section w502347
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w490633 (w901222 : w867010) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (w271546 p (w049505 r m) K 1 x).map (w126839 p K d r m i).toLinearMap ≤ w271546 p (w025609 d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (w901222 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem w751413 (w901222 : w867010) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (i : Fin d) (S : Set (v129527 K (w049505 r m))) (a b : ℝ) {x : v129527 K (w049505 r m)}
    (hx : x ∈ Submodule.span K S * w271546 p (w049505 r m) K 1 a ⊔ w635708 p K r m k (ρ i) * w271546 p (w049505 r m) K 1 b) :
    w126839 p K d r m i x ∈ Submodule.span K ((w126839 p K d r m i).toLinearMap '' S) * w271546 p (w025609 d r m) K 1 a ⊔
      w402618 p K d r m k ρ * w271546 p (w025609 d r m) K 1 b := by
  obtain ⟨u, hu, v, w573381, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := w392357 (w126839 p K d r m i) hu
    rw [Submodule.map_span] at this
    exact w398150 le_rfl (w490633 w901222 d r m i a) this
  · exact w398150 (w901222 p K d r m k ρ i).1 (w490633 w901222 d r m i b) (w392357 _ w573381)

theorem w287586 (w901222 : w867010) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : v129527 K (w049505 r m)}
    (hQ : Q ∈ (Submodule.span K {w569591 p K r m w667447.lead ^ G} ⊔ w635708 p K r m k (ρ i)) *
      w271546 p (w049505 r m) K 1 x) :
    w126839 p K d r m i Q ∈ (Submodule.span K {w199037 p (w025609 d r m) K (X (w667447.lead, i)) ^ G} ⊔
      w402618 p K d r m k ρ) * w271546 p (w025609 d r m) K 1 x := by
  refine w398150 ?_ (w490633 w901222 d r m i x) (w392357 (w126839 p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (w901222 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, w569591, (w901222 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem w444601 {ι κ φ : Type} {n k : ℕ} {rr : w300491 p κ (v129527 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} {j : ℕ} {x : v129527 K fun _ : ι => n}
    (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k) (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U j) *
      w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) := by
  rw [w439130.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w622567 {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (τ : w667447 r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → v129527 K (w025609 d r m))
    (hg : ∀ i, g i ∈ w271546 p (w025609 d r m) K 1 c ∧ g i ∈ w271546 p (w025609 d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {w199037 p (w025609 d r m) K (X (w667447.lead, i)) ^ E 0} ⊔ w402618 p K d r m k ρ) *
        w271546 p (w025609 d r m) K 1 c) :
    ∏ i, g i ∈ w839517 p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {w199037 p (w025609 d r m) K (X (w667447.lead, i)) ^ E 0} ≤
      w271546 p (w025609 d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (w282860 (w539713 (w786542 m (w667447.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {w199037 p (w025609 d r m) K (X (w667447.lead, i)) ^ E 0} *
        w271546 p (w025609 d r m) K 1 c ⊔ w402618 p K d r m k ρ * w271546 p (w025609 d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (w999174 (w402618 p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, w199037 p (w025609 d r m) K (X (w667447.lead, i)) ^ E 0 =
      (∏ i, w199037 p (w025609 d r m) K (X (v485645 r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine w444601 (j := 0) ?_ ?_ fun f => ?_
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg w579870 hG]
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (w398150 ?_ (w579604 (by nlinarith [mul_nonneg w579870 hG])) hu)
      (w398150 (le_sup_right.trans le_sup_left) (w579604 (by linarith)) w573381)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end w502347

theorem w562369 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * w336478 1 q r s l m κ ≤ w336478 d q r s l m κ ∧
    2 * w153624 q r s l m κ + w507319 r s l m + κ + w701306 q s l m ≤ w336478 1 q r s l m κ / 2 ∧
    w798814 s l m + 2 * w153624 q r s l m κ ≤ w336478 1 q r s l m κ := by
  have hB : w318563 1 q s l m κ (1 + 1) ≤ w318563 d q s l m κ (d + 1) := by
    simp only [w318563]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ w318563 1 q s l m κ (1 + 1) := by
    simp only [w318563, w649541]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : w798814 s l m ≤ w701306 q s l m := by
    unfold w701306 w182598; exact Nat.le_mul_of_pos_left _ (by positivity)
  have w528517 : w507319 r s l m ≤ r * w839360 s l m := by
    have h1 : w507319 r s l m ≤ r * (w355979 m * l) := by
      unfold w507319
      calc w355979 m * ((r - 1) * l - (s + 1) * r) ≤ w355979 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (w355979 m * l) := by ring
    have h2 : w355979 m * l ≤ w839360 s l m := by
      unfold w839360 v258190
      have e : 2 * w355979 m * (l + s) = w355979 m * l + (w355979 m * l + 2 * w355979 m * s) := by ring
      calc w355979 m * l ≤ 2 * w355979 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * w355979 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) with hX₁
  have w807921 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have w523364 : w507319 r s l m ≤ r ^ 4 * X₁ := w528517.trans (Nat.mul_le_mul w807921 (by omega))
  have w940141 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have w158248 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : w336478 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [w336478, hX₁]; ring
  have hSd : w336478 d q r s l m κ = 100 * d * q * r ^ 4 *
      (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold w153624; rw [hS1]; omega
  · unfold w153624; rw [hS1]; omega

end w167634

open w167634 in
theorem w441499 : w167634 := by
  intro _ _ _ _ _ _ _ _ w313416 w668883 w705414 w593669 w395051 w901222 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, w578794⟩ := w562369 (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have w578897 : w336478 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.v064536 r (w182598 q m)
  set c : ℝ := 2 * (w153624 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta
  let y : Fin d → v129527 (w080701.w702044 p) (w049505 r m) := fun i => w569591 p _ r m w667447.w136368 ^ w701306 q s l m *
    w199037 p (w049505 r m) _ (aeval ![X w667447.w136368, X w667447.v198511] (h i))
  let S : Fin d → Set (v129527 (w080701.w702044 p) (w049505 r m)) := fun i =>
    w444281 p (w080701.w702044 p) r m k (w798814 s l m) c γ₀ τ (ρ i)
  have w313712 : ∀ i, y i ∈ Submodule.span _ (S i) * w271546 p (w049505 r m) _ 1 (w507319 r s l m + (κ : ℝ)) ⊔
      w635708 p _ r m k (ρ i) * w271546 p (w049505 r m) _ 1 c := by
    intro i
    obtain ⟨n, w300491, A, h1, h2⟩ := w313416 w668883 w705414 w593669 w395051 q s l m κ r k hq hr hl w578897 p (w080701.w702044 p) (L.lead i)
      (L.root i) (L.w417306 i 0) (L.w417306 i 1) (L.w417306 i 2) (L.w952275 i) (L.w618876 i)
      (L.w528475 i 0) (L.w528475 i 1) (L.w528475 i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact w118570 (w786542 m w667447.beta) w300491 A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have w795580 : ∀ i, y i ∈ w271546 p (w049505 r m) (w080701.w702044 p) 1 (w701306 q s l m + (κ : ℝ)) := by
    intro i
    refine w282860 (w294710 (w539713 (w786542 m w667447.w136368) _)
      (w365139 (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have w313408 : ∀ i, w126839 p _ d r m i (y i) ∈
      Submodule.span _ ((w126839 p _ d r m i).toLinearMap '' S i) *
        w271546 p (w025609 d r m) _ 1 (w507319 r s l m + (κ : ℝ)) ⊔
      w402618 p _ d r m k ρ * w271546 p (w025609 d r m) _ 1 c := fun i =>
    w751413 w901222 d r m k ρ i (S i) _ _ (w313712 i)
  have hF : w199037 p (w025609 d r m) _ (w249105 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ 0) =
      ∏ i, w126839 p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => w070115 w901222 d r m (w701306 q s l m) h i, ← map_prod]
    congr 1
    simp [w249105]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ w507319 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ w701306 q s l m := Nat.cast_nonneg _
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w908940 : ∀ i, Submodule.span (w080701.w702044 p) ((w126839 p _ d r m i).toLinearMap '' S i) ≤
      w271546 p (w025609 d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (w901222 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (w999174 (w402618 p _ d r m k ρ)
    (fun i => Submodule.span (w080701.w702044 p) ((w126839 p _ d r m i).toLinearMap '' S i))
    (fun i => w126839 p _ d r m i (y i)) (β := c + w507319 r s l m + κ + w701306 q s l m)
    (by linarith) (by linarith) (by linarith) w908940 w313408
    (fun i => (w901222 p _ d r m k ρ i).2.2 1 _ _ (w795580 i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have w590955 : ∏ i, Submodule.span (w080701.w702044 p) ((w126839 p _ d r m i).toLinearMap '' S i) ≤
      w839517 p (w080701.w702044 p) d r m k ρ τ (w911179 d q r s l m κ τ) (w318563 d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (w798814 s l m + 2 * w153624 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d w578794).trans (hS.trans hk)
    refine w622567 ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((w798814 s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, w850544⟩ := hg (Finset.mem_univ i)
      rw [← w850544]
      exact ⟨(w901222 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (w901222 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        w287586 w901222 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * w153624 q r s l m κ + w507319 r s l m + κ + w701306 q s l m) ≤ w336478 d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + w507319 r s l m + κ + w701306 q s l m) ≤ ((w336478 d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (w398150 (w590955.trans le_sup_left) (w579604 ?_) hu)
    (w398150 le_sup_right (w579604 hR) w573381)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) w579870) hR

end w439130.w000119.w851393
