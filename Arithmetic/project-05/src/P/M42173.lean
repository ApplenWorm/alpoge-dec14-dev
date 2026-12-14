import P.M41383
import P.M31616

namespace w974679

open MvPolynomial NumberField Height Module Function Set

variable {ι B K : Type} [DecidableEq B] [Field K] {r : ℕ}

private theorem w459253 (β : ι → B) (d : ι →₀ ℕ) (b : B) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d b = ∑ l ∈ d.support,
      if b = β l then d l else 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w913806 {H : MvPolynomial (Fin r × ι) K} {k : Fin r → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single l.1 1) k) (x : Fin r → ι → K) (j : Fin r) :
    (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K).IsHomogeneous (k j) := by
  rw [H.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, ← h (mem_support_iff.1 hd), w459253, algebraMap_eq, Finsupp.prod]
  refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun v _ => ?_) _
  split_ifs
  · exact isHomogeneous_X_pow _ _
  · rw [← map_pow]
    exact isHomogeneous_C _ _

private theorem w984678 (H : MvPolynomial (Fin r × ι) K) (x : Fin r → ι → K) (j : Fin r) (y : ι →
    K) :
    eval y (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι
      K) =
      eval (fun v => update x j y v.1 v.2) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    congr 1
    split_ifs with w573381
    · subst w573381
      simp
    · simp [update_of_ne (Ne.symm w573381)]

theorem w011285.w570516 [Fintype B] {β : ι → B} {H : MvPolynomial ι K} (h : w011285 β H)
    {κ : B → K}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → K) : eval (fun l => κ (β l) * x l) H = 0 ↔ eval x H = 0 := by
  obtain ⟨k, hk⟩ := h
  have key : eval (fun l => κ (β l) * x l) H = (∏ b, κ b ^ k b) * eval x H := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∏ b, κ b ^ k b = ∏ l ∈ d.support, κ (β l) ^ d l := by
      rw [← hk (mem_support_iff.1 hd)]
      simp only [w459253, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [pow_ite]
    simp only [mul_pow, Finset.prod_mul_distrib, h1]
    ring
  rw [key, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))]

theorem w011285.w234218 {S T : Set (ι → K)} {k : ℕ}
    (hST : ∀ (Q : MvPolynomial ι K) (n : ℕ), n ≤ k → Q.IsHomogeneous n → (∀ x ∈ S, eval x Q = 0) →
      ∀ x ∈ T, eval x Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : w011285 Prod.fst H) (hk : H.totalDegree ≤ k)
    (hS : ∀ x : Fin r → ι → K, (∀ j, x j ∈ S) → eval (fun v => x v.1 v.2) H = 0)
    (x : Fin r → ι → K) (hx : ∀ j, x j ∈ T) : eval (fun v => x v.1 v.2) H = 0 := by
  obtain ⟨m, hm⟩ := h
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hle : ∀ j, m j ≤ k := fun j => by
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero h0
    rw [← hm hd, w459253]
    refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hd)).trans hk)
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs <;> simp
  have key : ∀ (s : Finset (Fin r)) (x : Fin r → ι → K), (∀ j ∈ s, x j ∈ T) → (∀ j ∉ s, x j ∈ S) →
      eval (fun v => x v.1 v.2) H = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h2 => hS x fun j => h2 j (Finset.notMem_empty j)
    | insert j s hj ih =>
      intro x h1 h2
      have := hST _ _ (hle j) (w913806 hm x j) (fun y hy =>
        ?_) (x j) (h1 j (Finset.mem_insert_self j s))
      · rwa [w984678, update_eq_self] at this
      · rw [w984678]
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · rw [update_of_ne (by rintro rfl; exact hj hi)]
          exact h1 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rwa [update_self]
          · rw [update_of_ne hij]
            exact h2 i (by simp [hij, hi])
  exact key Finset.univ x (fun j _ => hx j) fun j hj => absurd (Finset.mem_univ j) hj

theorem w011285.w060488 [Infinite K] {A : Type} {p : A → ι → K}
    (hp : ∀ (Q : MvPolynomial ι K) (n : ℕ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : w011285 Prod.fst H) (h0 : H ≠ 0) :
    ∃ a : Fin r → A, eval (fun v => p (a v.1) v.2) H ≠ 0 := by
  by_contra w713276
  push Not at w713276
  refine h0 (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine h.w234218 (S := range p) (T := univ) (fun Q n _ hQ hz z _ =>
    ?_) le_rfl (fun x hx => ?_)
    (fun j l => y (j, l)) fun _ => mem_univ _
  · rw [hp Q n hQ fun a => hz _ (mem_range_self a), map_zero]
  · choose a ha using hx
    simpa only [ha] using w713276 a

end w974679

section

open w403962.v050459 w403962.w732699
namespace w595962

open w974679 w313156 MvPolynomial NumberField Height Module Function Set

theorem w002451 (g N : ℕ) : Fintype.card (v892385 (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

private theorem w117429 (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : w011285 β Q) :
    w011285 β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

private theorem w024466 [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L}
    (h : w011285 β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) :
      eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(w117429 i h).w570516 hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem v760179.w712243 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : v760179 i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) :
      eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact w024466 i (w975325.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : w644027 g M L}
  {f : Option (Fin g) → v892385 (Fin g) N} {ρ : v892385 (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L}

theorem w278816.v220501 (h : w278816) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (w976298 : w021954 Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J →
      MvPolynomial (Fin r × v892385 (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, w011285 Prod.fst (H j) ∧
      ∃ a : Fin r → w340506 (Fin g), eval (fun v => v779970 N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => v779970 N Ω (v422919 M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) w976298 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs)
      (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def w193388 : Set (v892385 (Fin g) N → L) :=
  {x | ∃ l, v760179 z.i x (v779970 N z.Ω (v422919 M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (w399135 f b (ρ b))) ≠ 0}

theorem w015483 (hT : w028547) (hD : w278816) (hN : Even N) (hM : M ≠ 0)
    {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (v779970 N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (v779970 N z.Ω a) (pderiv b (map z.i (w399135 f b (ρ b)))) ≠ 0) :
    w974679.v527894 r a f (w193388 z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (w399135 f b (ρ b))).IsHomogeneous (d - 1) :=
    (w534223 b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × v892385 (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (w399135 f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.v220501 z.w499241 hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × v892385 (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (w399135 f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans
          ha
      exact (Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_prod, w002451, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ :=
          (w117429 z.i hb).w060488 (p := fun a => v779970 N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(w117429 z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(w975325.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' :=
          Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).w712243 (hom b)).2 ?_⟩,
    fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (w024466 z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem w229962 (hK : w628571) (hI : v924004 g N) (hH : w355689 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (v779970 N z.Ω a) (map z.i (w399135 f b (ρ b))) = 0)
    {x : v892385 (Fin g) N → L} (hx : x ∈ w193388 z f ρ) :
    v114827 f (fun b => w399135 f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, v359387 f (fun b => w399135 f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (w349835 v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) :
    eval x (w399135 f b (ρ b)) = 0 ∧ eval x (pderiv b (w399135 f b (ρ b))) ≠ 0 :=
    ⟨(hl.w712243 (w534223 b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨w112724 h, hh, fun v w573381 => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := w248517 z.i hκ h w573381 (v761929 N z.Ω (v422919 M l)) fun b hb j => by
    rw [← e, ← v639402]
    exact hK g N d z.Ω _ z.w499241 ((w534223 b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.w499241 (v422919 M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem w369916 {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : w299671 e C) (hK : w628571)
    (hT : w028547) (hD : w278816) (hE : w161533 k) (h2 : Even N) (hI : v924004 g N)
    (hM : M ≠ 0) (hd : N * (v838020 e (k g N) g N).factorial ∣ M) (hH : w355689 g N M c) :
    w202749 g M fun d => bound e (w815969 (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (w815969 (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have w512847 : Fintype.card (v892385 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ v929803 k g
    N := by
    rw [Fintype.card_prod, w002451, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := w291410 (n := w815969 k g N) (r := w427422 k g N) (R := w960936 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [w002451, w815969]; omega) (by
      rw [w815969]; omega)
    (fun b _ => w151438 (by rw [w815969]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [w769981]
      exact w229962 hK hI hH (fun b hb => by rw [v639402]; exact (hρ b hb).1) hx)
    (w015483 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (w427422 k g N * N ^ (2 * g)) hk
      rw [v838020]
      omega) hf fun b hb => by rw [v639402]; exact (hρ b hb).2)
  have hr : (w427422 k g N : ℝ) ≤ bound e (w815969 k g N) :=
    Nat.cast_le.2 (le_trans (by rw [w815969]; omega) (w162517 e _))
  have hc : (w427422 k g N : ℝ) = (v929803 k g N + 1) * k + 2 := by rw [w427422]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 w512847) 1) hz (logHeight_nonneg _) (by
    positivity)
  have h4 : (w427422 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (w815969 k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem w497613 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => w427422 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => w815969 (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => v929803 (k p.1 p.2) p.1 p.2 := by
    unfold v929803
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => w427422 (k p.1 p.2) p.1 p.2 :=
    w470174.w760388 (w470174.w912365
      (w470174.w760388 h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, w470174.w760388 (w470174.w760388
    (w470174.w760388 (w470174.w760388 h₁
    (w470174.w912365 h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem w691511 : v633830 := by
  intro e k
  refine ⟨fun g N => (v838020 e (k g N) g N).factorial - 1, fun g N =>
    bound e (w815969 (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := w497613 hk
    have h₃ := (w931091 he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => v838020 e (k p.1 p.2) p.1 p.2 :=
      w470174.w760388 (w470174.w760388 h₃
        (w470174.w912365 (w470174.w912365 h₁ (by
          fun_prop)) hk)) hk
    exact ⟨w470174.w208534 (w470174.w910520 h₄) (.const 1), h₃⟩
  · exact w369916 hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end w595962

end
