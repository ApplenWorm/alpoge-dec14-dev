import P.M58505
import P.M43866
import P.M62174
import P.M07949

namespace w595962

open w242173.K w974679 w313156 MvPolynomial NumberField Height Module Function Set

def v929803 (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def w427422 (k g N : ℕ) : ℕ := (v929803 k g N + 1) * k + 2

def size (k g N : ℕ) : ℕ := v929803 k g N + w427422 k g N * N ^ (2 * g) + w427422 k g N + k + 1

def v838020 (e : ℕ → ℕ) (k g N : ℕ) : ℕ := bound e (size k g N) + w427422 k g N * N ^ (2 * g) * k + k

theorem w002451 (g N : ℕ) : Fintype.card (w529675 (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

theorem w117429 (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : w011285 β Q) : w011285 β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

theorem w024466 [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : w011285 β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) : eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(w117429 i h).w570516 hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem v760179.w712243 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : v760179 i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) : eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact w024466 i (w975325.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : w644027 g M L}
  {f : Option (Fin g) → w529675 (Fin g) N} {ρ : w529675 (Fin g) N → (Fin d → Option (Option (Fin g))) → L}

theorem w278816.v220501 (h : w278816) {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : w421579 Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J → MvPolynomial (Fin r × w529675 (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, w011285 Prod.fst (H j) ∧
      ∃ a : Fin r → V (Fin g), eval (fun v => v779970 N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => v779970 N Ω (v422919 M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) w976298 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs) (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def w193388 : Set (w529675 (Fin g) N → L) :=
  {x | ∃ l, v760179 z.i x (v779970 N z.Ω (v422919 M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (w399135 f b (ρ b))) ≠ 0}

theorem w015483 (hT : w028547) (hD : w278816) (hN : Even N) (hM : M ≠ 0) {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (v779970 N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (v779970 N z.Ω a) (pderiv b (map z.i (w399135 f b (ρ b)))) ≠ 0) :
    w974679.v527894 r a f (w193388 z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (w399135 f b (ρ b))).IsHomogeneous (d - 1) := (w534223 b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × w529675 (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (w399135 f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.v220501 z.w499241 hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × w529675 (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (w399135 f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans ha
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, w002451, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ := (w117429 z.i hb).w060488 (p := fun a => v779970 N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(w117429 z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(w975325.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' := Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).w712243 (hom b)).2 ?_⟩, fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (w024466 z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem w229962 (hK : w628571) (hI : v924004 g N) (hH : w355689 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (v779970 N z.Ω a) (map z.i (w399135 f b (ρ b))) = 0)
    {x : w529675 (Fin g) N → L} (hx : x ∈ w193388 z f ρ) :
    v114827 f (fun b => w399135 f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, v359387 f (fun b => w399135 f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (w349835 v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) : eval x (w399135 f b (ρ b)) = 0 ∧ eval x (pderiv b (w399135 f b (ρ b))) ≠ 0 :=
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
    w202749 g M fun d => bound e (size (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have w512847 : Fintype.card (w529675 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ v929803 k g N := by
    rw [Fintype.card_prod, w002451, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := w291410 (n := size k g N) (r := w427422 k g N) (R := w960936 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [w002451, size]; omega) (by rw [size]; omega)
    (fun b _ => w151438 (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [w769981]
      exact w229962 hK hI hH (fun b hb => by rw [v639402]; exact (hρ b hb).1) hx)
    (w015483 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (w427422 k g N * N ^ (2 * g)) hk
      rw [v838020]
      omega) hf fun b hb => by rw [v639402]; exact (hρ b hb).2)
  have hr : (w427422 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (w162517 e _))
  have hc : (w427422 k g N : ℝ) = (v929803 k g N + 1) * k + 2 := by rw [w427422]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 w512847) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (w427422 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem w497613 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => w427422 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => size (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => v929803 (k p.1 p.2) p.1 p.2 := by
    unfold v929803
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => w427422 (k p.1 p.2) p.1 p.2 :=
    w823596.w686899.add (w823596.w686899.mul (w823596.w686899.add h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, w823596.w686899.add (w823596.w686899.add (w823596.w686899.add (w823596.w686899.add h₁ (w823596.w686899.mul h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem w691511 : v633830 := by
  intro e k
  refine ⟨fun g N => (v838020 e (k g N) g N).factorial - 1, fun g N => bound e (size (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := w497613 hk
    have h₃ := (w931091 he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => v838020 e (k p.1 p.2) p.1 p.2 :=
      w823596.w686899.add (w823596.w686899.add h₃ (w823596.w686899.mul (w823596.w686899.mul h₁ (by fun_prop)) hk)) hk
    exact ⟨w823596.w686899.v121055 (w823596.w686899.v038148 h₄) (.const 1), h₃⟩
  · exact w369916 hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end w595962
