import P.M12411
import P.M51227

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

private theorem w689413 (h : (Ω.map im).PosDef) (b : w340506 (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (w356441 b l)).prod * (w244397 (2 * (w356441 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := w531305 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := w570533 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖w356441 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖w244397 (2 * (w356441 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, w647813, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem w543953 (z : Fin g → ℂ) (b : v892385 (Fin g) M) :
    w304546 M Ω z b =
    w855666 b * ∑' l, w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ z)) * term Ω
      (w680086 b) l := by
  rw [w304546, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = w356441 (w680086 b) l := by
    funext j; simp [w356441, w680086]
  have e' : 2 * (w356441 (w680086 b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = w903786 (w680086 b).1 ⬝ᵥ w903786
      (w680086 b).2 +
      2 * (w356441 (w680086 b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (w680086 b).1 i) ⬝ᵥ w903786 (w680086 b).2 := by
    simp only [dotProduct, w356441, w903786, w680086, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [w855666, term, ← w928827, ← w928827, w244397]
  congr 1
  linear_combination Real.pi * I * e'

private theorem w401486 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : v892385 (Fin g) M) : HasDerivAt (fun s : ℂ => w304546 M (Ω + s • D) (z + s • w) b)
      (w855666 b * (Real.pi * I * ∑' l,
        (w356441 (w680086 b) l ⬝ᵥ D *ᵥ w356441 (w680086 b) l + 2 *
        (w356441 (w680086 b) l ⬝ᵥ w)) *
        (w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ z)) * term Ω (w680086 b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := w689413 h (w680086 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (w680086 b) l =
      w244397 (s * (w356441 (w680086 b) l ⬝ᵥ D *ᵥ w356441 (w680086 b) l + 2 *
        (w356441 (w680086 b) l ⬝ᵥ w))) *
        (w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ z)) * term Ω
          (w680086 b) l) := by
    simp only [term, ← w928827, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [w543953, e]
  refine (w405761 (lt_min one_pos (div_pos hε h0))
    (w685938.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem w997418 (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : v892385 (Fin g) M) (e : Bool)
    (p : w574215 g) :
      deriv (fun s : ℂ => w304546 M (Ω + s • w629181 p) z b) 0 / (2 * Real.pi * I) =
      w855666 b * w393588 e Ω z (w680086 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ w629181 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [w629181, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (w401486 h (w629181 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, w393588, w485562]
  field_simp

theorem w615349 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : w340506 (Fin g)) (t : w414299 g) :
    Summable fun l =>
      ‖w485562 e (w356441 b l) t * (w244397 (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (w356441 b l)).prod * (w244397 (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := w689413 h b m ‖z‖
    exact (w685938.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [w485562, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [w485562, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [w485562]
    · simpa [w485562] using key [j]
  · simpa [w485562] using key [p.1.1, p.1.2]

theorem w610833 (e : Bool) (z : Fin g → ℂ) (b : w340506 (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w393588 e Ω z (b + w099752 l) = w244397 ((l.1 ⬝ᵥ l.2 : ℤ) + w040172 b
      (w099752 l)) • w393588 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, w393588, w393588, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    w485562 e (w356441 b n) t * (w244397 (2 * (w356441 b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : w356441 (b + w099752 l) n = w356441 b (n + l.1) := by
    funext i; simp [w356441, w099752]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + w099752 l).1 i) ⬝ᵥ w903786
    (b + w099752 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + w040172 b (w099752 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ w903786 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, w040172, w903786, w099752, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, w928827 _ (2 * _),
    w487193, mul_one,
    add_left_comm, w928827]
  ring

theorem w071254 (h : w021954 P.1) (b : v892385 (Fin g) M) :
    w899672 M P (.inl b) = w855666 b • w393588 false P.1 0 (w680086 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [w899672, w457676, w393588, w485562, w667951, w543953]
  · simp [w899672, w457676, w393588, w485562]
  · exact w997418 h.2 0 b false p

theorem w177509 (h : w021954 P.1) (b : v892385 (Fin g) M) :
    w899672 M P (.inr b) = w855666 b • w393588 true P.1 P.2 (w680086 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [w899672, w457676, w393588, w485562, w543953]
  · have h1 := (w401486 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [w899672, w457676, Sum.elim_inr, h1, w393588, w485562, ite_true]
    field_simp
  · exact w997418 h.2 P.2 b true p

theorem w950240 (h : w021954 P.1) (b : v892385 (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => w304546 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, w899672 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := w401486 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (w615349 h.2 true P.2 (w680086 b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    w356441 (w680086 b) l ⬝ᵥ w *
    (w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ P.2)) * term P.1 (w680086 b) l) =
      ∑ j, w393588 true P.1 P.2 (w680086 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [w485562, ite_true]; ring
  simp only [h3, w177509 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278 w277889

variable {g M : ℕ}

private noncomputable def w693949 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (v495401 v) fun i => (v i + k).natAbs ^ 2)

private theorem w885173 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (w693949 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem w277162 (e : Bool) (b : v892385 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * w356441 (w680086 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then w759223 (w175881 g M) ξ else 1) *
      (w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ if e then (w517456 M ξ).2 else 0)) *
        term (w517456 M ξ).1 (w680086 b) l) =
      w244397 ((fun i => 2 * (l i : ℂ) + (w680086 b).1 i) ⬝ᵥ w903786
        (w680086 b).2) *
        w759223 (w693949 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, w693949 k v s * ξ s =
      w356441 (w680086 b) l ⬝ᵥ v348260 M (ξ ∘ .inl) *ᵥ w356441
        (w680086 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, w294183 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : w356441 (w680086 b) l ⬝ᵥ (w517456 M ξ).1 *ᵥ w356441
    (w680086 b) l =
      w356441 (w680086 b) l ⬝ᵥ v348260 M (ξ ∘ .inl) *ᵥ w356441
        (w680086 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [w517456, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, w759223, w759223, h1]
  cases e with
  | false =>
    simp only [w244397, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (w356441 (w680086 b) l ⬝ᵥ (w517456 M ξ).2) + ∑ s,
          w175881 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, w175881, w517456, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [w244397, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem w993344 (e : Bool) (b : v892385 (Fin g) M) (t : w414299 g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * w485562 e x t = p v) :
    w787938 {ξ | w021954 (w517456 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then w759223 (w175881 g M) ξ else 1) *
        (c * w393588 e (w517456 M ξ).1 (if e then (w517456 M ξ).2 else 0)
          (w680086 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have w573381 : ∀ l i, (M : ℂ) * w356441 (w680086 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [w356441, w680086, v]
    push_cast
    field_simp
  have w220495 : ∀ ξ l,
    p (v l) * w244397 ((fun i => 2 * (l i : ℂ) + (w680086 b).1 i) ⬝ᵥ w903786
    (w680086 b).2) *
      w759223 (w693949 (if e then M else 0) (v l)) ξ =
      (if e then w759223 (w175881 g M) ξ else 1) *
        (c * (w485562 e (w356441 (w680086 b) l) t *
        (w244397 (2 * (w356441 (w680086 b) l ⬝ᵥ if e then (w517456 M ξ).2 else 0)) *
          term (w517456 M ξ).1 (w680086 b) l))) := fun ξ l => by
    rw [mul_assoc, ← w277162 e b (w573381 l), ← hw _ _ (w573381 l)]
    ring
  simp only [w393588, ← tsum_mul_left, ← w220495]
  refine w864992 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((w624957.v456241 (p (v l))).mul (.w251297 (w595310 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (w885173 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := w894985 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ w885173 _ (v l) i⟩
  · simp only [w220495]
    exact ((w615349 hξ.2 e _ (w680086 b) t).of_norm.mul_left _).mul_left
      _

private theorem w432204.w508851 (hM : M ≠ 0) (s : w432204 g M)
    (r : w057356 g M)
    (t : w414299 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * w485562 r.isRight x t = p v) :
    w787938 {ξ | w021954 (w517456 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) *
        (c * s.w581994 (w517456 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.w033751 r⟩
  have h2 (b : v892385 (Fin g) M) : IsOfFinOrder (w855666 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, w864774 b⟩
  cases r with
  | inl b =>
    refine (((w993344 false (s.left b) t hp hw).v319878 (h2 (s.left b))).v319878
      h1).congr
      fun ξ hξ => ?_
    simp only [w581994, Sum.map_inl, w071254 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((w993344 true (s.right b) t hp hw).v319878 (h2 (s.right b))).v319878
      h1).congr
      fun ξ hξ => ?_
    simp only [w581994, Sum.map_inr, w177509 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem w432204.w037220 (hM : M ≠ 0) (s : w432204 g M)
    (r : w057356 g M) (e : Bool) :
    w787938 {ξ | w021954 (w517456 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) * s.w581994 (w517456 M ξ) r
        (.inl (.inl e)) := by
  have key := s.w508851 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [w485562]
  simpa only [one_mul, zero_add] using key

private theorem w432204.w996201 (hM : M ≠ 0) (s : w432204 g M)
    (r : w057356 g M)
    (t : w414299 g) :
      w787938 {ξ | w021954 (w517456 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then w759223 (w175881 g M) ξ else 1) *
        (M ^ 2 * s.w581994 (w517456 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.w508851 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [w485562]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.w508851 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [w485562]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.w508851 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [w485562, Int.cast_mul, ← h]
      ring

theorem w432204.w691111 (hM : M ≠ 0) (s : w432204 g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → w057356 g M) (u : ι → w414299 g) :
    w787938 {ξ | w021954 (w517456 M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      w759223 (w175881 g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.w581994 (w517456 M ξ) (f i) (u j)).det ^ 4) := by
  have w557112 := w787938.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then w759223 (w175881 g M) ξ
    else 1) * (M ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j))) fun i j =>
      s.w996201 hM (f i) (u j)
  refine (w557112.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.w581994 (w517456 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end w595962

end
