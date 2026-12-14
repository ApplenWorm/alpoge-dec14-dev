import P.M70898

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w747282 {Q : Matrix ι ι ℚ} (p : (Q.map (Rat.cast : ℚ → ℝ)).PosDef) : ∃ (z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) (T : Matrix ι ι ℂ),
    z = fromBlocks 0 (-Q⁻¹) Q 0 ∧ zᵀ * J ι ℚ + J ι ℚ * z = 0 ∧ (∀ X, Xᵀ * Q + Q * X = 0 → z * fromBlocks X 0 0 (-Xᵀ) = fromBlocks X 0 0 (-Xᵀ) * z) ∧
    (T.IsSymm ∧ (T.map im).PosDef) ∧
    (z.map (Rat.cast : ℚ → ℝ)).map ofReal * fromRows T (1 : Matrix ι ι ℂ) = I • fromRows T (1 : Matrix ι ι ℂ) := by
  let ψ : Matrix ι ι ℚ →+* _ := (Rat.castHom ℝ).mapMatrix
  have s : Qᵀ = Q := map_injective Rat.cast_injective p.1
  have i := mul_nonsing_inv Q (Ne.isUnit fun z => p.det_pos.ne' (((Rat.castHom ℝ).map_det Q).symm.trans (by simp [z])))
  have s' : Q⁻¹ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, s]
  have q : (ψ Q)⁻¹.PosDef := p.inv
  rw [inv_eq_right_inv (B := ψ Q⁻¹) ((map_mul ψ _ _).symm.trans (by rw [i, map_one]))] at q
  generalize Q⁻¹ = Y at i s' q ⊢
  have i' := mul_eq_one_comm.1 i
  refine ⟨fromBlocks 0 (-Y) Q 0, I • (ψ Y).map ofReal, rfl, by
    simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s, s'], fun X a => ?_,
    ⟨((IsSymm.map s' _).map _).smul _, by convert q; ext; simp⟩, ?_⟩
  · simp only [fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    congr 1
    · linear_combination (norm := noncomm_ring) Y * a * Y - Y * Xᵀ * i - i' * X * Y
    · linear_combination (norm := noncomm_ring) a
  · have := congrArg ((Rat.castHom ℂ).mapMatrix) i
    rw [map_mul, map_one] at this
    rw [fromBlocks_map, fromBlocks_map, fromBlocks_mul_fromRows, Matrix.mul_smul (Matrix.map (Q.map _) _)]
    ext (_ | _) _
    · simp [ψ, ← mul_assoc]
    · simp [ψ, ← this, mul_apply]
variable {E F : IntermediateField ℚ ℂ} (K : w032377 F)
theorem w032377.w982456 (re : ∀ t, ∀ x ∈ F, (K.s t x).im = 0) (w : Fin K.d → ℝ) : ∃ c : Fin K.d → ℝ,
    (∀ k, c k = (∑ u, K.s u (K.b k) * w u).re) ∧ ∀ t, ∑ k, c k * K.s t (K.a k) = w t :=
  ⟨fun k => (∑ u, K.s u (K.b k) * w u).re, fun _ => rfl, fun t => (Finset.sum_congr rfl fun k _ => by
    rw [(conj_eq_iff_re.1 (conj_eq_iff_im.2 (by simp [re _ _ (K.mem k).2])))]).trans (K.v957874 _ t)⟩
def w239560 {τ : Type} (D : ι → ℂ) (β : Matrix ι τ ℂ) : Prop := ∀ p j, β p j = 0 ∨ (∃ k, β p j = K.a k) ∨ ∃ k q, β p j = -K.b k / D q
def w213904 {g : ℕ} (β : Matrix ι (Fin g ⊕ Fin g) ℂ) (D : ι → ℂ) (N : Matrix ι ι ℂ) (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) : Prop :=
  J (Fin g) ℝ * X.map (Rat.cast : ℚ → ℝ) = (∑ t, (β.map (K.s t))ᴴ * (diagonal (K.s t ∘ D) * N.map (K.s t)) * β.map (K.s t)).map re
variable (hF : ∀ x, x ∈ F ↔ x ∈ E ∧ star x = x) (hs : ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a))
include hF hs
theorem w096517 {D : ι → ℂ} (hD : ∀ p, D p ∈ E ∧ star (D p) = -D p ∧ D p ≠ 0) : ∃ (g : ℕ) (β : Matrix ι (Fin g ⊕ Fin g) ℂ),
    g = Fintype.card (ι × Fin K.d) ∧ w239560 K D β ∧ (∀ p j, β p j ∈ E) ∧ (∀ v : ι → ℂ, (∀ p, v p ∈ E) → ∃ x : Fin g ⊕ Fin g → ℚ, β *ᵥ (Rat.cast ∘ x) = v) ∧
      (∑ t, (β.map (K.s t))ᴴ * diagonal (K.s t ∘ D) * β.map (K.s t)).map re = J (Fin g) ℝ := by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  let π : _ ⊕ _ → ι := Sum.elim (fun j => (o j).1) fun j => (o j).1
  let u : _ ⊕ _ → ℂ := Sum.elim (fun j => K.a (o j).2) fun j => -K.b (o j).2 / D (o j).1
  have a := fun k => (hF _).1 (K.mem k).1
  have b := fun k => (hF _).1 (K.mem k).2
  have m : ∀ j, u j ∈ E := Sum.rec (fun j => (a _).1) fun j => div_mem (neg_mem (b _).1) (hD _).1
  refine ⟨_, of fun p j => if p = π j then u j else 0, rfl, fun p j => by
    rw [of_apply]; split_ifs
    exacts [j.rec (motive := fun j => u j = 0 ∨ (∃ k, u j = K.a k) ∨ ∃ k q, u j = -K.b k / D q) (fun _ => .inr (.inl ⟨_, rfl⟩))
      fun _ => .inr (.inr ⟨_, _, rfl⟩), .inl rfl], fun p j => by
    rw [of_apply]; split_ifs; exacts [m j, zero_mem _], fun v h => ?_, ?_⟩
  · have s := fun p => (hs starRingAut _ (h p)).1
    have two : (2 : ℂ) ∈ E := ofNat_mem E 2
    choose x _ hx using fun p => K.exp ((hF ((v p + star (v p)) / 2)).2 ⟨div_mem (add_mem (h p) (s p)) two, by simp [add_comm]⟩)
    choose y _ hy using fun p => K.symm.exp ((hF ((star (v p) - v p) / 2 * D p)).2
      ⟨mul_mem (div_mem (sub_mem (s p) (h p)) two) (hD p).1, by rw [star_mul', (hD p).2.1]; simp; ring⟩)
    refine ⟨Sum.elim (fun j => x (o j).1 (o j).2) fun j => y (o j).1 (o j).2, funext fun p => ?_⟩
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    refine Eq.trans (congrArg₂ (· + ·) (o.sum_comp fun q => (if p = q.1 then K.a q.2 else 0) * x q.1 q.2)
      (o.sum_comp fun q => (if p = q.1 then -K.b q.2 / D q.1 else 0) * y q.1 q.2)) ?_
    have w : ∑ k, -K.b k / D p * y p k = -((star (v p) - v p) / 2 * D p) / D p := by
      rw [← hy, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [show K.symm.a k = K.b k from rfl]; ring
    simp only [Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, w, mul_comm (K.a _), hx]
    field_simp [(hD p).2.2]
    ring
  · have z : ∀ w ∈ E, star w = -w → (∑ t, K.s t w).re = 0 := fun w m q => by
      rw [re_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrArg re (hs (K.s t) w m).2
      rw [q, map_neg, neg_re, star_def, conj_re] at this
      linarith
    have e : ∀ j j', (∑ t, ((of fun p j => if p = π j then u j else 0).map (K.s t))ᴴ * diagonal (K.s t ∘ D) *
        (of fun p j => if p = π j then u j else 0).map (K.s t)) j j' =
          if π j' = π j then ∑ t, K.s t (star (u j) * D (π j') * u j') else 0 := fun j j' => by
      simp only [Matrix.sum_apply, mul_apply (N := Matrix.map _ _), mul_diagonal, conjTranspose_apply, map_apply, of_apply,
        apply_ite (K.s _), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul, (hs _ _ (m _)).2]
      split_ifs <;> simp
    have y : ∀ j j', star (u j) * u j' = u j * star (u j') → (∑ t, K.s t (star (u j) * D (π j') * u j')).re = 0 := fun j j' q =>
      z _ (mul_mem (mul_mem (hs starRingAut _ (m j)).1 (hD _).1) (m j')) (by
        rw [star_mul', star_mul', star_star, (hD _).2.1]; linear_combination D (π j') * q)
    have s1 : ∀ j, star (u (.inl j)) = u (.inl j) := fun j => (a _).2
    have s2 : ∀ j, star (u (.inr j)) = -u (.inr j) := fun j => by
      simp only [u, Sum.elim_inr, star_div₀, star_neg, (b _).2, (hD _).2.1, div_neg]
    ext (j | j) (j' | j') <;> rw [map_apply, e, apply_ite re]
    · rw [y _ _ (by rw [s1, s1])]; simp [J]
    · rw [s1, show u (.inl j) * D (π (.inr j')) * u (.inr j') = -(K.b (o j').2 * K.a (o j).2) by
        simp only [u, π, Sum.elim_inl, Sum.elim_inr]; field_simp [(hD _).2.2]]
      simp only [map_neg, map_mul, Finset.sum_neg_distrib, K.du, π, J, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₂,
        Matrix.neg_apply, one_apply, @eq_comm _ j, ← o.apply_eq_iff_eq, Prod.ext_iff, ite_and]
      split_ifs <;> simp
    · simp only [π, J, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₁, one_apply, ← o.apply_eq_iff_eq, Prod.ext_iff, ite_and,
        @eq_comm _ (o j').1]
      refine ite_congr rfl (fun q => ?_) fun _ => rfl
      rw [s2, ← q, show -u (.inr j) * D (o j).1 * u (.inl j') = K.b (o j).2 * K.a (o j').2 by
        simp only [u, Sum.elim_inl, Sum.elim_inr]; field_simp [(hD _).2.2]]
      simp only [map_mul, K.du, apply_ite re, one_re, zero_re]
    · rw [y _ _ (by rw [s2, s2]; ring)]; simp [J]
theorem w119546 {κ : Type} [Fintype κ] {B : κ → Matrix ι ι ℂ} {h : ι → ℂ} {y : κ → ℝ} {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0)
    {S : ℂ → Prop} (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ F, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ F, S x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (w734432 : ∀ k p q, B k p q ∈ E) (w005041 : ∀ p, h p ∈ F) (sk : ∀ k, (B k)ᴴ * diagonal h + diagonal h * B k = 0)
    (hd : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
      (2 : ℂ) • ∑ k, (y k : ℂ) • (B k).map σ = diagonal fun p => I * (a + ε p)) :
    ∃ (g : ℕ) (ρ : κ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) (z : Fin K.d → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
      (t : Fin K.d → ℝ), (g = Fintype.card (ι × Fin K.d) ∧ ∃ γ, S γ ∧ ∃ β, w239560 K (fun p => δ * γ * h p) β ∧
        (∀ k, w213904 K β (fun p => δ * γ * h p) (B k) (ρ k)) ∧ (∀ k, w213904 K β (fun p => δ * γ * h p) (diagonal fun _ => δ * K.a k) (z k)) ∧
        ∃ a w : Fin K.d → ℝ, (∀ u, K.s u δ = I * w u) ∧ (∀ u p, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
          ((2 : ℂ) • ∑ k, (y k : ℂ) • (B k).map (K.s u)) p p = I * (a u + e)) ∧
          ∀ k, t k = (∑ u, K.s u (K.b k) * (-a u / w u : ℝ)).re) ∧ (∀ c : κ → ℚ, (∑ k, c k • ρ k = 0 → ∑ k, (c k : ℂ) • B k = 0) ∧
        ∀ i j, B i * B j - B j * B i = ∑ k, (c k : ℂ) • B k → ρ i * ρ j - ρ j * ρ i = ∑ k, c k • ρ k) ∧
      (∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0) ∧ (∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0) ∧
      (∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k) ∧
      ∀ C, C = (2 : ℝ) • ∑ i, y i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ) →
        C * C = -1 ∧ (-(J (Fin g) ℝ * C)).PosDef := by
  have re : ∀ t, ∀ x ∈ F, (K.s t x).im = 0 := fun t x m =>
    conj_eq_iff_im.1 ((hs _ x ((hF x).1 m).1).2.symm.trans (congrArg _ ((hF x).1 m).2))
  obtain ⟨w, w485701⟩ : ∃ w : Fin K.d → ℝ, ∀ t, K.s t δ = I * w t := ⟨fun t => (K.s t δ).im, fun t => Complex.ext (by
    have := congrArg Complex.re (hs (K.s t) δ d1).2
    rw [d2, map_neg, neg_re, star_def, conj_re] at this
    simp; linarith) (by simp)⟩
  have w579066 : ∀ t, w t ≠ 0 := fun t q => d3 ((K.s t).map_eq_zero_iff.1 (by simp [w485701, q]))
  choose a η ε n1 w570428 w074350 using fun t => hd (K.s t)
  obtain ⟨γ, g1, w332101, g2⟩ := sg (fun t => η t * w t) re fun t => mul_ne_zero (n1 t) (w579066 t)
  obtain ⟨t₀, t0⟩ := K.w511153 (RingEquiv.refl ℂ)
  obtain ⟨g, β, hg, w277002, w747348, w583709, w462446⟩ := w096517 K hF hs (D := fun p => δ * γ * h p) fun p => ⟨mul_mem (mul_mem d1 ((hF _).1 g1).1)
    ((hF _).1 (w005041 p)).1, by simp only [star_mul', d2, ((hF _).1 g1).2, ((hF _).1 (w005041 p)).2, neg_mul], mul_ne_zero (mul_ne_zero d3
      fun q => by simpa [q] using g2 t₀) fun q => by simpa [q] using (w570428 t₀ p).2⟩
  let ψ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ →+* _ := (Rat.castHom ℝ).mapMatrix
  have i : Function.Injective ψ := map_injective Rat.cast_injective
  have w942729 : ∀ (c : κ → ℚ) (X : κ → _), ψ (∑ k, c k • X k) = ∑ k, (c k : ℝ) • ψ (X k) := fun c X => by
    ext; simp [ψ, Matrix.sum_apply]
  have w710186 : ∀ (c : κ → ℚ) t, (∑ k, ((c k : ℝ) : ℂ) • fun t => (B k).map (K.s t)) t = (∑ k, (c k : ℂ) • B k).map (K.s t) :=
    fun c t => by ext; simp [Matrix.sum_apply]
  have ex : ∀ M : Matrix ι ι ℂ, (∀ p q, M p q ∈ E) → ∃ X, w254209 (fun t => β.map (K.s t)) (fun t => M.map (K.s t)) (ψ X) ∧
      (Mᴴ * diagonal h + diagonal h * M = 0 → Xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * X = 0) := fun M m => by
    choose x hx using fun j => w583709 (fun p => (M * β) p j) fun p => sum_mem fun q _ => mul_mem (m p q) (w747348 q j)
    have r : w254209 (fun t => β.map (K.s t)) (fun t => M.map (K.s t)) (ψ (of fun i j => x j i)) := fun t => Matrix.ext fun p j => by
      simpa [ψ, mul_apply, mulVec, dotProduct] using congrArg (K.s t) (congrFun (hx j) p)
    refine ⟨_, r, fun s => i ?_⟩
    rw [map_add, map_mul, map_mul, map_zero, show ψ (J _ ℚ) = J _ ℝ by ext (_ | _) (_ | _) <;> simp [ψ, J, one_apply, apply_ite]]
    refine r.v657442 w462446 fun t => Matrix.ext fun p q => ?_
    have := congrArg (K.s t) (congrFun₂ s p q)
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul, (hs _ _ (m _ _)).2, map_apply,
      Function.comp, Matrix.zero_apply, map_zero] at this ⊢
    linear_combination K.s t δ * K.s t γ * this
  choose ρ r1 r2 using fun k => ex _ (w734432 k)
  choose z w617143 w020316 using fun k => ex (diagonal fun _ => δ * K.a k) fun p q => by
    rw [diagonal_apply]; split_ifs; exacts [mul_mem d1 ((hF _).1 (K.mem k).1).1, zero_mem _]
  have z0 := w617143
  simp only [diagonal_map (map_zero _)] at w617143
  obtain ⟨t, ht', ht⟩ := K.w982456 re fun t => -a t / w t
  refine ⟨g, ρ, z, t, ⟨hg, γ, w332101, β, w277002, fun k => ((r1 k).w779923 w462446).1, fun k => ((z0 k).w779923 w462446).1, a, w, w485701,
    fun u p => ⟨ε u p, (w570428 u p).1, by rw [w074350, diagonal_apply_eq]⟩, ht'⟩, fun c => ⟨fun q => ?_, fun k l q => i ?_⟩, fun k => r2 k (sk k), fun k => w020316 k ?_,
    fun k => ⟨fun l => i ?_, fun l => i ?_⟩, fun C q => ?_⟩
  · have := w254209.v078602 r1 (fun k => c k) t₀
    rw [← w942729, q, map_zero, Matrix.map_zero _ ofReal_zero, Matrix.mul_zero, w710186, ← Matrix.map_mul] at this
    replace this : (∑ k, (c k : ℂ) • B k) * β = 0 := Matrix.ext fun p j => (K.s t₀).map_eq_zero_iff.1 (congrFun₂ this p j).symm
    refine ext_of_mulVec_single fun p => ?_
    obtain ⟨x, u⟩ := w583709 (Pi.single p 1) fun q => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    rw [← u, mulVec_mulVec, this, zero_mulVec, zero_mulVec]
  · rw [map_sub, map_mul, map_mul, w942729]
    refine (((r1 k).mul (r1 l)).v121055 ((r1 l).mul (r1 k))).eq w462446 (.v078602 r1 _) fun t => ?_
    rw [w710186, ← q, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]; rfl
  · ext p q
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add, Pi.star_apply, star_mul', d2, ((hF _).1 (K.mem k).1).2]
    simp [mul_comm]
  · rw [map_mul, map_mul]
    exact ((w617143 k).mul (r1 l)).eq w462446 ((r1 l).mul (w617143 k)) fun t => Matrix.ext fun _ _ => by simp [mul_comm]
  · rw [map_mul, map_mul]
    exact ((w617143 k).mul (w617143 l)).eq w462446 ((w617143 l).mul (w617143 k)) fun t => by simp [mul_comm]
  have r : w254209 (fun t => β.map (K.s t)) (fun u => diagonal fun p => I * ε u p) C := by
    convert ((w254209.v078602 r1 y).smul 2).add (w254209.v078602 w617143 t) using 1
    swap; exact q
    funext u
    have : (w u : ℂ) ≠ 0 := ofReal_ne_zero.2 (w579066 u)
    have v : ∑ k, (t k : ℂ) • (diagonal fun _ : ι => K.s u (δ * K.a k)) = diagonal fun _ => -(I * a u) := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, map_mul, w485701, smul_eq_mul]
      split_ifs
      · simp only [mul_left_comm _ (I * _), ← Finset.mul_sum, ht]; push_cast; field_simp
      · simp
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, ofReal_ofNat, w074350, v, diagonal_add]
    congr; funext p; ring
  refine ⟨(r.mul r).eq w462446 (N' := fun _ => -1) (fun t => by simp [Matrix.map_neg _ ofReal_neg, Matrix.map_one]) fun u => ?_,
    r.v585129 w462446 fun u => ?_⟩
  · rw [Pi.mul_apply, diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    congr; funext p
    rcases (w570428 u p).1 with q | q <;> simp [q]
  · rw [diagonal_mul_diagonal, diagonal_neg, posDef_diagonal_iff]
    intro p
    refine pos_iff.2 ⟨?_, by simp [w485701, re u _ g1, re u _ (w005041 p)]⟩
    have := mul_pos (g2 u) (w570428 u p).2
    refine pos_of_mul_pos_left (this.trans_eq ?_) (mul_self_nonneg (η u))
    simp [w485701, re u _ g1, re u _ (w005041 p)]
    ring
end w581521.LT.M
