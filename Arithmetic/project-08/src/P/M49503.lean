module
public import P.M13607

@[expose] public section

noncomputable section
namespace w439130.V.w214750
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.v262029.w374723.w374404

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w958761 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, v245946 z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [v939105 z hp.1 (hu i), hp.2]; rfl⟩

private theorem w998336 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : w440010 u (z.val ∘ u) :=
  fun f hf => by rw [← (w958761 z u hu f).2, hf, v767216]

private theorem w710775 (hz : v547350 z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : v992012 e a) (hb : v992012 e b) (w055743 : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (w573381 : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ w913216 e (z.val ∘ u) (z.val x) := by
  obtain ⟨w203463, hbv⟩ := w958761 z u hu b
  obtain ⟨w772803, hav⟩ := w958761 z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq w055743 (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := v834441 z hz w772803 w203463 w573381
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact w573381, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem w002415 {σ : Type} (k : ℕ) : v992012 k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace w289150
variable (X : w289150)

private def w083519 : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem w240168 : ∀ l, X.w083519 l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem w049640 {g : ℕ} (hS : X.v074912 g) : ∀ l, w854558 g X.y (X.w083519 l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem w109962 : X.w083519 ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem w585778 {g : ℕ} (hS : X.v074912 g) : gen X.w083519 = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem w459934 {g : ℕ} (hS : X.v074912 g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem w449494 {g : ℕ} (hS : X.v074912 g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem w423826 (w727006 : v074912.v602443 G) {g : ℕ} (hS : X.v074912 g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, w854558 g X.y (u l)) {x : X.K} (hx : w854558 g X.y x)
    (hxu : x ∈ gen u) : w913216 (G g) u x :=
  w727006.2.2.2.2.1 (w439130.v262029.w374723.w374404.w289150.w101874 X hS) g ι u x ⟨w459934 hS, hc, hu⟩ hx hxu

private theorem w334853 (hG : w767388 G) (w727006 : v074912.v602443 G) {g e : ℕ} (hS : X.v074912 g)
    (hE : ¬ w536890 e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : v992012 (G g) b) (w055743 : aeval X.w083519 b ≠ 0) : X.z.val (aeval X.w083519 b) ≠ 0 := by
  intro w573381
  obtain ⟨H, w152520, w954584, hH⟩ := w727006.2.2.2.2.2.2.2.2.1 (w439130.v262029.w374723.w374404.w289150.w101874 X hS) (G g)
    _ X.w083519 _ b w109962 (fun l => w968506 (w049640 hS l) (hG.v269580 g).le) hb w055743
  have h0 := hH ℚ (X.z.val ∘ X.w083519) (w998336 X.z X.w083519 w240168)
    (by rw [← (w958761 X.z X.w083519 w240168 b).2]; exact w573381)
  refine hE ⟨H, w152520, w586498 w954584 he, ?_⟩
  have hc : (X.z.val ∘ X.w083519) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) w109962
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem w307113 (w727006 : v074912.v602443 G) {g e k : ℕ} (hS : X.v074912 g) (hR : w845992 e X.y X.z)
    {x : X.K} (hx : w854558 k X.y x) (hk : k ≤ e) (w654377 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (w727006.1 (w439130.v262029.w374723.w374404.w289150.w101874 X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (w968506 hx hk)
  have h2 := hR x⁻¹ (w968506 hi w654377)
  intro h0
  have h := v939105 X.z h1 h2
  rw [mul_inv_cancel₀ hx0, v511997, h0, zero_mul] at h
  exact one_ne_zero h

private theorem w157346 (hG : w767388 G) (w727006 : v074912.v602443 G) {g e : ℕ} (hS : X.v074912 g)
    (hR : w845992 e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, w854558 g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : v992012 (G g) b) (w055743 : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : w854558 (G (G g)) X.y (aeval u b) :=
    (w727006.2.1 (w439130.v262029.w374723.w374404.w289150.w101874 X hS) (G g) ι).1 u _
      (fun l => w968506 (hu l) (hG.v269580 g).le) ⟨b, 1, hb, w002415 _, by simp, by rw [map_one]; exact one_mul _⟩
  exact w307113 w727006 hS hR hs ((hG.v269580 _).le.trans he) he w055743

private theorem w985660 {G' : ℕ → ℕ} (hL : Lift G G') (w727006 : v074912.v602443 G) {g : ℕ} {J : ℝ}
    (h : X.w262278 G' g J) : X.w131981 g g J := by
  obtain ⟨hS, hT, g', hg', w472424, w358325⟩ := h
  have hG := hL.1
  have w988809 : g ≤ G' g' := hg'.trans ((hG.w016201 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 w988809).trans w472424.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w988809) (w552000 _)).trans (w472424.2 k)
  obtain ⟨a, b, ha, hb, w055743, hx⟩ :=
    w423826 w727006 hS X.w083519 (w449494 hS) (w049640 hS) hf ((w585778 hS).symm ▸ IntermediateField.mem_top)
  have w573381 := w334853 hG w727006 hS (fun h => w358325 (Or.inl h))
    ((hG.w324033 (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb w055743
  exact (w710775 X.z X.isLocal w240168 ha hb w055743 hx w573381).1

private theorem w506071 {G' : ℕ → ℕ} (hL : Lift G G') (w727006 : v074912.v602443 G) (hQ : w332159 G) {g : ℕ}
    {J : ℝ} (h : X.w131981 g (G' g) J) (f : X.K) (hf : w854558 g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, w472424, hR⟩ := h
  have hG := hL.1
  have w571671 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.w324033 hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := w571671 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := w571671 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.w877084 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans w472424.1
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => w307113 w727006 hS hR hf (w571671 0 (by norm_num)) (w571671 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := w472424.2 k
      have := w552000 (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, w055743, hx⟩ :=
      w423826 w727006 hS X.w083519 (w449494 hS) (w049640 hS) hf ((w585778 hS).symm ▸ IntermediateField.mem_top)
    have w573381 := w157346 hG w727006 hS hR h3 (w049640 hS) hb w055743
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.w083519) (X.z.val f) (w710775 X.z X.isLocal w240168 ha hb w055743 hx w573381).2
    have hl : ∀ l, ht ((X.z.val ∘ X.w083519) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.w083519) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w449494 hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.w324033 (i := 1) (by norm_num) le_rfl))
      exact (hG.v904578 (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (w571671 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.w083519) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 w632629]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w632629
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, w055743, hx⟩ := w423826 w727006 hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have w573381 := w157346 hG w727006 hS hR h3 hS.size.1 hb w055743
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (w710775 X.z X.isLocal X.mem.1 ha hb w055743 hx w573381).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => w552000 _)))

end w289150

theorem w635077 : w644813 := fun _ _ hL w727006 hQ _ _ _ =>
  ⟨w289150.w985660 hL w727006, w289150.w506071 hL w727006 hQ⟩

end w439130.V.w214750
