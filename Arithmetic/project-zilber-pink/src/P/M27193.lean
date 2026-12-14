import P.M17472
import P.M10041

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w224498
open w581521 Matrix w399838.w060607 w581521.L w581521.Top.U
open w581521.LT.M (w032377 v208099 w239560 w213904 w119546 w747282 w330254 w508402 w208015 w433610 w474876 w827787 w991054)
open w581521.Lie (w296332)
open w581521.Top (w559729)
open w399838.K.v783589 (w761550)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : w559729} {L : w148367 n}

theorem w028470 (s : w509195) {x : ℂ} (h : w123946 R x) : w123946 R (s x) := w174985 s.toRingHom h
theorem w561106 [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : w943200 R a) (q : w943200 R b)
    (r : w943200 R c) (s : w943200 R d) : w943200 R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem w532931 [CommRing K] (b : w524132 R) {d : ι → K} (h : w734571 R d) : w943200 R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, w031921 (w583709 b)]
section
variable (g : w265480 F) (b : w524132 R)
include g b
theorem w476172 {z : ℂ} (h : w123946 R z) : w123946 (F R) z.re := w758391 ((w761550.2.2 R z b).1 h (0 : Fin 2)) (w476376 g R)
theorem w995834 {z : ℂ} (h : w123946 R z) : w123946 (F R) z.im := w758391 ((w761550.2.2 R z b).1 h (1 : Fin 2)) (w476376 g R)
theorem w422340 [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : w943200 R M) : w943200 (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact w063907 (F := F) g (w774495 (F := F) g b) (w128281 (w365017 (F := F) g b c h)) (w365017 (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [w337737 b _ _, h p q])
theorem w507112 {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : w943200 R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : w599178 (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine w661304 (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := w758391 (h (.inr i) j) (w389279 (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := w060798 (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem w004323 (K : w032377 E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : w943200 R β)
    (q : w734571 R d) (r : w943200 R N) (e : w213904 K β d N X) : w599178 (F^[6] R) X := by
  refine w507112 (F := F) g (w244288 g b 5) ?_
  rw [e]
  exact fun i j => w476172 (F := F) g (w244288 g b 4) (w073037 (F := F) g (w244288 g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    w047662 (F := F) g (w244288 g b 2) (c.trans (up g R 0 2)) (w047662 (F := F) g (w244288 g b 1) (c.trans (up g R 0 1))
      (fun i j => w758391 (w174985 (starRingEnd ℂ) (w028470 (K.s t) (p j i))) (up g R 0 1))
      (w047662 (F := F) g b c (w532931 b fun i => w028470 (K.s t) (q i)) fun i j => w028470 (K.s t) (r i j)))
      fun i j => w758391 (w028470 (K.s t) (p i j)) (up g R 0 2)) i j)
theorem w715461 [Nonempty ι] {J : w295602 n ℝ} (Q : v208099 L J E ι) (cm : w296332 E) {E' : w559729} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : w032377 E')
    (w456038 : K.d ≤ R) (w475049 : w734571 R K.a) (w303567 : w734571 R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (w485701 : w123946 R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', w123946 R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (w513829 : w734571 R J) (s : w413510 R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : w174642.v748001 L J g m,
      (∀ i, w599178 (F^[9] R) (c.ρ i)) ∧ (∀ i, w599178 (F^[9] R) (c.z i)) ∧ w734571 (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, w674276, β, w704652, w113818, w553221, u, w, w247127, w187560, w850106⟩, a, b', c, d, e⟩ := w119546 K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.w536605
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.w313531 (Pi.single k 1)) fun σ => by
      simpa only [w433610 Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, v337716] using Q.w375690 σ
  obtain ⟨τ, p, q⟩ := w508402 (e _ rfl).1 (e _ rfl).2
  have sd : w734571 (F^[2] R) fun p => δ * γ * Q.h p := fun p => w063907 (F := F) g (w774495 (F := F) g b) (w063907 (F := F) g b w485701 w674276) (w758391 (s.2.1 p) (w389279 (F := F) g R))
  have sβ : w943200 (F^[3] R) β := fun p j => by
    rcases w704652 p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact w031921 (w583709 (w244288 g b 3))
    · exact w758391 (w475049 k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact w063907 (F := F) g (w244288 g b 2) (w758391 (w060798 (F := F) g b (w303567 k)) (up g R 1 2)) (w128281 (sd q))
  have sz := fun N X (r : w943200 (F^[1] R) N) => w004323 g (w244288 g b 3) K (w456038.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, w456038.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.w630281 ((w208015 _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, w208015]; simp only [w474876, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (w389279 (F := F) g R)) (w113818 i),
    fun i => sz _ _ (w532931 (w774495 (F := F) g b) fun _ => w063907 (F := F) g b w485701 (w475049 i)) (w553221 i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 w456038).trans (show _ ≤ w857491 R by nlinarith [v032406 R])).trans ((w578259 g b (k := 1)).trans (up g R 1 9))
  have w592866 : w734571 (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := w187560 v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : w123946 (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := w229536 (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => w174985 Complex.ofRealHom (w513829 k))
        fun k => w028470 (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact w321025 (F := F) g (w774495 (F := F) g b) this this
    have o : w123946 (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [w428646 (w244288 g b 3), w060798 (F := F) g (w244288 g b 2) (w428646 (w244288 g b 2))]
    have := w639463 (F := F) g (w244288 g b 3) (w995834 (F := F) g (w244288 g b 2) l) o
    rw [y'] at this
    simpa using this
  have w169351 : w734571 (F R) w := fun v => by
    have := w995834 (F := F) g b (w028470 (K.s v) w485701)
    rw [w247127] at this
    simpa using this
  show w123946 _ (t k)
  rw [w850106]
  exact w758391 (w476172 (F := F) g (w244288 g b 7) (w229536 (F := F) g (w244288 g b 6) (((Finset.card_fin _).trans_le w456038).trans (up g R 0 6))
    (fun v => w758391 (w028470 (K.s v) (w303567 k)) (up g R 0 6)) fun v => w174985 Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      w063907 (F := F) g (w244288 g b 5) (w060798 (F := F) g (w244288 g b 4) (w592866 v)) (w128281 (w758391 (w169351 v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem w115587 (l : w812906 R L) (h : 0 ∈ w715738 L) : ∃ c : w174642.v748001 L 0 n 1,
    (∀ i, w599178 (F^[7] R) (c.ρ i)) ∧ (∀ i, w599178 (F^[7] R) (c.z i)) ∧ w734571 (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := w747282 (Q := -w825663 L ℚ) (by
    have := h.2
    rw [w611040, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [w825663])
  have s : ∀ x : w295602 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [w963047, w758509]
  have o : w943200 (F^[7] R) (0 : w427199 n ℚ) := fun _ _ => w031921 (w583709 (w244288 g l.1 7))
  have k : w943200 (F^[4] R) (-w825663 L ℚ) := fun i j => w060798 (F := F) g (w244288 g l.1 3) (w122134 g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (w128633 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => w827787 (by rw [← w343292, s]; simp only [w474876]), fun i => w991054 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, w650301, neg_zero]), fun _ => rfl⟩, c, by simpa [w810138.w408147] using d⟩, fun i =>
    w561106 ((w747043 (F := F) g l (w337737 l.1 i)).mono (up g R 1 7)) o o fun p q =>
      w758391 (w060798 (F := F) g (w774495 (F := F) g l.1) (w747043 (F := F) g l (w337737 l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => w428646 (w244288 g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show w943200 _ z
    rw [e]
    exact w561106 o (fun p q => w060798 (F := F) g (w244288 g l.1 6) (w422340 (F := F) g (w244288 g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem w511153 (h : w961495 F G) (w537204 : w705646 F) (w460362 : w916794 F) : w696546 G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := w428210.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ w715738 D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := w115587 g l m
    exact ⟨_, l.2.1.trans (h.v858917 R 0), _, (w583709 b).trans (h.v858917 R 0), c, fun i => w943200.mono (h.v858917 R 7) (p i), fun i => w943200.mono (h.v858917 R 7) (q i),
      s.mono (h.v858917 R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := w460362 D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := w330254 E
  obtain ⟨sF, ⟨α, w317976, w321127, w589688, w503226⟩, -⟩ := (w537204 R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, w456038, w475049, w303567⟩, sg, -⟩ := w537204 (F R) E' (w774495 (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, w066881, c, p1, p2, w042049⟩ := w715461 g (w244288 g b 2) Q cm hF K w456038 w475049 w303567 w317976 w589688 (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (w503226 starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (w758391 w321127 u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.v858917 R 11
  exact ⟨m, m1.trans v, k, w066881.trans v, c, fun i => w943200.mono v (p1 i), fun i => w943200.mono v (p2 i), w042049.mono v⟩
end w399838.w424436.w224498
