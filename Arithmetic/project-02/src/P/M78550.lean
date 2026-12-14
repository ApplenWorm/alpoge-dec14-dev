import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280 IntermediateField

namespace w967141
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem v509008 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (v509008 o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem v069341 (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem v269580 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => v069341 (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', w456038, w475049⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 w456038, W'.valuation.map_add_lt h2 w475049⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', w456038, w475049⟩ := h'
      exact ⟨a * a', mul o h1 w456038, mul o' h2 w475049⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, w456038, w475049⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (v509008 o h1))
        (le_of_not_gt fun e => v069341 n u ((v269580 o' h2).2 ((v269580 o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨v509008 o w456038, fun v => (v269580 o w456038).2 ((v269580 o' w475049).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (v509008 o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have w586492 : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine v069341 (inv_ne_zero w586492) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end w967141

theorem w967141 : w619022 := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, w042049⟩ := b.w207791 E φ.C
  obtain ⟨r1, r2⟩ := b.w513425 _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.w878208 E φ.C
  have back : ∀ (x : φ.C.v294081) W, W.toSubring = w461946 x.v903378 → w440010 φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.v903378 f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.w018069 E φ.C _ W h).1 _).1 ((w042049 x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.w766094 Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.w196662 (v586620 φ.q)
    obtain ⟨t, ρ, h⟩ := (b.w464805 Φ E φ χ.tow558414).1 hχ
    rw [eq_top_iff, ← ((b.w464805 Φ E φ χ.tow558414).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.w196662 (φ.i x.v903378)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.v903378).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.w464805 Φ E φ χ.tow558414).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, w456038, w475049, -⟩ := (b.w464805 Φ E φ χ.tow558414).2 t ρ k
  have h' := back x _ (he x.v903378).1
  obtain ⟨ψ, hψ, -⟩ := (b.w253152 Φ.X _ φ.q).1
  have un : ∀ f z z', v230335 φ.q f z → v230335 φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [w967141.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.w546907 Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, w247127, w187560⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', w850106, w392929⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ w247127 (k.2.2 c) ▸ w187560, un _ _ _ w850106 (k.2.2 c) ▸ w392929⟩
  · obtain ⟨s, s1, s2, w624511, w886459⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 w456038).1 x.v903378 hχ f ((he _).1.le hf)
    exact ⟨s, w475049.ge s1, s2, (he _).1.ge w624511, w475049.ge w886459⟩

end w439130.w285463.v296206
