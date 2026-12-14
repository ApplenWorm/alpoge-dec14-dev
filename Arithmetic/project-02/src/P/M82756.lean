import P.M46347

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : w679624 A) {f g : v359570 K → ℝ}

theorem w046834.v376620 (h : w540363 A f) : w046834 A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem w046834.all {ι : Type} [Finite ι] {f : ι → v359570 K → ℝ} (h : ∀ i, w046834 A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, w540363 A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem w046834.v224196 (hf : w046834 A f) (hg : w046834 A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (w540363 A fun τ => n * f τ) ∧ w540363 A fun τ => n * g τ :=
  (w046834.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem w046834.add (hf : w046834 A f) (hg : w046834 A g) : w046834 A fun τ => f τ + g τ :=
  (hf.v224196 tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem w046834.v121055 (hf : w046834 A f) (hg : w046834 A g) : w046834 A fun τ => f τ - g τ := (hf.v224196 tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem w046834.v479243 (hf : w046834 A f) (hg : w046834 A g) : w046834 A fun τ => max (f τ) (g τ) := (hf.v224196 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem w046834.v467638 (hf : w046834 A f) (hg : w046834 A g) : w046834 A fun τ => min (f τ) (g τ) := (hf.v224196 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem w046834.v540313 {ι : Type} [Finite ι] {f : ι → v359570 K → ℝ} (h : ∀ i, w046834 A (f i)) : w046834 A fun τ => ⨅ i, f i τ :=
  (w046834.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem w046834.v343061 (hf : w046834 A f) (q : ℚ) {c : ℝ} (e : c = q) : w046834 A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem w073534 (w654577 : v425721.v602443) {S : v088177} {K : Type} [Field K] {A : Subfield K} {z : v476208 K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.v251885 A) : w540363 A fun τ => (z.map τ.φ).w717044 τ.v ν m := by
  obtain ⟨m1, w066881, w894543, w258653, w743280, w399601, -⟩ := hz
  have al := w654577.alg K A
  have w097175 := w654577.mon K A
  have a0 : w851393 A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : w851393 A fun τ => (z.map τ.φ).w083519 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (w894543 _ _).1) (al.atom _ (w894543 _ _).2))
        (al.mul _ _ (al.atom _ (w894543 _ _).1) (al.atom _ (w894543 _ _).2))) (al.atom _ (w258653 _ _))
    · simp only [v476208.w083519, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (w066881 _ _)) (al.atom _ (w743280 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (w399601 _ _))
  refine (w654577.trop K A).log _ (w097175.max _ _ w097175.one (w097175.sup _ _ fun ⟨t, j⟩ => w097175.mul _ _ (w097175.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (w399601 _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (w399601 _ _)]
  · rcases t with t | t | t
    exacts [w097175.inv _ (w097175.pow _ _ (w097175.atom _ (al.atom _ m1))), w097175.inv _ (w097175.atom _ (al.atom _ m1)), w097175.zero]

theorem w350234 (w654577 : v425721.v602443) (ce : w312607) (w130284 : w483365) : w868191 := by
  intro K _ A S z J ⟨m1, w066881, w894543, w258653, w743280, w399601, w605206, w844132⟩
  have al := w654577.alg K A
  have w097175 := w654577.mon K A
  have tr := w654577.trop K A
  have h1 := (w130284 K A).1
  have h2 (n) : w046834 A fun τ => v798554 τ.v (z.map τ.φ).b (z.map τ.φ).u n := .v376620 <|
    tr.log _ (w097175.sup _ _ fun q => w097175.sup _ _ fun σ => w097175.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (w066881 _ _)) (al.atom _ (w066881 _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : w046834 A fun τ => (z.map τ.φ).w150905 J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (w844132 ν)
      fun w j => h1 _ _ w _ _ m1 w894543 j
    have w915672 : w046834 A fun τ => v918804 τ.v ((z.map τ.φ).c ν).q :=
      .v376620 (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (w097175.atom _ (al.atom _ (w844132 ν).1)))))
    have w905775 := w915672.v343061 tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [v190655.α])
    have w383179 := w915672.v343061 tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [v190655.z, v190655.α])
    exact ((((((w046834.v376620 c1).v479243 tr ((h2 1).v121055 tr w905775)).add tr (h2 _)).v121055 tr (h2 1)).v343061 tr (2 * S.g - 2)
      (by simp)).add tr w383179).add tr ((w046834.v376620 (tr.add _ _ c2 (w073534 w654577 κ.ν κ.m (w844132 ν)))).v343061 tr S.A (by simp))
  have h4 : w046834 A fun τ => (z.map τ.φ).w466720 J τ.v := ((h2 _).v343061 tr (2 * S.g - 2) (by simp)).v467638 tr (.v540313 tr h3)
  exact ⟨h4, ((h4.v343061 tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.v376620
    (tr.log _ (w654577.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (w399601 i j)) (h1 _ _ _ _ _ m1 w258653)).1))).v121055 tr
    (.v376620 (tr.log _ (w654577.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (w605206 i j)) (h1 _ _ _ _ _ m1 w743280)).1))⟩

theorem v668078 (ad : w900823) (w344057 : v425721.v602443) (sp : v234420.v602443) (w592866 : v866444) (w130284 : w868191) (ta : v732650) (w281695 : w207321)
    (w590779 : w515021) : v061018 := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := w130284 K A S D.v952775 J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, w512847, hC⟩ := w344057.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have w222759 := ad.mean L Ω t hB
    have w233073 {f} (h : w046834 A f) : v114827 fun b : w267866 L t => f ⟨Ω, i, w691979 b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (w344057.w453110 K L Ω t hB i).1 A _ h
      simpa [n0] using w222759.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.w683356 _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((w590779 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := w281695 S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (w233073 h0))).trans_eq (w222759.w327158.smul n _ (w233073 ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, w512847, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : v869863 T fun v => (D.v952775.map (φ i)).w768158 J v := h1.subset fun v w573381 => mul_ne_zero n1.ne' w573381
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((w592866 E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end w439130.w893729.v999155.w386538
