import P.M38592
set_option autoImplicit false

namespace w740347.w821864.w314287
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter w955610 Submodule
noncomputable section
instance w506339 : w682062 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem w138166 : ∀ᶠ p in w727035, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem w076164 : w727035.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem w499298 : w398963 W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem w806458 : Function.Surjective (w398963 W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem w315637 [Algebra K K'] [o : w878349 W W'] (a : K) : algebraMap (w452652 W) (w452652 W') (w398963 W a) = w398963 W' (algebraMap K K' a) := o.w221899.2 a
end

variable {W : w696482 𝕜} (w537204 : w705646 𝕜) (hW : v035323 W)
include w537204 hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [w682062 𝕜 K] [Algebra 𝕜 K'] [w682062 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem w910035 (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)],
    w199037 (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, w199037 (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(w537204 W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, w499298, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((w537204 W hW K K').2.2.2 _ _ (f i) (w909459 s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem w888474 {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)],
    w199037 (W K p) (W K' p) (span K s ^ j) = span _ (w398963 (W K' p) '' s) ^ j := by
  filter_upwards [w910035 w537204 hW (Finset.range j) fun _ => fg_span (R := K) f, (w537204 W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : w536022} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [w682062 𝕜 Ω] [Algebra 𝕜 Y] [w682062 𝕜 Y] [Algebra 𝕜 R] [w682062 𝕜 R] [Algebra 𝕜 L] [w682062 𝕜 L] {S : w224615 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [w682062 𝕜 Ω] [Algebra 𝕜 Y] [w682062 𝕜 Y] [Algebra 𝕜 R] [w682062 𝕜 R] in
variable (S) in
theorem w436824 (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W 𝕜 p) (W L p)], w199037 (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (w398963 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (w398963 (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((w537204 W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (w909459 Finset.univ g)).1, w888474 w537204 hW 𝕜 f j,
    w910035 w537204 hW Finset.univ g, eventually_all.2 fun i => w888474 w537204 hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [w224615.G, a.1, b, c, Set.image_insert_eq, w499298, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem v040221 [IsScalarTower 𝕜 Ω L] (rat : w275580) (sec : w283504) (w124419 : w830746 𝕜) (h : S.v364617 𝕜) {a n e s c r : ℕ} (f : S.v359527 a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in w727035, ∀ [w878349 (W 𝕜 p) (W L p)] [w878349 (W Ω p) (W L p)] C, w033648 p (w398963 (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (w452652 (W Ω p)) (C '' (w199037 (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        w199037 (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      w199037 (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.w731930
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in w727035, ∃ β, w139207 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (w537204 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.w221899⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (w537204 W hW Ω R).1, (w537204 W hW Ω Y).1, (w537204 W hW Y R).1, (w537204 W hW 𝕜 Ω).1, (w537204 W hW 𝕜 Y).1,
    (w537204 W hW 𝕜 R).1, w124419 W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : w727035 ≤ atTop), w138166,
    w436824 w537204 hW S ι X (ν.q * s) a, w436824 w537204 hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    w910035 w537204 hW Finset.univ fun i => (w421397 (S := S) n a).map (ι i).toLinearMap,
    ((w537204 W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (w537204 W hW Ω R).2.2.1 _ (Set.finite_range X),
    w888474 w537204 hW Ω fx c, w888474 w537204 hW Ω fx (s + c)] with p hβ w802905 w538570 w179563 w413218 w225275 w939991 sp w022064 hp g1 g2 w731638 w747348 w583709 w462446 w810668 _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨⟨_⟩, -⟩ := w179563
  obtain ⟨⟨_⟩, -⟩ := w413218
  obtain ⟨⟨_⟩, -⟩ := w225275
  obtain ⟨⟨_⟩, _, _⟩ := w939991
  obtain ⟨S', ok, w338389, w368920, w445233, ex, w038366⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → w452652 (W R p) →ₐ[w452652 (W Ω p)] w452652 (W L p), ∀ i g, ι' i (w398963 _ g) = w398963 _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := w806458 _ c
      rw [w315637, w315637]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (w452652 (W 𝕜 p)) (w452652 (W Ω p)) (w452652 (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := w806458 _ c
    rw [w315637, w315637, w315637, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (w452652 (W L p)) ∘ S'.t = w398963 _ ∘ algebraMap Ω L ∘ S.t := by
    rw [w368920]
    exact funext fun i => w315637 _ _
  have w659517 : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (w452652 (W 𝕜 p)) (w398963 _ ∘ X) j j' =
      span _ (insert 1 (Set.range (w398963 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (w398963 (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ w398963 _ ∘ X = w398963 _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [w224615.G, e1, e2]
  have eZ : w398963 (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change w398963 _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [w445233, Function.comp_apply, w315637, hι']
  have w951878 : S'.V = span _ (w398963 (W R p) '' Set.range S.x) := by rw [w224615.V, ex, Set.range_comp]
  have := sec ν p a n hp (w452652 (W 𝕜 p)) _ _ _ S' ok (w022064 hp _ _ _ _ S' ok w338389) (w452652 (W L p)) m ι' l (w398963 _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [w951878, Set.range_comp, ← w583709.1, ← w462446, ← w810668, ← w747348.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← w659517, ← w659517, ← ex, this, w731638]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w038366, w199037, w199037, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end w740347.w821864.w314287

namespace w740347.w821864
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter w955610 Submodule w314287
theorem w813686 : w368206 𝕜 := by
  rintro w023119 rat sec ⟨W, hW⟩ w537204 w595857 w124419 con val cut w555825 ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, w636983⟩ hs hX
    hb w455305
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have w293067 := (eventually_all_finset _).2 fun r hr => v040221 w537204 hW ι rat sec w124419 h f hX (hI r hr)
  have fU := w909459 Finset.univ fun i => (w421397 (S := S) n a).map (ι i).toLinearMap
  have w605166 := w596154 (k := 𝕜) (S := S) ι X (ν.q * s) a
  have w279730 := fun r => w596154 (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have w789970 := fun O u i D fr w269440 w e => v365672 (O := O) (u := u) (D := D) (i := i) ι w555825 h fr w269440 hs hb w455305 (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in w727035, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : w727035 ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have w395157 : w767388 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [w293067, (w537204 W hW Ω L).1] with p w460362 o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((w537204 W hW Ω L).2.1 p U (C g)).1 ((w460362 r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ w636983 hs w605166 w279730
  obtain ⟨M, ⟨⟨w524152, w234606, w285131⟩, w544947⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    w767388 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ w636983 hs w605166 w279730 M₀ Ω U f₀ fU g₀ w395157⟩
  refine ⟨M, le_antisymm (span_le.2 w234606) ?_, fun g hg O u i D fr w269440 => ?_⟩
  · have w502598 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := w524152
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := w076164
    obtain ⟨p, w460362, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, w456038, w475049, pp, gp, j, r, hr, hj⟩ := (w293067.and ((w537204 W hW Ω L).1.and ((w537204 W hW 𝕜 L).1.and
      (((w537204 W hW Ω L).2.2.2 _ _ fU w502598).1.and (((w595857 W hW L L).2 _ _ D₀ w636983).and (w138166.and (Eventually.and w285131 hp))))))).exists
    obtain ⟨D', fr', -⟩ := w475049
    obtain ⟨C, hC⟩ := w023119 p (w452652 (W 𝕜 p)) _ _ _ D' pp fr'
    refine w456038.2.2 ((w460362 r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, w874281 O (ι j ∘ X) ^ a)
    obtain ⟨w579066, al⟩ := w789970 O u i D fr w269440 w e
    refine (val W hW L _ _ D₀ s _ I _ w636983 hs w605166 w279730 M O u i D w w524152 w285131 fr w269440 w579066 al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 w524152
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (w544947 ⟨w524152.of_le lt.le, Set.Subset.trans lt.le w234606, g'⟩ a1.le) a1.not_ge
end w740347.w821864
