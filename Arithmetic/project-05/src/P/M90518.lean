module
public import P.M12791
public import P.M76217
public import P.M35996
public import P.M44231

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994
open w439130.v262029.w374723.w374404
open w439130.V.w564828.v131027 (v485645)
open Fintype (card)

private theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hb hg, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y 1 := by
  classical
  have w713276 : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg w713276, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair w713276, hc, hc, if_pos rfl, if_neg w713276.symm, if_neg w713276, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem w325184 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : w854558 g y (if p then 1 else 0) := by
  split_ifs
  exacts [w354289 y hg, w568469 y hg]

private theorem w907306 {X : w289150} {g : ℕ} (h : X.v074912 g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem w055140 {X : w289150} {g : ℕ} (h : X.v074912 g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (w907306 h)

private theorem w687410 (expansion : w306177) (X : w289150) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem w744220 (X : w289150) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [w391892, X.dual] using h

private theorem w092575 (X : w289150) {g : ℕ} (hX : X.v074912 g) : X.w026923 g X.D :=
  ⟨X.vertical, w744220 X, fun a i => by
    rw [X.dual]
    exact w325184 _ (w055140 hX i) _⟩

private theorem w149056 (expansion : w306177) (X : w289150) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (w337109 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (w573381 : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := w573381.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have w802162 := hs.subset_span_extend hst
  have w148642 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have w250137 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact w687410 expansion X (w337109 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have w811978 : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using w811978
  have w714195 : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (w573381.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    w148642.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => w250137 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [w714195]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (w802162 (Or.inr hy))

private theorem w943615 (expansion : w306177) (X : w289150) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (w477261 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, w477261]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have w354342 : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [w354342 k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : w289150} (ε : w289150.v938478 X X')

private theorem w264858 (ext : w850248.w469660) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem w595847 (ext : w850248.w469660) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [w264858 ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem w309816 (ext : w850248.w469660) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [w264858 ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem v410486 (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, w391892, Derivation.smul_apply, smul_eq_mul]

private theorem w340871 (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [v410486]
  simp [X'.vertical _ x hx]

private theorem v205547 (expansion : w306177) (ext : w850248.w469660) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [v410486]
  simp_rw [w595847 ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem w891114 (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [v410486]
  simp [X'.dual]

private theorem w393152 (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [v410486]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem w787926 (expansion : w306177) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem w089404 (w : Option Nat.Primes) : w440787 w 1 = 1 := by
  cases w <;> simp [w440787]

private theorem w324144 (x : ℚ) : 0 ≤ ht x := by
  unfold w351061.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem w594278 {Y : w289150} {g e e' : ℕ} {J : ℝ} (h : Y.w131981 g e J) (he : e' ≤ e) :
    Y.w131981 g e' J := by
  obtain ⟨hs, hT, ⟨w513829, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) w513829, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (w968506 hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (w324144 _)

private abbrev w710589 : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def w984797 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ w710589 ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def w521563 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ w710589 ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (w984797 ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem w977519 : w985666 := by
  intro expansion ext w743221 G G' hGG' w727006 w406510 w412403 quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' w966046
    w759730 hΦ w763155 w420520 w573381 hv' hP
  classical
  have hG : w767388 G := hGG'.1
  have w912953 : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.w131981 g (G g) J := w594278 w966046 (w912953 g)
  have hX' : X'.w131981 g' (G g') J := w594278 w759730 (w912953 g')
  obtain ⟨μ, _, ι, hli, w477261⟩ := w149056 expansion X w573381.1 w573381.2.1
  have w144094 : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [w573381.1 a, X.vertical _]
  have w259855 : X.w026923 g (Sum.elim v (X.D ∘ ι)) := ⟨w144094, hli, by
    rintro (a | b) i
    · exact w573381.2.2 a i
    · show w854558 g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact w325184 _ (w055140 hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => v205547 ε expansion ext (w573381.1 a) y
  have f1 : ∀ a y, w521563 ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : w710589 ε) y, w521563 ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    w309816 ε ext i.2 y
  have w207706 : ∀ b y, w521563 ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    w595847 ε ext (ι b) y
  have w823301 : ∀ k, ∀ x ∈ X'.κ, w521563 ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [w340871 ε _, X'.vertical _, X'.vertical _]
  have w809237 : LinearIndependent X'.K (w521563 ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : w710589 ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, w521563 ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => w393152 ε (v a) i.2
      have e2 : ∀ k : w710589 ε, w521563 ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have w694113 : ∀ b, w521563 ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [w391892, Fintype.sum_sum_type, e1, e2, w694113] using h
    have w220781 : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine w943615 expansion X ε.j _ hli w144094 w477261 _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, w391892, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have w456038 : ∑ a, c (.inl (.inl a)) * w521563 ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have w475049 : ∑ i, c (.inl (.inr i)) * w521563 ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have w303567 : ∑ b, c (.inr b) * w521563 ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [w207706]
      rw [w456038, w475049, w303567, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun w220781 (.inl a)
    · exact hnew i
    · exact congrFun w220781 (.inr b)
  have w327525 : ∀ k i, w854558 g' X'.y (w521563 ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show w854558 g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [w891114]
        exact w968506 (ε.size g _ (w573381.2.2 a l)) hgg'
      · push_neg at hi
        rw [w393152 ε _ hi]
        exact w568469 _ (w055140 hX'.1 i)
    · show w854558 g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact w325184 _ (w055140 hX'.1 i) _
    · show w854558 g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact w325184 _ (w055140 hX'.1 i) _
  have w775964 : X'.w026923 g' (w521563 ε v ι) := ⟨w823301, w809237, w327525⟩
  have w041695 : X'.w026923 g' (w984797 ε v) :=
    ⟨fun k => w823301 (.inl k), w809237.comp Sum.inl Sum.inl_injective, fun k => w327525 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (w984797 ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : w710589 ε => X'.D i.1) := by
        refine w787926 ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => w340871 ε (v a) x hx
          simp [w391892, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, w391892, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : w710589 ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (w984797 ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (w984797 ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨w340871 ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [w309816 ε ext i.2]
        simp
  have w578794 : Submodule.span X'.K (Set.range (w521563 ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact w687410 expansion X' (w823301 k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have w785565 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [w477261]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 w785565
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => w521563 ε v ι (.inl (.inl a))) fun b => w521563 ε v ι (.inr b)
        have w974735 : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, w207706 b y]
        have w168620 : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [w823301 (.inl (.inl a)), w823301 (.inr b)]
        have w605934 : ∀ k, up k ∈ Submodule.span X'.K (Set.range (w521563 ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : w710589 ε => X'.D i.1) := by
          refine w787926 ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => w168620 k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, w595847 ε ext, w391892, ← hF,
              w391892]
            simp [w974735, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : w710589 ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (w521563 ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (w521563 ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (w605934 k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨w508700, w606706, -, w106091⟩ := w412403 X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ w259855
  obtain ⟨w929566, w494443, -, -⟩ := w412403 X E Φ g (Fin r) v J hX hΦ w573381
  obtain ⟨w266015, w660528, -, w822434⟩ := w412403 X' E Φ' g' _ (w984797 ε v) J hX' w763155 w041695
  obtain ⟨w067258, w935347, -, w704715⟩ := w412403 X' E Φ' g' _ (w521563 ε v ι) J hX' w763155 w775964
  have w780481 : X.w907786 E Φ X.D = X.w907786 E Φ (Sum.elim v (X.D ∘ ι)) :=
    w106091 (Fin X.s) X.D (w092575 X hX.1) w477261.symm
  have w421563 : X'.w907786 E Φ' v' = X'.w907786 E Φ' (w984797 ε v) := w822434 (Fin r') v' hv' hS2
  have w229713 : X'.w907786 E Φ' X'.D = X'.w907786 E Φ' (w521563 ε v ι) :=
    w704715 (Fin X'.s) X'.D (w092575 X' hX'.1) w578794.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : w854558 g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (w968506 hxs (hG.v269580 g).le)
    let B : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : w854558 (G g) X.y x⁻¹ := (w727006.1 B g x x hxs hxs).2.2.2.1
    have w983910 : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have w107972 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := v939105 X.z hxA w983910
      rw [mul_inv_cancel₀ hx0, v511997, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, w107972, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((w406510 X g _ _ hX.1 w259855).2.1 k x hxs)
    exact (v834441 X.z X.isLocal hk hxA w107972).1
  set w856897 := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ w710589 ε) + card μ with w815254
  have hloc : ∀ w, X.w497895 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.w497895 E Φ' (w984797 ε v) w ≤
      w542240 (v485645 w) (G w856897) * (X'.w497895 E Φ' (w521563 ε v ι) w * X.w497895 E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.w806907 E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ w710589 ε) ⊕ μ → ℚ :=
      fun f => if X'.w806907 E w f then X'.row (w521563 ε v ι) f else 0
    let m : Fin r → Fin r ⊕ w710589 ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have w264725 : ∀ f : ↥Φ, X'.w806907 E w (ε.j f) ↔ X.w806907 E w f := fun f => by
      unfold w289150.w806907
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have w908846 : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ w710589 ε) μ ℚ (v485645 w) A A'
      (fun f => ⟨ε.j f, w420520 f f.2⟩) m (w508700 w).1 (w067258 w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.w806907 E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.w806907 E w f then X'.row (w984797 ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.w806907 E w f
      · rw [if_pos ((w264725 f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := w908846 f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [w289150.row, f1, m] using h1
        · simp [w289150.row, f2, m, v767216]
      · rw [if_neg (mt (w264725 f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.w806907 E w f
      · rw [if_pos ((w264725 f).2 hf), if_pos hf]
        have h1 := w908846 f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [w289150.row, w207706] using h1
      · rw [if_neg (mt (w264725 f).1 hf), if_neg hf]
        rfl
  obtain ⟨w741467, hsa⟩ := w439130.V.w564828.v131027.w913547.w263103 (fun w => (w508700 w).1) (fun w => (w266015 w).1) w606706 w660528
  obtain ⟨hfa', w861954⟩ := w439130.V.w564828.v131027.w913547.w263103 (fun w => (w067258 w).1) (fun w => (w929566 w).1) w935347 w494443
  have hsum := w743221
    (fun w => X.w497895 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.w497895 E Φ' (w984797 ε v) w)
    (fun w => X'.w497895 E Φ' (w521563 ε v ι) w * X.w497895 E Φ v w) 0 (G w856897) 0 1 one_ne_zero w741467 hfa'
    fun w => ⟨mul_pos (w508700 w).1 (w266015 w).1, mul_pos (w067258 w).1 (w929566 w).1, by
      rw [w089404, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.w907786 E Φ (Sum.elim v (X.D ∘ ι)) + X'.w907786 E Φ' (w984797 ε v) ≤
      X'.w907786 E Φ' (w521563 ε v ι) + X.w907786 E Φ v + G w856897 := by
    rw [hsa, w861954] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have w962919 := (w406510 X g _ _ hX.1 w259855).1
  have w135223 := (w406510 X' g' _ _ hX'.1 w041695).1
  have hs := w907306 hX.1
  have hs' := w907306 hX'.1
  have w140745 : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have w440249 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact w763155.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at w962919
  have w729679 : w856897 ≤ 4 * g' := by
    rw [w815254, Fintype.card_fin]
    omega
  have hN : (G w856897 : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.v904578 (by have := hG.w397981 g'; omega) (hG.w016201 2 g')
    have h5 : G w856897 ≤ G^[4] g' := (hG.1 w729679).trans (hG.v073861 h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.w907786 E Φ X.D - X.w907786 E Φ v ≤ X'.w907786 E Φ' X'.D - X'.w907786 E Φ' v' + G' g'
  rw [w780481, w229713, w421563]
  linarith

end w439130.V.w214750.v131027
