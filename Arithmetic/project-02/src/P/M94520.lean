module
public import P.M28797
public import P.M67201
public import P.M14860
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655

namespace w587467

theorem w989949 {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    v231767 e (c • x) (fun i => c ^ e * t i) V = v231767 e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold v231767
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem w767303 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.w166049 z = 0 := by
  unfold w473788.w166049
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro w573381
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := w573381 o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem w104209 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w921950 {K F τ : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, w104209]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [w439130.V.v294081.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, w104209]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [w439130.V.v294081.val, dif_pos (ht i)])

theorem w692447 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := w513829.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, w453135, hsum, -⟩ := w174552 G hG
  obtain ⟨hlt', -, -, w412329, hsum', -, -, -, w839934, -⟩ := w174552 G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.w464388 x).trans (w513829.2 x)
  have w510456 : ∀ x, G' x ≤ G'' x := fun x => (hG'.w464388 x).trans (hJ'.2 x)
  have w571671 : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have w944241 : d ≤ G^[30] M := (Nat.le_add_left d m).trans (w453135 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ w453135 5 30 m M (by norm_num) hmM
  have w780697 : G^[4] m ≤ G^[30] M := w453135 4 30 m M (by norm_num) hmM
  have w991243 : G^[30] M ≤ G^[31] M := w453135 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 w780697).2.1
  have p2 := (hsum 31 M _ _ p1 w991243).2.1
  have s1 := (hsum 30 M _ _ w780697 w944241).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have w787230 : m ≤ G' g := (w453135 0 50 m m (by norm_num) le_rfl).trans hm
  have w967500 : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (w787230.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((w412329 35 99 y y (by norm_num) le_rfl).trans (by simpa using w839934 1 (by norm_num) y)).trans (hJ'.2 y)
  have w723505 : G^[4] m ≤ G^[50] m := w453135 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (w453135 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((w453135 5 50 m m (by norm_num) le_rfl).trans hm).trans (w510456 g)
  · refine tot.trans ((w571671 33 M).trans (((w412329 33 33 M _ le_rfl w967500).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem w730385 {S : w192698} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.w534570 g θ) : S.w534570 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, w611074, w741145⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, w611074.mono h, w741145⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem w721313 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : v992012 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem w002415 {g : ℕ} {σ : Type} : v992012 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem w904455 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (w607049.w809924 θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [w607049.w809924]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem w970107 {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (w607049.w809924 θ q) = w607049.w809924 (f θ) q := by
  rw [w607049.w809924, w607049.w809924]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem w825432 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') (hT : v483322 G)
    (w190408 : w215539) (w932139 : w301977 G G') (w707638 : w403482 G) (w378007 : w398376 G)
    (w602375 : w635549 G) (w569163 : w952844 G) (hDE : w821079 G) (w755951 : w121545 G) (S : w192698)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.v079265 o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (w619246 : ∀ i, v686540 g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.w402805 o x) (w689345 : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    v231767 e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        w300917 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : w767388 G := w513829.1
  obtain ⟨hlt, -, -, w453135, hsum, -⟩ := w174552 G hG
  set w274113 : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with w833017
  have w221927 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval w274113 p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have w316178 : S.ω.w402805 o w274113 := ⟨hx.1, by simp [w274113, hx.2.1], fun i => by rw [w221927, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, w787230, hξ, -, hbasis, w337828, hspec, w132038⟩ :=
    w842550.w438013 hG w932139 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) w316178
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨w101355, w863048⟩ : ∃ w101355 : S.G.v294081 Ω, w101355.v753664 ξ :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have w898539 : S.w534570 m θ := w730385 hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := w378007 S m θ w898539 Ω w101355 o ξ T ⟨hξ, w863048, hbasis.1, w337828⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, w005195, φ, Φ, U, T', w613273, w095346, w564164, w285404, w579075, w094539, hcases⟩ :=
    w840643 hG hT w190408 S hΛ (w730385 (hlt m).le w898539) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have w206880 : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨w618864, w624352, hchain⟩ := w692447 w513829 hJ' hgm (d := finrank ℚ F) w787230
  rw [← w206880] at w618864 w624352 hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have w275716 : G m ≤ g₁ := by rw [w206880]; exact w453135 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with w591657
  set w943003 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with w250183
  set w216723 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) w274113 with w128711
  have w204265 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w216723 h = algebraMap F S.E (aeval w943003 h) := by
    intro h
    rw [w104209]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : w309589 S.E W w216723 := by
    have h := w842550.w214918 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have w784753 : w440010 W w943003 := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, w204265] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have w822371 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[50] m) h → aeval W h ≠ 0 →
      aeval w943003 h ≠ 0 := fun h hb hW h0 => w132038 h hb hW (by rw [w204265, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) w005195 with w381514
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G m) a ∧ v992012 (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, w721313 _ hm1, w002415, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.w041821 i b).2
    · exact ⟨X (some l), 1, w721313 _ hm1, w002415, by simp, by simp [w, w564164, W]⟩
  choose w342685 w477336 hqa hqb w076740 w521305 using hquot
  set w518276 : γ ⊕ Fin (S.r + 1) → F := fun q => aeval w943003 (w342685 q) / aeval w943003 (w477336 q) with w921383
  have w732888 : ∀ q, aeval w943003 (w477336 q) ≠ 0 := fun q =>
    w822371 _ ((hqb q).mono (w453135 1 50 m m (by norm_num) le_rfl)) (w076740 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → w518276 q = aeval w943003 t := by
    intro q t ht
    have h0 := w784753 (w477336 q * t - w342685 q) (by rw [map_sub, map_mul, ← ht, w521305, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval w943003 (w342685 q) / aeval w943003 (w477336 q) = aeval w943003 t
    rw [← h0, mul_div_cancel_left₀ _ (w732888 q)]
  have w694965 : v178736 fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', w681963⟩ := S.homogeneous i
    exact ⟨e', w681963.map f⟩
  have w827815 : ∀ b, (S.ω.v288993 f).Λ b = ∅ := hΛ
  have w179552 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := w613273.2.1
    omega
  let E' : w198150 := { K := K', τ := U ⊕ T', y := w970900 c U w005195 T', indep := w613273.2.2.2.2.1 }
  have w977455 : E'.w889322 (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (w579075 j).mono (hlt g₁).le
      · exact (w613273.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, w513270, w376021, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w w977455 w094539
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← w104209 φ w h]
    exact (map_ne_zero φ).2 w376021
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have w727708 : G (G g₁) = G^[6] m := by rw [w206880]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := w453135 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← w206880]; omega).trans
        (w453135 4 7 m m (by norm_num) le_rfl)
    have w747348 := (hsum 6 m _ _ a1 (w727708 ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have w583709 := (hsum 7 m _ _ w747348 a3).1
    exact (hsum 8 m _ _ w583709 w583709).2.2.2.2.2.trans (w453135 9 50 m m (by norm_num) le_rfl)
  have w561215 : aeval w518276 h ≠ 0 := by
    have h1 := w842550.w707602 hG hM W w216723 w132038 w342685 w477336 (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) w076740 w521305 h w513270 hφw
    have e : (fun j => aeval w216723 (w342685 j) / aeval w216723 (w477336 j)) = fun j => algebraMap F S.E (w518276 j) := by
      funext j
      simp only [w518276, w204265, map_div₀]
    rw [e, ← w104209 (algebraMap F S.E) w518276 h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, w056385, -, -, w692660, -⟩ := w842550.w869573 W w216723 hWx w342685 w477336
    (fun q => φ (w q)) (fun q => by rw [w204265]; exact (map_ne_zero _).2 (w732888 q)) w521305 (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have w599196 : w440010 w w518276 := by
    have h1 := w842550.w068481 A ψ (fun q => φ (w q)) w056385 w518276 fun q => by
      rw [w692660 q, w204265, w204265, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← w104209 φ w p, hp, map_zero])
  obtain ⟨z', w799057, w107972⟩ := hz F w518276 w599196 w561215
  have w577378 : ∀ l, z'.val (w005195 l) = x l := fun l => by
    rw [show w005195 l = w (Sum.inr l) from rfl, w107972, hcons (Sum.inr l) (X (some l)) (by simp [w, w564164, W])]
    simp [w943003]
  have w402597 : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← w095346, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, w107972,
      hcons (Sum.inl j₀) (X none) (by simp [w, w095346, w285404, W])]
    simp [w943003]
  have w672990 : ∀ q, w q ∈ z'.A := fun q => (w799057 _ (w977455.2.2 q)).1
  have w333519 : ∀ i, z'.val (aeval w005195 (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := w619246 i
    rw [← hq, w970107, w904455, w904455]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) w005195) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, w095346]
    rw [e, w921950 z' _ (fun o => by
      cases o with
      | none => exact w672990 (Sum.inl j₀)
      | some l => exact w672990 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, w095346])).trans w402597
    | some l => exact w577378 l
  have w136777 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval w005195 (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [w285404]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, w564164]
  have w866425 : ∃ i, aeval w005195 (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := w689345
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← w136777, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, w221927] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have w692249 : ∀ i, w470579 g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, w277753, hq⟩ := w619246 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (w277753.rename _).mono w618864, ?_⟩
    rw [← hq, w970107, aeval_rename, w607049.w809924]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [w095346])
  have w214820 := w473788.w705280 w190408 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o w005195
    Φ.w821796
  have w194282 := w473788.w118227 w694965 Φ w827815 (fun i => ⟨e, (hσ i).map f⟩) w866425
  have key := w755951 g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) w694965 (S.ω.v288993 f) K' o w005195 Φ U T' w613273 w214820 ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans w618864) w692249 w194282 F z' w799057 V
  have hxv : (fun l => z'.val (w005195 l)) = x := funext w577378
  have w346909 : (fun i => z'.val (aeval w005195 (map f (σ i)))) = fun i => aeval x (σ i) := funext w333519
  rw [hxv, w346909] at key
  unfold w473788.w496685 at key
  rw [w767303 _ w827815, zero_add] at key
  have w534712 : G m ≤ G^[5] m := w453135 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, w107972]
    exact w722365 hG hT w707638 w602375 w569163 S hΛ w898539 K o₁ ζ hgen Γ F x w784753 w822371 (φ (w (Sum.inl j))) (hcases j)
      (w342685 _) (w477336 _) ((hqa _).mono w534712) ((hqb _).mono w534712) (w076740 _) (w521305 _)
  set d := finrank ℚ F with hd
  set w435135 := 1 + Real.log |(discr F : ℝ)| with w859586
  set B := (G^[30] (m + d) : ℝ) with w332491
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w831488 : 0 ≤ w435135 := by linarith
  have w619914 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have w767044 : 0 ≤ logHeight x := logHeight_nonneg x
  have w559366 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have w482950 : 0 ≤ B * w435135 := mul_nonneg (Nat.cast_nonneg _) w831488
  have w662413 : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * w435135) := by
    calc _ ≤ ∑ _j : γ, B * w435135 := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * w435135) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right w559366 w482950
  have w939040 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right w618864 1)
  have t1 := mul_le_mul_of_nonneg_right w939040 w767044
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast w624352) w619914
  have w823203 : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * w435135)) :=
    mul_le_mul_of_nonneg_left w662413 (Nat.cast_nonneg _)
  have w325947 : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [w332491]
    exact_mod_cast hchain
  have w748634 := mul_le_mul_of_nonneg_right w325947 w831488
  have w033666 : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * w435135 = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * w435135)) + G (g₁ + d) * w435135 := by ring
  unfold w300917
  linarith [key, t1, t2, w823203, w748634, w033666]

end w587467

open w587467 in
theorem w505608 : w587467 := by
  intro w190408 G G' G'' w513829 hJ' hT w932139 w707638 w378007 w602375 w569163 hDE w755951 g k _ _ θ r ι _ ρ hρ ω G₀ w217862 w005232 hΛ hsize w451795 K _ _ o
    ζ hgen ι' _ σ e hσ hcard w619246 F _ _ _ z w333658 hzρ w305231 V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact w333658 (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with w099048
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => w883088.w465852 hp _ _
  have w543004 : v231767 e z (fun i => aeval z (σ i)) V = v231767 e x (fun i => aeval x (σ i)) V := by
    have h := w989949 e x (fun i => aeval x (σ i)) hb V
    simp only [w099048, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [w543004, ← hh]
  have hx : ω.w402805 b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', w681963⟩ := hρ i
    rw [hxs w681963, hzρ i, mul_zero]⟩
  have w689345 : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := w305231
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact w825432 w513829 hJ' hT w190408 w932139 w707638 w378007 w602375 w569163 hDE w755951
    ⟨k, r, ι, ρ, hρ, ω, G₀, w217862, w005232, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, w451795⟩ K o ζ hgen hσ hcard w619246 F
    x hx w689345 V

end w387988.w430892
