module
public import P.M24853
public import P.M42907
public import P.M83650
public import P.M35990
public import P.M11215
public import P.M65899
public import P.M13364
public import P.M80869
public import P.M79188
public import P.M00097
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944
open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655

private theorem w104209 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w803655 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : w854558 e w x) : w854558 e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← w104209, he, map_zero]

private theorem w568469 {τ R : Type} [CommRing R] (v : τ → R) : w854558 1 v 0 :=
  ⟨X none, X_ne_zero _, (w951798 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem w722959 {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : v992012 e H) : w854558 (e + 1) v (aeval v H) := by
  have hX : v992012 e (X none : MvPolynomial (Option τ) ℤ) :=
    (w951798 (Option τ) τ 1 e (X none) 0).1 he ((w951798 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : v992012 e (-(rename some H)) :=
    (w951798 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((w951798 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (w951798 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem w326829 {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : w913216 e w x) : w913216 e' w x := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  exact ⟨a, b, (w951798 _ ℤ _ _ a a).1 h ha, (w951798 _ ℤ _ _ b b).1 h hb, w055743, hab⟩

private theorem w568280 {K F σ : Type} [Field K] [Field F] (z : v294081 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      w793169.w557432 z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [w793169.v854966 z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [w793169.v939105 z hp.1 (hx i), hp.2]⟩

private def w808663 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : v294081 K F) : v294081 L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem w666204 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : v294081 K F) (x : L) :
    (w808663 φ z).val x = z.val (φ x) := by
  unfold v294081.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (w808663 φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (w808663 φ z).A from h), dif_neg h]

private theorem w286171 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have w573381 : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have w022884 : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have w209319 : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have w728137 := NumberField.prod_abs_eq_one hq
  rw [w022884] at w728137
  have h := congrArg Real.log w728137
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (w573381 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [w209319]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (w573381 v) _).ne'

theorem w912354 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (hT : v483322 G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.w534570 g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, w854558 (G^[20] g) (w970900 c U ξ T) (y f m)) (w758730 : ∀ f, w432388 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : v294081 K F) (hz : w451606 (G' g) (w970900 c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    w449595 (fun f => z.val (w432388 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := w793169.w778057 (k := k) (K := K)
  have hG : w767388 G := w513829.1
  have w384032 := w174552 G hG
  have w922230 : ∀ b, G^[99] b ≤ G' b := ((w384032.2.2.2.2.2.2.2.2.2.2 0 G' w513829).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := w384032.2.2.2.1
  have w424931 : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(w384032.2.2.2.2.1 i b x y hx hy).1, (w384032.2.2.2.2.1 i b x y hx hy).2.1⟩
  have w547274 : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have w619423 : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (w384032.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (w922230 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : v074912.v602443 G := hT.1
  have hind : AlgebraicIndependent ℚ (w970900 c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := v249888.w436080 hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have w351038 : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply w758730 f
    unfold w432388
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have w458363 : ∀ j, w854558 g (w970900 c U ξ T) (algebraMap k K (c j)) := w615998.w319448 hΦ
  have w272600 : ∀ i l, w854558 g (w970900 c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have w240261 : ∀ i, w854558 (G^[27] g) (w970900 c U ξ T) (v249888.v157218 c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact w615998.w968506 (w547274 27 g) (w458363 j)
    · exact w615998.w968506 (w547274 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact w615998.w968506 (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (v249888.v185394 γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (w424931 20 g _ _ hY ((hng.trans (w547274 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (w424931 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (w547274 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (w619423 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (w424931 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (v249888.v185394 γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [v249888.v185394]
    omega
  obtain ⟨P, w886509, emb, e, u, σ, w246726, w982678, w637352, w806241, w244452, hquot, hframe, w083319⟩ :=
    v249888.w149267 hL hG hn hind y hy0 hm w240261
  set g₀ := G (G^[27] g) with hg₀
  have w015570 : g₀ = G^[28] g := hsucc 27 g
  have w761180 : G g₀ = G^[29] g := by rw [w015570, hsucc]
  have w641742 : 1 ≤ g₀ := w015570 ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (w619423 28 g (by omega))
  have w417284 : G g₀ + 1 ≤ G^[30] g := w761180 ▸ (w424931 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (w619423 29 g (by omega)))).1
  have w799057 : ∀ x, w854558 (G^[30] g) (w970900 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (w615998.w968506 (hG' 30 (by omega) g) hx)
  have w057364 : ∀ a, w970900 c U ξ T a ∈ z.A := by
    intro a
    have h := w722959 (w970900 c U ξ T) le_rfl ((w951798 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (w799057 _ (w615998.w968506 ((by norm_num : 2 ≤ 10 ^ 9).trans (w619423 30 g (by omega))) h)).1
  have w509323 : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans w015570.ge)
  have w037491 : ∀ f s, w913216 g₀ P.x (u f s) := fun f s => w326829 w641742 (hquot f s)
  have w946225 : ∀ f, P.w965591 (u f) ≠ 0 := fun f h0 => w758730 f (by rw [w083319 f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, w966826, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P w886509 Y u w982678 w637352 w509323 w037491 w946225
  have w616323 : ∀ x, (w808663 emb z).val x = z.val (emb x) := w666204 emb z
  have w051176 : ∀ f ∈ 𝒢, f ∈ (w808663 emb z).A := by
    intro f hf
    have h1 := w803655 emb (w966826.2 f hf)
    have h2 : emb ∘ (P.x ∘ w886509) = w970900 c U ξ T ∘ e := funext w806241
    rw [h2] at h1
    have h3 := v249888.w446235 e.symm h1
    have h4 : (w970900 c U ξ T ∘ e) ∘ e.symm = w970900 c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (w799057 _ (w615998.w968506 (w761180 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (w808663 emb z) w051176 with hex | hsum
  · exfalso
    obtain ⟨H, w152520, w954584, w387121⟩ := hex
    have w231329 : rename e H ≠ 0 := fun h => w152520 (rename_injective e e.injective (by rw [h, map_zero]))
    have w605535 : v992012 (G g₀) (rename e H) := (w951798 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 w954584 e
    have w990265 : (fun a => z.val (w970900 c U ξ T a)) ∘ e = fun i => (w808663 emb z).val (P.x (w886509 i)) := by
      funext i
      simp only [Function.comp_apply, w616323, w806241]
    have w579418 : aeval (fun a => z.val (w970900 c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, w990265, w387121]
    have w713276 : aeval (w970900 c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply w231329
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := w722959 (w970900 c U ξ T) (w641742.trans (w547274 1 g₀)) w605535
    have hd := w799057 _ (w615998.w968506 w417284 hsz')
    apply hd.2 w713276
    rw [(w568280 z _ w057364 _).2]
    exact w579418
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : w805659.w210951 G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set w719490 := ∏ j : U, algebraMap k K (c j) with hPc
  have w503462 : δ * w719490 ≠ 0 := by
    intro h0
    apply w758730 (a v₀)
    rw [w083319, h0, zero_mul]
  have w782627 : 1 ≤ g := by omega
  have w890316 := hL.2.1 (w615998.w228390 hΦ)
  have w571516 := hL.1 (w615998.w228390 hΦ)
  have w033377 : w854558 (G g) (w970900 c U ξ T) δ :=
    (w890316 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => w272600 i _
  have w140297 : w854558 (G g) (w970900 c U ξ T) w719490 := by
    have h : w854558 (G g) (w970900 c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (w890316 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show w854558 g (w970900 c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact w458363 i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact w615998.w968506 w782627 (w568469 (w970900 c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := w547274 20 g
    omega
  have w451782 : ∀ f, w854558 (G^[24] g) (w970900 c U ξ T) (w432388 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, w854558 (G^[23] g) (w970900 c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have w887369 : (w615998.w228390 hΦ).w889322 (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((w615998.w228390 hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show w854558 (G^[20] g) (w970900 c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact w615998.w968506 (w782627.trans (w547274 20 g)) (w568469 _)
        · exact w615998.w968506 (w547274 20 g) (w272600 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (w615998.w228390 hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) w887369
        (hy f m)
      have hinv := (w571516 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (w571516 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact w615998.w968506 (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have w557112 := (w890316 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (w547274 23 g)) fun m t => hentry m t
    rw [hsucc] at w557112
    exact w557112
  have w102878 : ∀ f, emb (P.w965591 (u f)) = w432388 Φ (y f) * (δ * w719490)⁻¹ := fun f => by
    rw [w083319 f, mul_comm (δ * w719490), mul_assoc, mul_inv_cancel₀ w503462, mul_one]
  have w220036 : ∀ f, w854558 (G^[25] g) (w970900 c U ξ T) (emb (P.w965591 (u f))) := by
    intro f
    rw [w102878 f]
    have h1 := (w571516 (G g) δ w719490 w033377 w140297).2.1
    have h2 := (w571516 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (w571516 (G^[24] g) _ _ (w451782 f) (w615998.w968506 (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have w697083 : ∀ i ≤ 30, ∀ x, w854558 (G^[i] g) (w970900 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => w799057 x (w615998.w968506 (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(w697083 20 (by omega) _ (hy f m)).1, (w697083 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (w697083 0 (by omega) _ (w458363 j)).2 (hind.ne_zero (.inl j))
  have w699849 := w697083 1 (by omega) δ w033377
  have w022129 := w697083 1 (by omega) w719490 w140297
  have w004919 : δ * w719490 ∈ z.A := mul_mem w699849.1 w022129.1
  have w190203 : z.val (δ * w719490) ≠ 0 := by
    rw [w793169.v939105 z w699849.1 w022129.1]
    exact mul_ne_zero (w699849.2 (left_ne_zero_of_mul w503462)) (w022129.2 (right_ne_zero_of_mul w503462))
  have w569935 : ∀ f, emb (P.w965591 (u f)) ∈ z.A ∧ z.val (emb (P.w965591 (u f))) ≠ 0 := fun f =>
    ⟨(w697083 25 (by omega) _ (w220036 f)).1, (w697083 25 (by omega) _ (w220036 f)).2
      fun h0 => w946225 f (w246726 (h0.trans (map_zero emb).symm))⟩
  have w602861 : ∀ f, z.val (w432388 Φ (y f)) =
      z.val (δ * w719490) * (w808663 emb z).val (P.w965591 (u f)) := by
    intro f
    rw [w616323, w083319 f, w793169.v939105 z w004919 (w569935 f).1]
  have hu' : ∀ f s, (w808663 emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [w616323]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have w003307 := v249888.w666461 (fun j : U => z.val (algebraMap k K (c j))) hcU
  have w290844 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * w719490)))).Finite :=
    (FinitePlace.hasFiniteMulSupport w190203).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := w793169.w167799
    (fun f => z.val (w432388 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (w808663 emb z).val (P.w965591 (u f))) (fun f s => (w808663 emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * w719490))))
    (fun w => Real.log (w (z.val (δ * w719490)))) w290844
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) w003307.1
    (fun v => by
      beta_reduce
      rw [w602861, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 w190203).ne'
        (InfinitePlace.pos_iff.2 (by rw [w616323]; exact (w569935 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [w602861, map_mul, Real.log_mul (FinitePlace.pos_iff.2 w190203).ne'
        (FinitePlace.pos_iff.2 (by rw [w616323]; exact (w569935 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((w808663 emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [w616323, hj] at hs⟩
           · exact hA ⟨m, by rwa [w616323, hm] at hs⟩))
  have w728137 := w286171 w190203
  have w002190 : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have w069535 : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have w589385 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have w137697 : w449595 (fun f => z.val (w432388 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      w449595 (fun f => (w808663 emb z).val (P.w965591 (u f))) (fun f s => (w808663 emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := w003307.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * w719490))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * w719490))) = 0 := w728137
    refine h.trans ?_
    rw [add_assoc (w449595 (fun f => (w808663 emb z).val (P.w965591 (u f)))
      (fun f s => (w808663 emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [w589385] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (w449595 (fun f => (w808663 emb z).val (P.w965591 (u f)))
      (fun f s => (w808663 emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have w938824 : z.val (ξ o) = 1 := by
    rw [Φ.w821796.2.1]
    exact w793169.v511997 z
  have w366015 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact w938824.symm
    rw [h]
    exact logHeight_comp_le _ _
  have w120694 : ∑ a', logHeight₁ (z.val (w970900 c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => w366015 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast w351038) w002190
    exact add_le_add w589385 h2
  have w739633 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := w384032.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have w310462 : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := v249888.w688194 hR hind w739633 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (v249888.v157218 c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [v249888.v157218, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => w366015 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => w310462 f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have w700731 : logHeight (fun i => (w808663 emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (w808663 emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => w616323 _
    rw [h]
    exact (w244452 F z).trans hW
  have w140814 : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (w619423 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (w424931 20 g _ _ hY (hng.trans (w547274 20 g))).2
  have w570428 : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (w424931 21 g _ _ n1 le_rfl).2
  have w074350 : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (w424931 22 g _ _ w140814 w570428).1
  have w809400 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (w424931 23 g _ _ ((by omega : r + 1 ≤ g).trans (w547274 23 g)) w074350).2
  have hg1 : g + 1 ≤ G^[24] g := (w384032.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have w888237 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (w424931 24 g _ _ w809400 hg1).2
  have w539055 : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans w015570.ge
  have w892391 : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans w015570.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((w619423 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := w015570.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (w547274 28 _)
    have w915672 := (w424931 28 _ _ _ c1 c2).1
    have w905775 : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl w915672
      rw [hsucc] at h
      exact h
    have w383179 : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (w547274 30 _)
    have w550517 := (w424931 30 _ _ _ w383179 w905775).1
    have w548892 := (w424931 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (w619423 31 _ (by omega))) w550517).2
    exact (w548892 : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have w546845 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := w793169.w466381 F
  have w579870 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have w595136 : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have w453817 : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ w453817 (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one w453817]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have w239152 := mul_le_mul_of_nonneg_left w700731 hα0
  have w354342 : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 w002190
  have t2 := mul_le_mul_of_nonneg_right hα2 w069535
  have w823203 := mul_le_mul_of_nonneg_right hα3 w579870
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have w748634 : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) w069535
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have w874698 : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have w223204 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right w579870 w546845
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end w387988.w430892.w515944
