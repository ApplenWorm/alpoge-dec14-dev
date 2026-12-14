import P.M47081
import P.M94398

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436.w116567
open w581521 w581521.L Matrix Finset w399838.w060607
open w581521.Top.U hiding w943200
open w581521.W (w039537)
section
open Complex w581521.Lie
theorem v653279 : w926315 := by
  rintro n m L L' α J J' E r A U P h w513829 ne _ rfl
  have b : ∀ x y, w059037 L' ℂ (w246276 ℂ α *ᵥ x) (w246276 ℂ α *ᵥ y) = w246276 ℂ α *ᵥ w059037 L ℂ x y := fun x y => ((w949582.v508012 ℂ h).w059037 x y).symm
  have j : ∀ y, w059037 L' ℂ (v337716 J') (w246276 ℂ α *ᵥ y) = w246276 ℂ α *ᵥ w059037 L ℂ (v337716 J) y := fun y => by
    have q : w246276 ℂ α = (w343542 α).map ofRealHom := Matrix.ext fun _ _ => by simp [w246276, w343542]
    have := congrArg (fun M => M.map ofRealHom) w513829
    simp only [Matrix.map_mul, ← q] at this
    rw [w059037, w059037, mulVec_mulVec, mulVec_mulVec, w108612, w108612]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : w295602 n ℂ, (∀ k, v k ∈ E) → ∀ k, (w246276 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (w246276 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => w246276 ℂ α *ᵥ P.e i, fun i => w246276 ℂ α *ᵥ P.f i, P.c, P.μ, P.w133764, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [v512875, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [v458770, j, P.w375690, mulVec_smul]
  · rw [b, b, v458770, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (w590988 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (v458770 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (v458770 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [v458770, b]
    exact P.w001567 _ (c W a) u σ k l
  · simp only [v458770, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem v857391 {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem w683317 (D : w063846) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : w148367 m) (p : _), w063846.v463352 ⟨m, L, w343542 β' *ᵥ D.y₀, p⟩ D β ∧ D.v463352 ⟨m, L, _, p⟩ β' ∧ w039537 β (w343542 β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.w943200 L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : w295602 m ℚ →ₗ[ℚ] w427199 m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, w512220, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, w758509, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : w295602 m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : w148367 m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, w605519, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, w343292, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.w943200 D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.w943200 L D.L β' β := ⟨a, fun x => by rw [s, u], s1.w168457⟩
  have e : w343542 β *ᵥ w343542 β' *ᵥ D.y₀ = D.y₀ := (s2.v508012 ℝ).v361912 _
  have d := (v857391 b).2.antisymm (v857391 a).2
  have q := (s1.v508012 ℝ).v749107 D.mem
  exact ⟨L, q, ⟨(v857391 b).1, d, Top.U.w943200.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(v857391 a).1, d.symm, Top.U.w943200.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem w277309 {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : w123946 R x) : |z| ≤ R := w309205 (w661304 (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem v325187 (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : w013658 F) (b : w524132 R) (c : n ≤ R)
include l b c
theorem co {J : w295602 n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, w734571 R (J (Pi.single a 1))) {x} (s : w734571 R (J x)) : w734571 (F R) x := by
  have e : ∀ x : w295602 n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (v325187 c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem w145165 {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : w943200 R M) {x} (s : w734571 R (M *ᵥ x)) : w734571 (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (v325187 c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem w007336 {L : w148367 n} (s : w812906 R L) {J} (p : J ∈ w715738 L) {w} (h : w943200 R (ad L ℂ w)) : w734571 (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact w145165 l s.1 s.2.1 (fun x y q => w304938 p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => w511838 (s.2.2 _ _ _) (w583709 s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : w961495 F G) (bs : w228005 F) : w243048 G := by
  intro D R k N j v b hk hN w842588 w059037 sp w942729 Λ
  have g := h.1
  let J : w295602 D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have w997307 : Function.Injective J := fun x y e => w842588 (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, w131807⟩ := bs (F R) _ (J '' Set.range v) (w774495 g b) ((Fintype.card_prod _ _).trans_le ((v904578 (v325187 hk) (v325187 hk)).trans
    (w578259 g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact w758391 (w942729 a _ _) (w389279 g R))
  have w768235 : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 w780697 using fun i => w768235.le (B i).2
  have w609610 : ∀ x ∈ Λ, ∃ z : w295602 m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, w768235.ge ⟨x, p, rfl⟩⟩, w997307 (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, w768235.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (w780697 i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext w780697 : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (w609610 x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, w943200 (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, w943200 (F (F (F^[t] R))) (j x) → w734571 (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', w734571 (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := w244288 g b t
    have w := (w389279 g (F^[t] R)).trans (w389279 g _)
    have kt := v325187 (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (w774495 g (w774495 g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (w997307.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => w758391 (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [w059037]; exact w639463 g (w774495 g c) (w047662 g c kt (s i) (s i') p p') (w047662 g c kt (s i') (s i) p p')
  have s0 : ∀ i, w943200 (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (w123946 _) (congrFun (w780697 i) (p, q))).mpr (w131807 i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, w583709 (w244288 g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := w609610 _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (w414567 _).trans (w578259 (F := F) g (w244288 g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.v783589.w085240 _ _ (w174985 (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have w485701 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ w485701, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ w485701, a']
  have s1 : ∀ i, w943200 (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact w063907 (F := F) g (w244288 g b 6) (w511838 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (w583709 (w244288 g b 6))) (w758391 (s0 i p q) (up g R 2 6))
  obtain ⟨w456038, w475049⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, w674330, w399631, y, -, hc⟩ := w683317 D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, w758509, mulVec_smul, inv_smul_smul₀ w485701, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ w485701,
      mul_inv_cancel_left₀ w485701] using d2 i k i'
  refine ⟨_, _, _, w674330, w399631, a1, y, w812906.mono (h.v858917 R 10) ⟨w244288 g b _, hm.trans (up g R 2 10), fun i k i' => w277309 (hc i k i') (w475049 i i' k)⟩,
    fun x q => (w456038 x (q.mono (up g R 0 9))).mono (h.v858917 R 10), fun i => (s1 i).mono (h.v858917 R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨w609610 x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end w399838.w424436.w116567
