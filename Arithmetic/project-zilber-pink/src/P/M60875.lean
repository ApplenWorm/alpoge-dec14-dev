import P.M30418
import P.M39966
import P.M80079
import P.M91548

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.LT.A.K
open Matrix w581521.L w581521.Lie Complex Module
open w581521.w209888 (w579530 wt v817048 w831843 w415322 w219048 v212767 w058947)
variable {n : ℕ} {L : w148367 n} {J : w295602 n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : w579530 n K} {a h x y : w295602 n K}
def w715144 : w295602 n K →ₛₗ[τ.toRingHom] w295602 n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem w808959 (x : w295602 n K) : w715144 τ.symm (w715144 τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem w818910 (x : w295602 n K') : w715144 τ (w715144 τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem w413014 : Function.Surjective (w715144 (n := n) τ) := fun x => ⟨_, w818910 τ x⟩
theorem w529716 : w715144 τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← w808959 τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem w868352 (M : w427199 n K) (x : w295602 n K) : w715144 τ (M *ᵥ x) = M.map τ *ᵥ w715144 τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem w013860 (x : w295602 n K) : ad L K' (w715144 τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem w435860 (x y : w295602 n K) : ad L K' (w715144 τ x) *ᵥ w715144 τ y = w715144 τ (ad L K x *ᵥ y) := by rw [w868352, w013860]
theorem w517575 (x y : w295602 n K) : w496529 L (w715144 τ x) (w715144 τ y) = τ (w496529 L x y) :=
  show (τ ∘ x) ⬝ᵥ w825663 L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ w825663 L K *ᵥ y) by simp [w825663, mulVec, dotProduct]
theorem w652440 (m : x ∈ v817048 L h) : w715144 τ x ∈ v817048 L (w715144 τ h) := Submodule.mem_comap.1 (w346857 _ (fun i _ v e => Submodule.mem_comap.2
  (w033576.2 (w399985 (i := i) trivial (by rw [w435860, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (w033576.1 m))
theorem w309521 : w715144 τ x ∈ v817048 L (w715144 τ h) ↔ x ∈ v817048 L h := ⟨fun m => by simpa only [w808959] using w652440 τ.symm m, w652440 τ⟩
theorem w249114.map (e : w249114 L x y) : w249114 L (w715144 τ x) (w715144 τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : w295602 n K →ₗ[K] w427199 m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (w715144 τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (w715144 τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (w715144 τ (c • v)) i j) = c * τ.symm (ρ (w715144 τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, w059037, ← w435860, ← w059037, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure w313887 (ε : w427199 n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : w579530 n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → w496529 L x y = 0) → x = 0
  w085426 : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  w382937 : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : w579530 n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ v817048 L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem w313887.map {ε : w427199 n K} (p : w313887 L U V a ε) : w313887 L (U.comap (w715144 τ.symm)) (V.comap (w715144 τ.symm)) (w715144 τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(w413014 τ).forall, Submodule.mem_comap, w435860, ← w868352 τ ε, w808959, w529716, w517575, w309521, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (w715144 τ)), p.le, p.nd, p.w085426, p.w382937, p.sp (W.comap (w715144 τ))]
theorem w313887.w059037 {ε : w427199 n K} (p : w313887 L U V a ε) (x y : w295602 n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [w605519, ← (p.pr y).2.2, w605519 x, mulVec_neg]
theorem w313887.v080706 {ε : w427199 n K} (p : w313887 L U V a ε) (x y : w295602 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.w059037, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem w313887.v011996 {ε : w427199 n K} (p : w313887 L U V a ε) : v413950 L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def v426013 : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ v817048 L x) ∧ ∃ W : w579530 n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ v817048 L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem v426013.map (o : v426013 L (U.comap (w715144 τ.symm)) (V.comap (w715144 τ.symm)) (w715144 τ a)) : v426013 L U V a := by
  simp only [v426013, (w413014 τ).forall, (w413014 τ).exists, Submodule.mem_comap, w435860, w808959, w529716, w309521] at o
  obtain ⟨x, x1, w838305, w862646, W, w247127, w187560, z, w617143, w020316, w209388⟩ := o
  exact ⟨x, x1, w838305, w862646, W.comap (w715144 τ), w247127, w187560, z, w617143, w020316, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [w013860] at w209388)⟩
variable [CharZero K] [IsAlgClosed K] (w513829 : J ∈ w715738 L)
include w513829
theorem w384713 (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have w022064 : ∀ (w v : w295602 n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    w268214 (h := μ⁻¹ • w) (w399985 (i := 1) one_pos (by rw [w758509, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := w448031 (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, w611040, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => w701478 w513829 (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => w022064 x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, w820623 (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (w022064 w x t z g.symm)
    rw [← neg_eq_zero, ← w519622, w820623 (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem w038729 {ε : w427199 n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (w694113 : w415322 L (LinearMap.range ε.mulVecLin))
    (w845128 : a ∈ LinearMap.range ε.mulVecLin) (H : v212767 L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, w313887 L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ w219048 L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := w856195.1 w694113.prop.2
  obtain ⟨_, ⟨b, w747348, rfl⟩, w382937⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (w760178 L a) : w579530 n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, w915672⟩ := w635027 w513829 b
  have w032096 : ad L K c *ᵥ a = 0 := w063307 w513829 c1 (w820623 w747348.2)
  have w151872 := w172353 w513829 i w747348.1 c1
  obtain ⟨M, m1, w066881⟩ := (w210344 sp).w883369
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ w268332 L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := w776193 w513829 i c2 (w206272 := I ⊓ LinearMap.ker (w760178 L a)) inf_le_left ⟨w151872, w820623 w032096⟩ (fun y f =>
      (w382937 _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (w652621 w513829 (w063307 w513829 c1 (w567354 b)) w915672).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [v511422, w820623 w032096, show ad L K a *ᵥ y = 0 from f.2, w611040, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (w664541 w513829 i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [w405808, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (w006465 m1 (i a) _ (i a y o)), (w066881 y).1⟩), (w066881 y).2, w090977, mulVec_sub, g, w820623 (w063307 w513829 t1.2 w032096)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => w063307 w513829 (k a w845128 (w567354 a) w032096).2
  have q : ∀ x, x ∈ w219048 L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, w820623 (w063307 w513829 f.2 (w820623 w032096))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, w570428⟩ := c2.v308409 0
  simp only [zero_smul, sub_zero] at w570428
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (w694113.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    w856195.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), w151872, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← w570428, f, mulVec_zero],
    fun y f g => w063307 w513829 (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, w820623 (g a
      ((tor a).1 ⟨w845128, Algebra.self_mem_adjoin_singleton K _⟩).1 w032096)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (w513829 : J ∈ w715738 L) {U V : w579530 n ℂ} {a : w295602 n ℂ} {ε : w427199 n ℂ} (p : w313887 L U V a ε)
include w513829 p
theorem w471237 {w : w295602 n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] w295602 n ℂ) (π : w295602 n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = w581521.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = w496529 L (j x) (j y) := by
  letI := LT.w797567 L ℂ
  letI := LT.la L ℂ
  have := w881889 L ℂ w513829
  let G : LieIdeal ℂ (w295602 n ℂ) := ⟨U, fun {x y} => p.v011996 x y⟩
  let π : w295602 n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have w553975 : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have w358770 : ∀ x y, π (w581521.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.v080706 x y)
  have w481399 : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => w205678 w513829 p.v011996 x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, w247127, w579066⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => w553975 x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [w358770]; exact N.lie_mem f) w (show π _ ∈ N by rwa [w553975]) w.2).resolve_left (fun f => w579066 (Subtype.ext f)) x x.2,
    fun f => ne (w481399 (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.w415211 G, U.subtype, π, w553975, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (w660132 L ℂ _ _)⟩
theorem w069397 (σ : w509195) {c : ℂ} (e : c ∈ spectrum ℂ (w581521.ad L ℂ (ε *ᵥ S σ (-I • v337716 J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := w309092.1 e
  have t : ∀ v, B L (-I • v337716 J) (B L (-I • v337716 J) (B L (-I • v337716 J) v)) = B L (-I • v337716 J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [w532108, w532108, w532108, mulVec_mulVec, mulVec_mulVec, ← pow_three' (w581521.ad L ℂ _), w178239 w513829, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [w474321, w233855] at t
  rw [w532108, w532108, w532108, p.v080706, p.v080706, ← p.w059037, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem w182895 (w797567 : w677806) (w457948 : v824674) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : w290982 L J E A ⊤) (cm : w296332 E)
    (w173738 : ¬ Ab A (Set.range P.μ)) {σ₀ : w509195} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ w581521.ad L ℂ a *ᵥ x = 0 ∧ w249114 L (ε *ᵥ S σ (-I • v337716 J)) x) : v426013 L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, w630743, w367541, w030712, w437510⟩ := w471237 w513829 p (ne ⟨0, P.w133764.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective w630743
  have w271445 : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have w466361 : ∀ x, j x ∈ U := fun x => by rw [← w630743 x, w367541]; exact (p.pr _).1
  have w592866 : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (w367541 v).trans ((p.pr v).2.1 f)⟩
  have w358770 : ∀ x y, π (w581521.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [w030712, w367541, w367541, w367541, p.v080706])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ w581521.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (w760178 L a ∘ₗ j), fun {x y} f g =>
    show w581521.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [w030712, (p.w085426 (j x)).2 (j y) (w466361 x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [w030712]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ w581521.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := w331504 (H := H) (fun x f y g => (w271445 _).1 ((w030712 x y).trans ((p.w085426 _).2 _ (w466361 x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := w592866 a p.le.2.2.1
      exact (hH y).2 ((p.w085426 _).1 (by rw [← w030712, ← w030712, f c ((hH c).2 (w567354 _)), map_zero]))
  have w379032 : ∀ x v, v ∈ v062926 x ↔ j v ∈ v817048 L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (v817048 L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (w033576.2 (w399985 (i := i) trivial (by
      rw [← w030712, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← w630743 v]
    exact Submodule.mem_comap.1 (w346857 _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← w630743 x, ← w358770, g, map_smul])))) (w033576.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, w249114 L (ε *ᵥ S σ (-I • v337716 J)) (j x) := fun σ => by
    obtain ⟨x, x1, w838305, w862646⟩ := e σ
    obtain ⟨x, rfl⟩ := w592866 x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, w838305⟩, w862646⟩
  choose x x1 w862646 using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (w581521.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (w581521.ad L ℂ (ε *ᵥ S σ (-I • v337716 J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (w862646 σ).ad]
  choose μ m1 w066881 w894543 using fun σ => v272779 b ⟨x σ, (x1 σ).2⟩ fun c y w253539 f =>
    w069397 w513829 p σ ((sp σ c).1 (w309092.2 ⟨j y, mt (w271445 y).1 w253539, by rw [← w030712, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ v259673 b W := fun σ => ⟨m1 σ, _, x1 σ, w066881 σ⟩
  have red : v035323 H W := by
    refine ⟨fun y f g => (w271445 y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.w382937 _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := w592866 z (p.le.1 z o)
      exact (w437510 y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := w592866 z (p.le.1 z o)
      rw [← w030712, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← w630743 y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := w592866 z (p.le.1 z o)
      rw [Submodule.mem_comap, w630743]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (w379032 z v).2 (g _)⟩
  obtain ⟨y, w223984, w501625, s, s1, s2, w624511, w886459⟩ := w797567 G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := w592866 y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := w309092.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (w309092.2 ⟨_, ne i, by
        rw [← p.v080706, ← w532108, (w692588 P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← w630743 (x _), w367541, p.w059037, ← w367541, w358770, w630743, w894543 _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, w080042⟩ := w097007 b w457948 w
      have w773159 : ∀ u v, (ρ ∘ₗ π) (w581521.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (w358770 u v)).trans (r1 _ _)
      refine w173738 (w881498 P cm (ρ ∘ₗ π) (fun u v => (w773159 u v).symm) (fun i z => ne i ((w367541 _).symm.trans ((w271445 _).2 (r2 _ z)))) u fun σ => ?_)
      have f := w080042 _ (x1 σ).2 _ (w066881 σ) (t _ (nd σ))
      have g := w862646 σ l _ w773159
      rw [← w367541, LinearMap.comp_apply, LinearMap.comp_apply, w630743, w630743] at g
      simpa only [w534253, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 w223984).1, ((hi y).1 w223984).2, fun f => w501625 (Submodule.eq_top_iff'.2 fun v => (w379032 y v).2 (f _ (w466361 v))),
    s.toSubmodule.map j, ?_, ?_, w384713 w513829 ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((w271445 _).1 ((w030712 _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨w466361 v, (w379032 y v).1 (w886459 f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := w592866 u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (w624511 ((hW u).2 f)) v g, w030712 u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, w030712 _ v⟩
end

variable {D : w063846}
open scoped Matrix.Norms.Operator in
theorem w153452 {Z : w295602 D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : w295602 D.n ℂ) : w249114 D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : w059037 D.L ℂ Z (w059037 D.L ℂ Z (w059037 D.L ℂ Z v)) = 0 := by
    rw [w059037, w059037, w059037, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := w064944 (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (w059037 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (w059037 D.L ℂ Z (w059037 D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (w059037 D.L ℂ Z (w059037 D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (w059037 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (w035104 ℂ (ρ Z)), one_mul, w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem w773237 {x y : w295602 D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : w249114 D.L (-I • v337716 y) (-I • v337716 x) := by
  obtain ⟨v, c, rfl⟩ := (w062206 (w915505 b)).1.le ((w770728 b).ge a)
  refine (w458059 (y := -I • (v337716 y + I • w596062 D.L y v)) (h := I • v337716 y) (w624824 le_rfl (by
    rw [w758509, smul_mulVec, mulVec_smul, w567354, smul_zero, smul_zero])) ?_).symm.trans (w458059 (w624824 le_rfl (w567354 _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w399985 (i := 1) one_pos ?_))
    rw [w758509, smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ _ = _ from w916007 c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (w399985 (i := 1) one_pos ?_))
    rw [w758509, smul_mulVec, show ad D.L ℂ (v337716 _) *ᵥ _ = _ from w004776 (w915505 b) c, smul_smul]; simp

theorem w737164 (l1 : w810138.v804937) (on : w174642.w242089) (w524655 : w763747) (w511153 : w696546) (w457948 : v824674) (w797567 : w677806) : w058947 := by
  intro D l _ ε U a w845128 h V y hy w942729 w597550 ⟨e1, e2, w694113⟩ H ht
  obtain ⟨J, w630743, E, r, A, cm, P, -⟩ := w524655 D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => w942729.1
    (funext fun i => (Fin.cast z i).elim0), w942729.2⟩
  have w513829 := w915505 w630743
  obtain ⟨w847787, w173738⟩ := not_or.1 fun f => w597550 (((w511153 _ _ J w513829 E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.w584467 l1 on c ((w770728 w630743).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.w653426 P w513829 w847787
  obtain ⟨c, p, q⟩ := w038729 w513829 e1 e2 w694113 w845128 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : w209888.w564480 l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := w581521.E.w628956.w332316 (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (w529716 σ.symm).1 ((w768181 σ.symm _ _).trans (by rw [w225435]; exact z (τ.symm.trans σ.symm) i))) (Top.U.w205845 x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, w838305, w862646, W, w247127, w187560, z, w850106⟩ := (w182895 w513829 p' w797567 w457948 P cm w173738 u (Set.eq_univ_iff_forall.1 (P.w133764.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (w881442 P).he, w532108, w532108, ← p'.w059037, ← p'.w059037, z, w611040, zero_mulVec, w611040, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, w617143, w020316⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, w838305⟩ := w533946 _ D.L _ _ ⟨J, w513829⟩ w694113 U a w845128 h V H _ w020316
    have k : ∀ t : List (w427199 D.n ℂ), (∀ M ∈ t, ∀ v, w249114 D.L (M *ᵥ v) v) → w249114 D.L (t.prod *ᵥ (-I • v337716 y)) (-I • v337716 J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact w773237 w630743 hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := w249114.map τ w838305
    rw [w868352, show ∀ v : w295602 D.n ℂ, w715144 τ (σ.trans τ.symm ∘ v) = w715144 σ v from fun v => w818910 τ _] at f
    exact ⟨w715144 τ x, Submodule.mem_comap.2 (by rw [w808959]; exact ((q x).1 x1).1), by rw [w435860, ((q x).1 x1).2, map_zero],
      w249114.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => w153452 (w617143 i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.v080706 v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, w838305⟩, w862646, W, w247127, fun v f => w344644.2 fun w => w187560 v w f, z, w850106⟩

end w581521.LT.A.K
