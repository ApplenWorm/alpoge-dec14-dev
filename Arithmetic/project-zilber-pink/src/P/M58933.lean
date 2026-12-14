import P.M17472
import P.M82571
import P.M02019
import P.M73849

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w639392
open w581521 Matrix Finset MvPolynomial w399838.w060607
open w581521.Top (w559729)
open w581521.w926680 (w871141)
open w581521.LT.M (w032377 Q w802607 w468006)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem w888700 (f : A →+* A') {P : MvPolynomial σ A} (h : v071449 R P) : v071449 R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ w174985 f (h.2 w)⟩
theorem w681340 (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : v071449 R (map f P)) : v071449 R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => w661304 f i (coeff_map f P w ▸ h.2 w)⟩
def v139598 (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, v071449 R (M i j)
theorem w110666 (s : w509195) {M : Matrix τ υ ℂ} (h : w943200 R M) : w943200 R (M.map s) := fun i j => w174985 s.toRingHom (h i j)
theorem w711113 [DecidableEq ι] (b : w524132 R) {v : ι → A} (h : w734571 R v) : w943200 R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, w031921 (w583709 b)]
theorem w563144 (b : w524132 R) : w123946 R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (w583709 b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (w583709 b (k := 2))), by simp⟩
theorem w924060 {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : w265480 F) (b₀ : w524132 R)
include g₀ b₀
theorem w440130 {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (w693945.v665522 b₀ (j := 0) p q).trans (w476376 g₀ R)
theorem w919956 [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : v139598 R M) (v : v139598 R N) : v139598 (F R) (M * N) := fun i j =>
  w172116 (w530893 (c.trans (w180749 8 R)) fun k _ => w234773 d (u i k) (v k j) (w583709 b₀)) (w578259 g₀ b₀ (k := 12))
theorem w802456 {M N : Matrix τ υ A} (u : w943200 R M) (v : w943200 R N) : w943200 (F R) (M - N) := fun i j => w639463 g₀ b₀ (u i j) (v i j)
theorem w084356 {x : ℂ} (h : w123946 R x) {k : ℤ} (l : |k| ≤ R) : w123946 (F R) (x ^ k) := by
  have p : w123946 (F R) (x ^ k.natAbs) := by
    simpa using w669405 g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact w128281 p
variable (ln : w013658 F)
include ln
theorem w145165 [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : w943200 R M) (v : w734571 R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : w734571 (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem w120501 [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, w943200 R (T (Pi.single j 1))) → w943200 R (T x) → T y = 0) → y = 0) : w734571 (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, w123946 R (l (Pi.single j 1))) ∧ w123946 R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact w145165 g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem w687699 {L : w148367 n} (s : w812906 R L) {ρ : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (w295602 n ℂ), (∀ u, w734571 R u → w943200 R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    w943200 (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have w949345 : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have w398963 : ∀ a j v, w734571 (F^[a] R) v → w943200 (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    w229536 g₀ (w244288 g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => w337737 (w244288 g₀ b a) j _
  refine fun p q => w120501 g₀ (w244288 g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (w440130 g₀ (w774495 g₀ b) (s.2.1.trans (w389279 g₀ R)) (w440130 g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 w780697 => ⟨h (r.flip u)
    (fun j => (w398963 0 j u u1).mono (up g₀ R 1 4)) (show w943200 _ (r _ u) from w949345.symm ▸ w780697.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (w389279 g₀ R)
    have v := fun j => w398963 0 j _ (w337737 b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => w802456 g₀ (w244288 g₀ b 3) (w398963 2 j _ (w036493 g₀ s u1 (w337737 b k))) (w802456 g₀ (w244288 g₀ b 2)
        (w047662 g₀ (w774495 g₀ b) c (w780697.mono (w389279 g₀ R)) (v j)) (w047662 g₀ (w774495 g₀ b) c (v j) (w780697.mono (w389279 g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, w949345, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => w031921 (w583709 (w244288 g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : w559729} {K : w032377 E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.w196953 β γ K) (cm : m ≤ R) (sβ : w943200 R β)
include f cm sβ
omit ci in
theorem w657628 {c : Matrix (Fin m) υ ℂ} (h : ∀ t, w943200 R (β.map (K.s t) * c)) : w943200 (F R) c := fun i q =>
  w145165 g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => w110666 _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem w733864 {X : w509195 → Matrix ι ι ℂ} {c : w427199 m ℂ} (q : Q β X c) (s : ∀ σ, w943200 R (X σ)) : w943200 (F (F R)) c :=
  w657628 g₀ (w774495 g₀ b₀) ln f (cm.trans (w389279 g₀ R)) (sβ.mono (w389279 g₀ R)) fun t => (q (K.s t)).symm ▸ w047662 g₀ b₀ ci (s _) (w110666 _ sβ)
theorem w011156 {X : Matrix ι ι ℂ} {c : w427199 m ℚ} (s : w943200 R X) (e : β * w871141 c = X * β) : w599178 (F (F R)) c := fun i j =>
  w661304 (Rat.castHom ℂ) Rat.cast_injective (w733864 g₀ b₀ ln ci f cm sβ (Q.v343061 e) (fun σ => w110666 σ s) i j)
omit ci in
theorem w868153 : w943200 (F R) γ := fun i j => (K.w511153 (.refl ℂ)).elim fun u _ => w661304 (K.s u).toRingHom (K.s u).injective
  (w657628 g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.w774495]; split_ifs; exacts [w711113 b₀ fun _ => w428646 b₀, fun _ _ => w031921 (w583709 b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem w466488 [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.v122109, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem w577050 (w482921 : w943200 R γ) (cd : K.d ≤ R) {w280407 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (w631462 : ∀ p q, w117227 R (w280407 p q)) :
    ∃ Ψ : w427199 m (MvPolynomial (Fin m × Fin m) ℚ), v139598 (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => w280407.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.w841755 p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.w894435 p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.w555114 ((c * w280407.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := w440130 g₀ b₀ cm cm
    have z : ∀ {y : E}, w123946 R (y : ℂ) → v071449 (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      w907492 (w758391 (w661304 (algebraMap E ℂ) Subtype.val_injective a) (w389279 g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : v139598 (F^[3] R) (b * x * c) := w919956 g₀ (w244288 g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (w919956 g₀ (w774495 g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => w913296 (w583709 (w774495 g₀ b₀)) _) fun _ _ => w172116 (z (w482921 _ _)) (l1 2 one_le_two)
    have s2 : v139598 (F^[4] R) (w280407.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact w172116 (w012922 (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((w440130 g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (w583709 (w244288 g₀ b₀ 3)) (fun i => s1 i.1 i.2) (w172116 (w888700 _ ⟨(w631462 u v).1, fun w =>
          w511838 (K := ℤ) ((w631462 u v).2 w) (w583709 b₀)⟩) (l 3))) (w578259 g₀ (w244288 g₀ b₀ 3))
    have w624511 : v139598 (F^[6] R) (c * w280407.map (aeval fun i => (b * x * c) i.1 i.2) * b) := w919956 g₀ (w244288 g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (w919956 g₀ (w244288 g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => w172116 (z (w482921 _ _)) (l1 4 (by omega))) s2) fun _ _ => w172116 (z (sβ _ _)) (l1 5 (by omega))
    refine w681340 (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * w280407.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact w172116 (w530893 ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => w888700 _ (w624511 p q)) (w578259 g₀ (w244288 g₀ b₀ 6))
  convert f.ex (X := fun σ => w280407.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.w683382 k σ, f.w683382 k τ, w802607 f.w841755 e, w802607 f.w894435 e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.w683382 k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (w280407.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = w280407.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => w468006 θ _ (w280407 p q)]
omit g₀ b₀ ci f cm sβ
theorem w039537 (h : w961495 F G) (ln : w013658 F) : w275361 G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, w439196⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have w605006 : w943200 R (w441269.w514042 U) := w711113 b fun p => by
      split_ifs
      exacts [by simpa using w511838 (K := ℂ) (c := -1) (by simpa using w583709 b (k := 1)) (w583709 b), w428646 b]
    have tt : w441269.w514042 U * w441269.w514042 U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (w244288 g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => w758391 (w439196 j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = w871141 t *ᵥ Pi.single k 1 from (mulVec_single_one (w871141 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact w047662 g (w774495 g b) (ci.trans (w389279 g R)) (w047662 g b ci w605006 (w439196 k)) (w605006.mono (w389279 g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ w758391 (v i) (h.v858917 R 3)
  obtain ⟨K, γ, _, _, k⟩ := w441269.S.v457408 M
  exact w943200.mono (h.v858917 R 2) (w011156 g b ln ci k.f cm sβ s e)

end w399838.w424436.w639392
