import P.M98525
import P.M51896

section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v621234 w439130.V.w972680
  w439130.V.w618655.w450958
open w439130.V.w214750.v126221 (subst w030355)
open w439130.V.w214750 (v547350)
open w439130.w966260.Core (v827334)
open Fintype (card)

namespace w596211

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem v013988 (y : z.A) : z.val y = z.φ y := by
  simp [v294081.val]

theorem v767216 : z.val 0 = 0 := by
  simpa using v013988 z 0

theorem v939105 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := v013988 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← v013988, ← v013988] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def w583739 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def w937952 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem w468286 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (w583739 z hF c u hu) = w021680 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [w583739, w021680]
  · rintro (k | i) <;> simp [w583739, w021680]

theorem w122559 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (w583739 z hF c u hu) = w021680 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [w583739, w021680]
  · rintro (k | i)
    · simp only [w583739, RingHom.comp_apply, w021680, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← v013988]
      exact (hF _).2
    · simp only [w583739, RingHom.comp_apply, w021680, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← v013988]

theorem w582503 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (w937952 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [w937952]
  · intro i; simp [w937952]

theorem w509742 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (w937952 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [w937952, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← v013988]
    exact (hF f).2
  · intro i
    simp only [w937952, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← v013988]

theorem w901184 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    w021680 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (w021680 (algebraMap F K ∘ c) u P) =
        w021680 c (z.val ∘ u) P := by
  have e1 : w021680 (algebraMap F K ∘ c) u P = (w583739 z hF c u hu P : K) :=
    (RingHom.congr_fun (w468286 z hF c u hu) P).symm
  refine ⟨e1 ▸ (w583739 z hF c u hu P).2, ?_⟩
  rw [e1, v013988, ← RingHom.comp_apply, w122559 z hF c u hu]

theorem w713799 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    w930919 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (w930919 (algebraMap F K ∘ c) u Θ q) = w930919 c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (w583739 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (w021680 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← w468286 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (w021680 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← w122559 z hF c u hu]
    · simp [ψ, v013988 z ⟨Θ, hΘ⟩]
  have e1 : w930919 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, v013988, ← RingHom.comp_apply, h2]
  rfl

theorem w534495 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (w937952 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (w582503 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (w509742 z hF u hu) p
    · simp [ψ, v013988 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, v013988, ← RingHom.comp_apply, h2]
  rfl

end Point

section w410055
variable {γ σ F : Type} [Field F]

theorem w276559 {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, aeval_def, algebraMap_int_eq]
  rfl

theorem w508652 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : w021680 c x (rename (Sum.map j id) P) = w021680 (c ∘ j) x P := by
  rw [w276559, w276559, aeval_rename, Sum.elim_comp_map]
  rfl

theorem w164211 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = w021680 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, w021680]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [w021680]

theorem w785495 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = w021680 c u P :=
  w164211 c u P

theorem w772353 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem w272356 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : w991101 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        w991101 T (fun i => subst c (ρ i)) x := by
  simpa only [w991101, w772353, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end w410055

section w053023
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem w244658 (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def w154686 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def w185053 {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def w510258 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (w154686 e) P)).map (w185053 c)

theorem w930066 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (w510258 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, w510258, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, w510258] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, w510258] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [w154686, w185053, optionEquivLeft_X_some]
    · simp [w154686, w185053, optionEquivLeft_X_none]
    · simp [w154686, w185053, optionEquivLeft_X_some]

end w053023

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem w652693 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : w739731 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : w739731 d' r' t :=
  let ⟨H, h0, w795580, hc, w573381⟩ := h
  ⟨H, h0, w795580.trans hd, fun α => (hc α).trans hr, w573381⟩

theorem w656359 (relation : w424204) (z : v294081 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : v992012 g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    w739731 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set w727035 := w510258 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [w244658]
  have hgen : w727035.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← w930066, hw]
    exact hrel
  have w713276 : w727035 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := w930066 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (w244658 e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := w727035.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ w727035 :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have w532320 : w727035.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr w713276
  have w221876 : R.coeff 0 = w727035.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have w751337 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, w107972⟩ := w534495 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [w751337, v767216, hxe, hyv, Polynomial.eval₂_at_zero, w221876] at w107972
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (w154686 e) P)).coeff k
  have hq : w727035.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((w670129 (w903527 hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact w532320
  · rw [← hq]
    simpa using w107972.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem w254429 (hG : w976274 a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem v190449 (hG : w976274 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (w254429 hG b)

theorem w016201 (hG : w976274 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((v190449 hG _).trans' (by omega))

theorem w496146 (hG : w976274 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (w016201 hG d b')

theorem w542981 (hG : w976274 a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (w254429 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem w788308 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

theorem w686104 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : v827334 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (w573381 : v225906 g 𝓜 I) : v225906 g' 𝓜 I :=
  ⟨w573381.1, w573381.2.1, w573381.2.2.1.trans h, w586498 h w573381.2.2.2.1, w069882 h w573381.2.2.2.2.1,
    fun f => w069882 h (w573381.2.2.2.2.2.1 f), fun β => w586498 h (w573381.2.2.2.2.2.2 β)⟩

theorem w467624 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem w259886 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : v992012 N θ) (w298783 : w596923 N el) (hdl : v992012 N dl) {v : F}
    (hD : w021680 c (x ∘ e) dl ≠ 0)
    (w573381 : w021680 c (x ∘ e) dl * v = w930919 c (x ∘ e) (w021680 c x θ) el) :
    w913216 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have w994600 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = w021680 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, w276559, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      w021680 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using w994600 P
  have w795580 := w298783.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine w586498 ?_ (w418337 _ _ fun i hi =>
      w586498 (?_ : N + i * N ≤ N + N * N)
          (w248387 (w903527 (w298783.2 i) _) (w266155 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact w586498 (by nlinarith) (w903527 hdl _)
  · rw [w994600]
    exact hD
  · rw [w994600, w573381]
    unfold w930919
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← w276559]

end Model

end w596211

end w439130.v262029.w988133.w233111

namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v621234 w439130.V.w972680
  w439130.V.w618655.w450958 w439130.v262029.w988133.w233111 w439130.v262029.w988133.w233111.w596211
open w439130.V.w214750.v126221 (subst w030355)
open Fintype (card)

theorem w280184 (w630204 : w732440) (relation : w424204)
    (model : w238437) :
    w454173 := by
  intro hlift w559697 hcover a G G' w424931 hquot w468319 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι w703818 hρ
    het hx0 hnd
  obtain ⟨w350180, w004267⟩ := w424931
  obtain ⟨K, _, _, x', z, hloc, hF, hx, w844652, hind⟩ := w630204 hlift F γ ι s c e ρ x het
  have w744703 := w272356 _ c ρ x' w844652
  obtain ⟨γ', _, c', j, θ, W, B, A, w052936, hθ, hW, hB, hA, w295639, w220781⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ w744703 hind
  dsimp only at w220781
  obtain ⟨w074644, w159613, w252659, hBA⟩ := w220781
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have w898788 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, w021680 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (w021680 (algebraMap F K ∘ c) x' P) = w021680 c x P := by
    intro P
    have h := w901184 z hF c x' hxA P
    rwa [hvx] at h
  have w994600 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      w021680 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          w021680 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [w508652, Function.comp_assoc, w052936.1]
  have w713276 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, w021680 c x P ≠ 0 →
      w021680 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [w994600] at h0
    apply hP
    rw [← (hspec P).2, h0, v767216]
  have w235660 : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, v767216])
  set g₁ := G g + a + g with hg₁
  have w048693 := v190449 w350180 g
  have w567135 : g₁ ≤ G^[2] g := by
    have h := w254429 w350180 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := w052936.2.1
    omega
  obtain ⟨Φ, _, 𝓜, w806244, co, sym, w826531, -, w167635, w492443, huniv⟩ :=
      model w559697 hcover a G w350180 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (w586498 (by omega) hθ) (w069882 (by omega) hW) (w069882 (by omega) hB)
    (fun l => w069882 (by omega) (hA l)) w295639 hind w235660
    (fun f => ⟨w586498 (by omega) (w903527 (hnd f).1 _),
      w586498 (by omega) (w903527 (hnd f).2.1 _), w713276 _ (hnd f).2.2.1,
          w713276 _ (hnd f).2.2.2⟩)
    w074644 w159613 w252659 hBA
  set N := G^[4] g₁ with hN
  have w579747 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact w496146 w350180 le_rfl w567135
  have w571671 : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (w496146 w350180 hi le_rfl).trans (w004267 g)
  have w495959 : G g ≤ N := by
    have h := w496146 w350180 (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have w616420 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact w571671 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => w467624 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => w052936.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w052936.2.1) (by positivity)
  by_cases w785565 : w021680 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply w167635.1.ne_zero
      rw [← w164211, h0, map_zero]
    have w307406 : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [w785495]
      exact w785565
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) w826531.2.2.2.1 hsub w307406
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (w542981 w350180 (by omega) (w495959.trans w579747)).trans w616420
    refine w652693 hrel (w579747.trans (w571671 6 (by omega))) ?_
    have := w788308 (Y := 0) hS le_rfl hC hM
    simpa using this
  have w175063 : G g ≤ G' g := by
    have h := w571671 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases w117968 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, v992012 g h ∧ w021680 c x h = 0 ∧
      w021680 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, w767044, hh'⟩ := w117968
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, w614946⟩ := w468319 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh w744703
    rw [w164211 c x' h] at w614946
    have hrel := w656359 relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, w767044]) w614946
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := v190449 w350180 (G g); omega)
      (w571671 2 (by omega))
    refine w652693 hrel w175063 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at w117968
    obtain ⟨w971667, w729648⟩ := w901184 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [w898788] at w729648
    obtain ⟨w254123, w189219⟩ := w901184 z hF c' x' hxA θ
    rw [hvx] at w189219
    have w173606 : ∀ f, w806244 f ∈ z.A ∧
        w021680 c' (x ∘ e) 𝓜.dl * z.val (w806244 f) = w930919 c' (x ∘ e) (w021680 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨w558622, w606282⟩ := w713799 z hF c' (x' ∘ e) (fun i => hxA _) w254123 (𝓜.el f)
      rw [w898788, w189219] at w606282
      have hinv : (w021680 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ w971667 (by rw [w729648]; exact w785565)
      have hmem : w806244 f ∈ z.A := by
        have h := w167635.2.2 f
        have hq : w806244 f = (w021680 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            w930919 (algebraMap F K ∘ c') (x' ∘ e) (w021680 (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ w167635.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv w558622
      refine ⟨hmem, ?_⟩
      rw [← w729648, ← v939105 z w971667 hmem, w167635.2.2 f, w606282]
    have hWx : w930919 c' (x ∘ e) (w021680 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, w529228⟩ := w713799 z hF c' (x' ∘ e) (fun i => hxA _) w254123 𝓜.W
      rw [w898788, w189219, w167635.2.1, v767216] at w529228
      exact w529228.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, w021680 c' x θ, fun f => z.val (w806244 f),
        co, sym,
      ⟨w052936.1, w052936.2.1.trans w175063, fun k => (w052936.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast w175063) (by positivity))⟩,
      w686104 (w579747.trans (w571671 6 (by omega))) w826531,
          ⟨isUnit_iff_ne_zero.mpr w785565, hWx, fun f => (w173606 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show w806244 (co l) = x' l from congrFun w492443 l, (hx l).2]
    · intro f
      have hq := w259886 c' x e θ (𝓜.el f) 𝓜.dl (w586498 w495959 hθ)
          (w826531.2.2.2.2.2.1 f)
        w826531.2.2.2.1 w785565 (w173606 f).2
      have w774704 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at w774704
      simp only [Sum.elim_inl, Sum.elim_inr] at w774704
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (w254429 w350180 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := w496146 w350180 (i := 2) (j := 2) le_rfl w579747
        rw [← Function.iterate_add_apply] at h
        exact le_trans (w350180.1 hsq) h
      have w093538 : G g ≤ G^[8] g := by
        have h := w496146 w350180 (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have w756733 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact w004267 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (w542981 w350180 (by omega) w093538).trans w756733
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => w467624 _
      rw [← add_assoc] at w774704
      exact w774704.trans (w788308 hS hX hC hM)
    · intro S _ c'' T Θ v' w577065 w575759
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' w577065 w575759
      refine ⟨h1, fun f => ?_, fun h hh w767044 => ?_⟩
      · simpa only [w508652] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [w994600]; exact w117968 h hh w767044)
        rwa [w508652] at h4

end w439130.V.v817492
