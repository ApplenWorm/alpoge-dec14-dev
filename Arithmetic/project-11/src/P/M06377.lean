import P.M68366
import P.M66836

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial NumberField _root_.w351061 w439130.V w439130.V.w618655 w820376.w057328
open Fintype (card)

namespace w596211

section Point
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem v013988 (y : z.A) : z.val y = z.φ y := by
  simp [w439130.V.v294081.val]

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
    z.A.subtype.comp (w583739 z hF c u hu) = w002467 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [w583739, w002467]
  · rintro (k | i) <;> simp [w583739, w002467]

theorem w122559 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (w583739 z hF c u hu) = w002467 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [w583739, w002467]
  · rintro (k | i)
    · simp only [w583739, RingHom.comp_apply, w002467, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← v013988]
      exact (hF _).2
    · simp only [w583739, RingHom.comp_apply, w002467, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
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
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← v013988]
    exact (hF f).2
  · intro i
    simp only [w937952, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← v013988]

theorem w901184 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    w002467 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (w002467 (algebraMap F K ∘ c) u
        P) =
        w002467 c (z.val ∘ u) P := by
  have e1 : w002467 (algebraMap F K ∘ c) u P = (w583739 z hF c u hu P : K) :=
    (RingHom.congr_fun (w468286 z hF c u hu) P).symm
  refine ⟨e1 ▸ (w583739 z hF c u hu P).2, ?_⟩
  rw [e1, v013988, ← RingHom.comp_apply, w122559 z hF c u hu]

theorem w713799 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    w678977 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (w678977 (algebraMap F K ∘ c) u Θ q) = w678977 c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (w583739 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (w002467 (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← w468286 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (w002467 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← w122559 z hF c u hu]
    · simp [ψ, v013988 z ⟨Θ, hΘ⟩]
  have e1 : w678977 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, v013988, ← RingHom.comp_apply, h2]
  rfl

theorem w534495 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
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
    w002467 c x P = aeval (Sum.elim c x) P := by
  rw [w002467, aeval_def, algebraMap_int_eq]
  rfl

theorem w508652 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : w002467 c x (rename (Sum.map j id) P) = w002467 (c
        ∘ j) x P := by
  rw [w276559, w276559, aeval_rename, Sum.elim_comp_map]
  rfl

theorem w164211 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (w408800.v126221.subst c P) = w002467 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [w408800.v126221.subst, w002467]
  | add p q hp hq => simp only [w408800.v126221.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [w408800.v126221.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [w002467]

theorem w785495 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (w408800.v126221.subst c P) = w002467 c u P :=
  w164211 c u P

theorem w772353 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    w408800.v126221.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (w408800.v126221.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [w408800.v126221.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [w408800.v126221.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [w408800.v126221.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem w272356 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : w991101 T (fun i => w408800.v126221.subst (algebraMap F K ∘ c) (ρ i)) x) :
        w991101 T (fun i => w408800.v126221.subst c (ρ i)) x := by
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
    aeval (fun o => o.elim y fun t => w (index e t)) (w408800.v126221.subst c P) =
        (w510258 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [w408800.v126221.subst, w510258, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [w408800.v126221.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        w510258] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [w408800.v126221.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        w510258] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [w154686, w185053, optionEquivLeft_X_some]
    · simp [w154686, w185053, optionEquivLeft_X_none]
    · simp [w154686, w185053, optionEquivLeft_X_some]

end w053023

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem w652693 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : w764877 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : w764877 d' r' t :=
  let ⟨H, h0, w795580, hc, w573381⟩ := h
  ⟨H, h0, w795580.trans hd, fun α => (hc α).trans hr, w573381⟩

theorem w656359 (relation : w424204) (z : w439130.V.v294081 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : v992012 g P) (hP0 :
        w408800.v126221.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (w408800.v126221.subst c P) = 0) :
    w764877 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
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
  have hq : w727035.coeff k = w408800.v126221.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((w408800.v483322.w450958.w670129
      (w408800.v483322.w450958.w903527 hP _)).2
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
  ⟨hq.1.trans h, fun k => w408800.v483322.w450958.w586498 h (hq.2 k)⟩

theorem w686104 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : w759676.w972680 γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (w573381 : v225906 g 𝓜 I) : v225906 g' 𝓜 I :=
  ⟨w573381.1, w573381.2.1, w573381.2.2.1.trans h, w408800.v483322.w450958.w586498 h w573381.2.2.2.1,
      w069882 h w573381.2.2.2.2.1,
    fun f => w069882 h (w573381.2.2.2.2.2.1 f), fun β =>
        w408800.v483322.w450958.w586498 h (w573381.2.2.2.2.2.2 β)⟩

theorem w467624 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem w259886 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : v992012 N θ) (w298783 : w596923 N el) (hdl : v992012 N dl) {v : F}
    (hD : w002467 c (x ∘ e) dl ≠ 0)
    (w573381 : w002467 c (x ∘ e) dl * v = w678977 c (x ∘ e) (w002467 c x θ) el)
             :
    w913216 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have w994600 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = w002467 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, w276559, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      w002467 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using w994600 P
  have w795580 := w298783.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine w408800.v483322.w450958.w586498 ?_ (w408800.v483322.w450958.w418337
        _ _ fun i hi =>
      w408800.v483322.w450958.w586498 (?_ : N + i * N ≤ N + N * N)
          (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w903527
              (w298783.2 i) _) (w408800.v483322.w450958.w266155 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact w408800.v483322.w450958.w586498
      (by nlinarith) (w408800.v483322.w450958.w903527 hdl _)
  · rw [w994600]
    exact hD
  · rw [w994600, w573381]
    unfold w678977
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← w276559]

end Model

end w596211

end w403962.w820376.w233111
