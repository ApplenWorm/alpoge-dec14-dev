import P.M22050
import P.M60306

section

noncomputable section
namespace w403962.w820376.w057328.w670475
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w080701 (w702044)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w076270 {x y : ℝ} (h : x ≤ y) {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 x) :
    Q ∈ w271546 p dep K 1 y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w879107 (r : K) : (C r : v129527 K dep) ∈ w271546 p dep K 1 0 :=
  w606670.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [v957260]

theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  simpa using w879107 (p := p) (dep := dep) (1 : K)

theorem w825008 (v : v973332 dep) : (X v : v129527 K dep) ∈ w271546 p dep K 1 (w269440 p v) :=
  w606670.2 fun a ha => by
    have e : (X v : v129527 K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [v957260, Finsupp.weight_apply]

theorem w285005 {κ : Type} (s : Finset κ) (x : κ → v129527 K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ w271546 p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ w271546 p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860551 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (w539713 (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w206469 {ι' : Type} {w103486 : ι' → ℕ} (x : v973332 dep → v129527 K w103486)
    (hx : ∀ v, x v ∈ w271546 p w103486 K 1 (w269440 p v)) {β : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 β) :
    aeval x Q ∈ w271546 p w103486 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := w294710 (w879107 (p := p) (dep := w103486) (Q.coeff a))
    (w285005 a.support x (fun v => a v) (fun v => w269440 p v) fun v _ => hx v)
  refine w076270 ?_ h1
  have h2 := w606670.1 hQ a ha
  simpa [v957260, Finsupp.weight_apply, Finsupp.sum] using h2

theorem w202275 {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → v129527 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ w271546 p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ w271546 p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (v129527 K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := w294710 (w879107 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (w285005 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine w076270 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem w814759 {c c' : ℝ} {f g : Polynomial (v129527 K dep)}
    (hf : ∀ k, f.coeff k ∈ w271546 p dep K 1 c) (hg : ∀ k, g.coeff k ∈ w271546 p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ w271546 p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => w294710 (hf _) (hg _)

theorem w019943 {κ : Type} (s : Finset κ) (f : κ → Polynomial (v129527 K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ w271546 p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ w271546 p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact w860551
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine w076270 (le_of_eq (by push_cast; ring)) (w814759 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem w351431 {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (v129527 K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ w271546 p dep K 1 c) : ∀ k, A.det.coeff k ∈ w271546 p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := w019943 Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem w767345 {m : ℕ} (M : Matrix (Fin m) (Fin m) (v129527 K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ w271546 p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ w271546 p dep K 1 (m * c) :=
  w351431 M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact w076270 hc w860551
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def w614688 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : v973332 fun _ : ι => n := ⟨(i, 0), hn⟩

def w966563 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : v973332 fun _ : ι => n) : v973332 fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem w392598 {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    w269440 p (w614688 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [w269440, w614688]

theorem w855912 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : v973332 fun _ : ι => n) :
    w269440 p (w966563 f u) = w269440 p u := by
  simp [w269440, w966563]

theorem w070860 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B)

theorem w029034 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (w002467 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (w002467 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [w002467, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem w543312 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w002467
        (fun g => f (c g)) (fun i => f (x i)) P = f (w002467 c x
        P) := by
  rw [w002467, w002467, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem w914692 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w678977
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (w678977 c x Θ a) := by
  rw [w678977, w678977, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (w543312 f c x)

theorem w495945 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : w215010 I c) : w215010 I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem w708860 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : w957938.w320435 𝓜 c T Θ v) :
    w957938.w320435 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [w543312]; exact h1.map f, by rw [w914692, h2, map_zero],
    fun g => by rw [w543312, w914692, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (w702044 p))

def v545052 : MvPolynomial (γ ⊕ Fin s) ℤ →+* v129527 (w702044 p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (w614688 hn
      i))

variable {p n hn c}

theorem w867422 {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (w702044 p) (fun _ : Fin s => n) T (v545052 p n hn c P) =
      (w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T P).coeff 0 := by
  rw [w029034]
  have h : (ev (w702044 p) (fun _ : Fin s => n) T).toRingHom.comp (v545052 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (w702044 p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [v545052, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact w695311 T _
  exact DFunLike.congr_fun h P

theorem w131034 {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (v545052 p n hn c)).map (ev (w702044 p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (w678977
          (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (w702044 p) (fun _ : Fin s => n) T).toRingHom.comp (v545052 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact w867422 T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, w678977, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (w702044 p))

def w641308 : Polynomial (Localization.Away (v545052 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (v545052 p n hn c)).map (algebraMap _ _)

theorem w567816 : (w641308 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem w725995 {I : Ideal (MvPolynomial γ ℤ)} (hM : w472808 𝓜 I) (hc :
    w215010
    I c) :
    ∃ (w514675 : w300491 p (Fin s) (AdjoinRoot (w641308 𝓜 hn c)))
      (w772609 : WittVector p (AdjoinRoot (w641308 𝓜 hn c))) (w654060 : w300491 p Φ (AdjoinRoot
               (w641308 𝓜 hn c))),
      w957938.w320435 𝓜
          (fun g => WittVector.map (algebraMap (w702044 p) _) (c g)) w514675 w772609 w654060 ∧
      (∀ P, ev (w702044 p) (fun _ : Fin s => n) w514675 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (v545052 p n hn c 𝓜.dl)) P)) ∧
      w772609.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (w641308 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (w641308 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (w641308 𝓜 hn c)
  set δ := v545052 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (w702044 p) A).injective p
  let ι : (v129527 (w702044 p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let w514675 : w300491 p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have w000959 : ∀ P, ev (w702044 p) (fun _ : Fin s => n) w514675 P =
      algebraMap _ A (algebraMap (v129527 (w702044 p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (w702044 p) (fun _ : Fin s => n) w514675 = (IsScalarTower.toAlgHom (w702044 p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (w702044 p) (v129527 (w702044 p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [w695311]
      simp [w514675, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (w702044 p) A) (c g)
  have hc' : w215010 I c' := w495945 (WittVector.map (algebraMap (w702044 p) A)) hc
  have hc0 : w215010 I fun g => cc (c' g) := w495945 cc hc'
  set D := w002467 c' w514675 𝓜.dl with hD
  have w575570 : IsUnit (cc D) := by
    have h := w867422 (hn := hn) (c := c) w514675 𝓜.dl
    rw [w000959] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have w965683 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have w963865 : cc (w678977 c' w514675 θ 𝓜.W) = 0 := by
    have h := w131034 𝓜 (hn := hn) (c := c) w514675 θ
    have w000881 : (ev (w702044 p) (fun _ : Fin s => n) w514675).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext w000959
    rw [w000881, ← Polynomial.map_map, w965683] at h
    rw [show cc (w678977 c' w514675 θ 𝓜.W) = (w678977 c' w514675 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (w641308 𝓜 hn c)
  have hW' : IsUnit (cc (w678977 c' w514675 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := w575570
    have w167635 := hM A (fun g => cc (c' g)) (fun i => cc (w514675 i)) (cc θ)
      (fun f => w678977 (fun g => cc (c' g)) (fun i => cc (w514675 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [w543312, ← hu]; exact u.isUnit) (by rw [w914692, w963865])
      (fun f => by rw [w543312, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← w914692]
    exact w167635.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (w002467 c' w514675)
  obtain ⟨w772609, w573712, w679124⟩ := w957938.w799978 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact w963865)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have w938349 : IsUnit (D.coeff 0) := w575570
  obtain ⟨u, hu⟩ := w575570
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := w957938.w799978 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using w938349)
  have w215061 : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨w514675, w772609, fun f => y * w678977 c' w514675 w772609 (𝓜.el f),
    ⟨⟨⟨D, y, w215061, by rw [mul_comm]; exact w215061⟩, rfl⟩,
      (by rw [w678977, ← Polynomial.eval_map]; exact w573712),
      fun f => by rw [← mul_assoc, w215061, one_mul]⟩, w000959, ?_⟩
  rw [w679124 0 one_pos, w965683]

theorem w228557 (hδ : v545052 p n hn c 𝓜.dl ≠ 0)
    (w514675 : w300491 p (Fin s) (AdjoinRoot (w641308 𝓜 hn c)))
    (w000959 : ∀ P, ev (w702044 p) (fun _ : Fin s => n) w514675 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (v545052 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (w641308 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (w702044 p) Ω] (ψ : AdjoinRoot (w641308 𝓜 hn c) →ₐ[w702044 p]
        Ω),
      Function.Injective (ev (w702044 p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (w514675
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (v545052 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (v545052 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (w567816 𝓜 hn c)
  have : Module.Free (Localization.Away (v545052 p n hn c 𝓜.dl)) (AdjoinRoot (w641308 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (v545052 p n hn c 𝓜.dl)) (AdjoinRoot (w641308 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (v545052 p n hn c 𝓜.dl)))
  let w943200 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (w641308 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (v545052 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (v545052 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (v545052 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := w943200) y
  rw [hN, map_zero] at hL
  have w247376 : ¬ IsUnit (algebraMap (AdjoinRoot (w641308 𝓜 hn c)) w943200 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (w641308
      𝓜 hn c)) w943200 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (w943200 ⧸ m)
  let ψ : AdjoinRoot (w641308 𝓜 hn c) →+* Ω := (algebraMap (w943200 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (w641308 𝓜 hn c)) w943200))
  have w727385 : ψ y = 0 := by
    change algebraMap (w943200 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (w641308 𝓜 hn
        c)) w943200 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (w702044 p) Ω := (ψ.comp (algebraMap (w702044 p) (AdjoinRoot (w641308 𝓜 hn
      c)))).toAlgebra
  let w306793 : AdjoinRoot (w641308 𝓜 hn c) →ₐ[w702044 p] Ω := { ψ with commutes' := fun r => rfl }
  have w000881 : ∀ P, ev (w702044 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (w514675 i)) P =
      ψ (algebraMap _ (AdjoinRoot (w641308 𝓜 hn c)) (algebraMap _ (Localization.Away
          (v545052 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← w000959]
    exact (w968919 w306793 w514675 P).symm
  have hinj : Function.Injective (ev (w702044 p) (fun _ : Fin s => n) fun i => WittVector.map ψ (w514675 i))
      := by
    have h1 : Function.Injective (algebraMap (v129527 (w702044 p) fun _ : Fin s => n) (Localization.Away
        (v545052 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (v545052 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (w943200 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L w943200))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (w641308 𝓜 hn c)) r) = ((algebraMap (w943200 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L w943200))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (v545052 p n hn c 𝓜.dl))
          (AdjoinRoot (w641308 𝓜 hn c)) w943200,
        ← IsScalarTower.algebraMap_apply (Localization.Away (v545052 p n hn c 𝓜.dl)) L w943200]
    intro P P' w717890
    rw [w000881, w000881, h4, h4] at w717890
    exact h1 (h2 (h3 w717890))
  exact hy Ω w306793 hinj w727385

end Universal

end w403962.w820376.w057328.w670475
