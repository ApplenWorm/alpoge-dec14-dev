module
public import P.M96165
public import P.M17470

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def w036896 (n : ℕ) :
    v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : v973332 (fun _ : Option (Fin 3) => n))

def w350300 (n : ℕ) : WittVector p (v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n)) :=
  w317477 p _ (w080701.w702044 p) (some 2) - w317477 p _ (w080701.w702044 p) none

def w428906 (R d : ℕ) : w502142 R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def w672569 : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem w358985 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (w317477 p dep K l).coeff j = X (⟨(l, j), h⟩ : v973332 dep) := by
  rw [w317477, WittVector.coeff_mk, dif_pos h]
  rfl

theorem w715304 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (w317477 p dep K l).coeff j = 0 := by
  simp [w317477, h]

theorem w143506 {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w548977 p dep K ω (ω v.1.1 * w269440 p v) := by
  rw [w423200]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w112732 {ι ι' : Type} {dep : ι → ℕ} {w103486 : ι' → ℕ} {K : Type} [Field K]
    (φ : v129527 K dep →ₐ[K] v129527 K w103486) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : v973332 dep, φ (X v) ∈ w548977 p w103486 K ω' (ω v.1.1 * w269440 p v)) (a : v174850 dep) (c : K) :
    φ (monomial a c) ∈ w548977 p w103486 K ω' (v957260 p ω a) := by
  classical
  have hC : φ (C c) ∈ w548977 p w103486 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, w423200]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [v957260]
    · exact absurd rfl hb
  have h1 : (1 : v129527 K w103486) ∈ w548977 p w103486 K ω' 0 := by
    simpa using w595802 (Submodule.zero_mem _ : (0 : v129527 K w103486) ∈ w548977 p w103486 K ω' 0) 0
  have key : ∀ s : Finset (v973332 dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      w548977 p w103486 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * w269440 p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s w573381 ih
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w256183 (by rw [map_pow]; exact w595802 (h v) _) ih
  have w795580 : v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
    simp [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, w795580, ← zero_add (∑ v ∈ a.support, _)]
  exact w256183 hC (key _)

theorem w434453 {ι ι' : Type} {dep : ι → ℕ} {w103486 : ι' → ℕ} {K : Type} [Field K]
    (φ : v129527 K dep →ₐ[K] v129527 K w103486) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : v973332 dep, φ (X v) ∈ w548977 p w103486 K ω' (ω v.1.1 * w269440 p v)) {Q : v129527 K dep} {γ : ℝ}
    (hQ : Q ∈ w548977 p dep K ω γ) : φ Q ∈ w548977 p w103486 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← w423200.1 hQ a ha]
  exact w112732 p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem w270400 {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem w300463 (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (w428906 R d) (w549034 F R (Sum.inl 0)) d := by
  simp only [w549034, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [w428906] using isWeightedHomogeneous_X ℤ (w428906 R d) (Sum.inl 2 : w502142 R)
  · rw [w270400]
    refine w380431.w704981 hF fun i => ?_
    have hi : w173391 R i ≠ Sum.inl 2 := by fin_cases i <;> simp [w173391, Fin.ext_iff]
    simpa [w428906, hi] using isWeightedHomogeneous_X ℤ (w428906 R d) (w173391 R i)

theorem w149881 (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : v973332 (fun _ : Option (Fin 3) => n)) :
    w498093 p n R F (X v) ∈ w548977 p (fun _ : w502142 R => n) (w080701.w702044 p) (fun l => (w428906 R d l : ℝ))
      (w501474 d v.1.1 * w269440 p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := w949844 p (w502142 R) (w428906 R d) n d j (w549034 F R (Sum.inl 0))
      (w300463 R d F hF) hj
    have e : w501474 d (none : Option (Fin 3)) * w269440 p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [w501474, w269440]
      simp
      ring
    have hx : w498093 p n R F (X ⟨(none, j), hj⟩) = (w881762 p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : w501474 d (some i) * w269440 p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (w428906 R d (w982302 R i) : ℝ) *
          w269440 p (dep := fun _ : w502142 R => n) ⟨(w982302 R i, j), hj⟩ := by
      have hw : w501474 d (some i) = (w428906 R d (w982302 R i) : ℝ) := by
        fin_cases i <;> simp [w501474, w428906, w982302, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : w498093 p n R F (X ⟨(some i, j), hj⟩) =
        X (R := w080701.w702044 p) (σ := v973332 (fun _ : w502142 R => n)) ⟨(w982302 R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact w143506 p (K := w080701.w702044 p) (fun l => (w428906 R d l : ℝ))
      (dep := fun _ : w502142 R => n) ⟨(w982302 R i, j), hj⟩

theorem w505277 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (w498093 p n R F).comp (w036896 p n) = w859392 p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem w015571 {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem w380159 (n R : ℕ) (i : Fin 2) :
    WittVector.map (w859392 p n R).toRingHom (w317477 p (w635352 n) (w080701.w702044 p) i) =
      w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (w173391 R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [w358985 p (w635352 n) _ i h, w358985 p (fun _ : w502142 R => n) _ (w173391 R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := w080701.w702044 p) _ _
  · rw [w715304 p (w635352 n) _ i h,
      w715304 p (fun _ : w502142 R => n) _ (w173391 R i) h, map_zero]

theorem w356537 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (w498093 p n R F).toRingHom (w317477 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (some 2)) =
      w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [w358985 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      w358985 p (fun _ : w502142 R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [w715304 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      w715304 p (fun _ : w502142 R => n) _ (Sum.inl 2) h, map_zero]

theorem w058435 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    w498093 p n R F ((w350300 p n).coeff j) = w859392 p n R ((w419294 p n F).coeff j) := by
  set U := w317477 p (fun _ : w502142 R => n) (w080701.w702044 p)
  have hg : WittVector.truncate n (WittVector.map (w498093 p n R F).toRingHom
      (w317477 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) none)) =
      WittVector.truncate n (w881762 p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      w358985 p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : w881762 p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (w173391 R i)) F := by
    simp only [w881762, w549034, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have w365541 : WittVector.map (w859392 p n R).toRingHom (w419294 p n F) = aeval (fun i => U (w173391 R i)) F := by
    rw [w419294, w015571]
    simp only [w380159, U]
  calc w498093 p n R F ((w350300 p n).coeff j)
      = (WittVector.map (w498093 p n R F).toRingHom (w350300 p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (w498093 p n R F).toRingHom (w350300 p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - w881762 p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [w350300, map_sub, map_sub, map_sub, hg, w356537]
    _ = (U (Sum.inl 2) - w881762 p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = w859392 p n R ((w419294 p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← w365541, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem w530421 (n : ℕ) {j : ℕ} (hj : j < n) :
    (w350300 p n).coeff j ∈
      w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous w672569 (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [w672569] using isWeightedHomogeneous_X ℤ w672569 (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous w672569 (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [w672569] using isWeightedHomogeneous_X ℤ w672569 (none : Option (Fin 3))
  have h := w949844 p (Option (Fin 3)) w672569 n 1 j _ (h1.sub h2) hj
  have e1 : aeval (w317477 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = w350300 p n := by
    simp [w350300]
  have e2 : (fun l => (w672569 l : ℝ)) = w202801 := by
    funext l
    simp only [w672569, w202801]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem v768555 (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : v129527 (w080701.w702044 p) (w635352 n)}
    (hB : B ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t) :
    ∃ Q ∈ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 t,
      w498093 p n R F Q = w859392 p n R B := by
  have hnn : ∀ l, 0 ≤ w202801 l := fun l => by
    simp only [w202801]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w843625, w659561, rfl⟩ := hx
    refine ⟨ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w350300 p n) w843625, ?_, ?_⟩
    · rw [w843625.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := w112732 p (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w350300 p n))
        (ω := 1) (ω' := w202801) (fun v => by
          have e : ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w350300 p n) (X v) =
              (w350300 p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [w269440] using w530421 p n v.2) a (w843625.coeff a)
      rw [w910113]
      intro b hb
      rw [w423200.1 hm b hb]
      exact w910113.1 w659561 a ha
    · have hc : (w498093 p n R F).comp (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w350300 p n)) =
          (w859392 p n R).comp (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w419294 p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact w058435 p n R F v.2
      exact AlgHom.congr_fun hc w843625
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', w611094⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, w611094]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨w036896 p n c * Q, ?_, ?_⟩
    · have h0 : w036896 p n c ∈ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 0 :=
        w910113.2 fun b _ => w073840 hnn b
      simpa using w262550 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, w505277, hQx, smul_eq_mul, map_mul]

end

theorem w795636 : w797411 := by
  intro p _ n d t R F A E hF hA w552858
  classical
  obtain ⟨Q, w717004, w556976⟩ := v768555 p n R t F w552858
  set w753096 := ∑ a ∈ Q.support.filter (fun a => v957260 p (w501474 d) a = E), monomial a (Q.coeff a) with w015511
  set w322289 := ∑ a ∈ Q.support.filter (fun a => ¬ v957260 p (w501474 d) a = E), monomial a (Q.coeff a) with w669174
  have hsplit : Q = w753096 + w322289 := by
    rw [w015511, w669174, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := w149881 p n R d F hF
  have hsupp : ∀ (a : v174850 (fun _ : Option (Fin 3) => n)) (c : w080701.w702044 p),
      ∀ b ∈ (monomial a c : v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have w450902 : w753096 ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E := by
    rw [w015511]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [w423200]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have w152596 : w753096 ∈ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 t := by
    rw [w015511]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [w910113]
    intro b hb
    rw [hsupp a _ b hb]
    exact w910113.1 w717004 a (Finset.mem_filter.1 ha).1
  refine ⟨w753096, Submodule.mem_inf.2 ⟨w450902, w152596⟩, ?_⟩
  have w427030 : w859392 p n R A ∈
      w548977 p (fun _ : w502142 R => n) (w080701.w702044 p) (fun l => (w428906 R d l : ℝ)) E := by
    refine w434453 p (w859392 p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (w428906 R d (w173391 R i) : ℝ) = 1 := by
      fin_cases i <;> simp [w428906, w173391, Fin.ext_iff]
    have hx : w859392 p n R (X ⟨(i, j), hj⟩) =
        X (R := w080701.w702044 p) (σ := v973332 (fun _ : w502142 R => n)) ⟨(w173391 R i, j), hj⟩ :=
      rename_X (R := w080701.w702044 p) _ _
    have key := w143506 p (K := w080701.w702044 p) (fun l => (w428906 R d l : ℝ))
      (dep := fun _ : w502142 R => n) ⟨(w173391 R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (w428906 R d (w173391 R i) : ℝ) * _
    rw [hw]
    rfl
  have w315097 : w498093 p n R F w753096 ∈
      w548977 p (fun _ : w502142 R => n) (w080701.w702044 p) (fun l => (w428906 R d l : ℝ)) E :=
    w434453 p (w498093 p n R F) hgr w450902
  have w702682 : w498093 p n R F w322289 ∈ restrictSupport (w080701.w702044 p)
      {b | v957260 p (fun l => (w428906 R d l : ℝ)) b ≠ E} := by
    rw [w669174, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := w112732 p (w498093 p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, w423200.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : w498093 p n R F w753096 + w498093 p n R F w322289 = w859392 p n R A := by
    rw [← map_add, ← hsplit, w556976]
  have w512847 : w498093 p n R F w753096 - w859392 p n R A = -w498093 p n R F w322289 := by
    rw [← hsum]
    ring
  have w081952 := sub_mem w315097 w427030
  have hZ2 : w498093 p n R F w753096 - w859392 p n R A ∈ restrictSupport (w080701.w702044 p)
      {b | v957260 p (fun l => (w428906 R d l : ℝ)) b ≠ E} := by
    rw [w512847]
    exact neg_mem w702682
  have w019127 : w498093 p n R F w753096 - w859392 p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra w713276
    have hb : b ∈ (w498093 p n R F w753096 - w859392 p n R A).support := mem_support_iff.2 w713276
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (w423200.1 w081952 b hb)
  exact sub_eq_zero.1 w019127

end w439130.v447140
