import P.M22050

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w357961.w080701 (w702044)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem w731873 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b
    := by
  simp [v957260, map_add]

private theorem w076270 {ω : ι → ℝ} {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x
    ≤ y) :
    Q ∈ w271546 p dep K ω y :=
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans h

private theorem w161144 {ω : ι → ℝ} {x y : ℝ} {P Q : v129527 K dep} (hP : P ∈ w271546 p dep K ω x)
    (hQ : Q ∈ w271546 p dep K ω y) : P * Q ∈ w271546 p dep K ω (x + y) := by
  classical
  rw [w606670] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [w731873]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem w860551 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  rw [w606670]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [v957260]

private theorem w809261 {ω : ι → ℝ} {x : ℝ} {P : v129527 K dep} (hP : P ∈ w271546 p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ w271546 p dep K ω (k * x) := by
  induction k with
  | zero => simpa using w860551 ω
  | succ k ih =>
    rw [pow_succ]
    have h := w161144 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem w272397 (ω : ι → ℝ) (v : v973332 dep) : (X v : v129527 K dep) ∈ w271546 p dep K ω (ω v.1.1 *
    w269440 p v) := by
  rw [w606670]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem w848617 (a : v174850 dep) : 0 ≤ v957260 p (1 : ι → ℝ) a := by
  unfold v957260
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, w269440]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem w442213 (hG : w976274 a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = w522146 a x := rfl
    _ ≤ G x := hG.2 x

private theorem w664961 (hG : w976274 a G) {u v z : ℕ} (hu : u ≤ z) (w573381 : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := w442213 hG z
  nlinarith [Nat.mul_le_mul hu w573381]

private theorem w496146 (hG : w976274 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have w424931 : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := w442213 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (w424931 _ _)

private theorem w134106 (hG : w976274 a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem w843271 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (w702044 p)} (hc :
    w215010 I c)
    (S : Type) [CommRing S] [Algebra (w702044 p) S] :
    w215010 I fun g => WittVector.map (algebraMap (w702044 p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (w702044 p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section w271036
variable {a : ℕ} {G : ℕ → ℕ}

private theorem w232013 (hG : w976274 a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = w522146 a x := rfl
    _ ≤ G x := hG.2 x

private theorem v119957 (hG : w976274 a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (w496146 hG hij le_rfl)

private theorem w877084 (hG : w976274 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (w573381 : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := w664961 hG hu w573381
  rw [Function.iterate_succ_apply']
  omega

private theorem w475500 (hG : w976274 a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (w573381 : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := w664961 hG hu w573381
  rw [Function.iterate_succ_apply']
  omega

private theorem w705224 (hG : w976274 a G) (i x : ℕ) : x ≤ G^[i] x :=
  w496146 hG (Nat.zero_le i) le_rfl

end w271036

section w170950
variable {γ Φ : Type} {s : ℕ}

private theorem w456603 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w750786 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w456603 h (hq.2 k)⟩

private theorem w686104 [Fintype γ] [Fintype Φ] {𝓜 : w759676.w972680 γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : v225906 g 𝓜 I) (h : g ≤ g') : v225906 g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, w456603 h hV.2.2.2.1, w750786 h hV.2.2.2.2.1,
    fun f => w750786 h (hV.2.2.2.2.2.1 f), fun β => w456603 h (hV.2.2.2.2.2.2
        β)⟩

private theorem w446767 {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end w170950

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : w759676.w972680 γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : v995985 Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (w702044 p)}

private def w553746 {ι : Type} (hn : 0 < n) (l : ι) : v973332 fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem w014426 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (w553746 hn l) : w759676.w330045 (w702044 p) n ι) ∈ w271546 p
        (fun _ : ι => n) (w702044 p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := w272397 (p := p) (K := w702044 p) (1 : ι → ℝ) (w553746 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, w269440, w553746, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem w332148 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem w331916 {b D k k' : ℕ} {P : w759676.w330045 (w702044 p) n Φ} (hP :
    w884518 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : w884518 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, w573381⟩ := hP f
  ⟨R, w076270 hR (by exact_mod_cast hk), w573381⟩

private theorem w263819 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem w676771 (hn : 0 < n) (hH : w472808 𝓜 I) (hc :
    w215010 I c) {b D
    k : ℕ}
    {P : w759676.w330045 (w702044 p) n Φ} (hP : w884518 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    w884518 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (w553746 hn a₁) - X (w553746 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, w666257⟩ := hP f
  have w094685 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have w009213 : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r w094685)
  let Z : Option Φ → w759676.w330045 (w702044 p) n (ζ ⊕ Option Φ) :=
      fun o => X (w553746 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => w014426 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := w161144 hR (w161144 (w809261 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (w809261 (hw none) (r * p ^ (n - 1) - i)))
    refine w076270 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub w009213]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u w167635
    have hinv := (hH _ _ T Θ v (w843271 hc S) w167635.1 w167635.2.1 w167635.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' w009213).symm⟩
    rw [map_mul, map_pow, map_sub, w666257 S T Θ v u w167635, hN, Nat.add_sub_cancel_left]
    simp only [w011551, v995985.w734346, v995985.w553362, WittVector.mul_coeff_zero,
        w332148, Z,
      map_mul, map_pow, map_sub, w695311]
    simp only [w553746, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact w263819 _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def w649679 (𝓜 : w759676.w972680 γ s Φ Unit) (c : γ → WittVector p (w702044 p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (w702044 p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem w343626 (𝓜 : w759676.w972680 γ s Φ Unit) (c : γ → WittVector p (w702044
    p)) (q : ℕ) :
    (w649679 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  w446767 _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem w375512 (hn : 0 < n) {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (w702044 p)) :
    ev (w702044 p) (fun _ : Fin s => n) T (w199037 p (fun _ : Fin s => n) (w702044 p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (w702044 p) (fun _ : Fin s => n) T).comp (w199037 p (fun _ : Fin s => n) (w702044 p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w199037, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (w317477 p (fun _ : Fin s => n) (w702044 p) l).coeff 0 = X (w553746 hn l) := by
      simp [w317477, hn, w553746]
    rw [hu, w695311]
    rfl
  exact DFunLike.congr_fun this h

private theorem w162280 (hn : 0 < n) (𝓜 : w759676.w972680 γ s Φ Unit) (c : γ → WittVector
    p (w702044 p)) {S
    : Type}
    [CommRing S] [Algebra (w702044 p) S] [CharP S p] (T : w300491 p (Fin s) S) :
    ev (w702044 p) (fun _ : Fin s => n) T (w199037 p (fun _ : Fin s => n) (w702044 p) (w649679 𝓜 c (p ^ (n - 1))))
        =
      (w002467
          (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [w375512 hn, w649679]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (w702044 p) →ₐ[w702044 p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [w002467, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [w002467, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section w817985
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : w759676.w972680 γ s
    Φ Unit}
  {𝒞 : v995985 Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (w702044 p)}

omit [Fact p.Prime] in
private theorem w050156 {J : v174850 fun _ : Fin s => n}
    {q : (v174850 fun _ : Fin s => n) × (v174850 fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : v957260 p 1 q.1 ≤ v957260 p 1 J ∧ v957260 p 1 q.2 ≤ v957260 p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, w731873]
  exact ⟨le_add_of_nonneg_right (w848617 _), le_add_of_nonneg_left (w848617 _)⟩

private theorem w124932 {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    w759676.w330045 (w702044 p) n (Fin
    s))
    (P : Y → w759676.w330045 (w702044 p) n Φ) (h : MvPolynomial (Fin s) (w702044 p)) (h0 : h ≠ 0) (w795580
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ w271546 p _ _ 1 e) (hP : ∀ y, w884518 𝓜 𝒞 p n c b D e (P y))
    (w107972 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S), w281707 𝓜 p c T Θ v
        →
      ev (w702044 p) _ T (w199037 p (fun _ : Fin s => n) _ h) = ∑ y, ev (w702044 p) _ T (A y) * ev (w702044 p) _ v (P
          y)) :
    w076653 𝓜 𝒞 p n c b D e := by
  let w679729 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (w679729.symm i), fun i => P (w679729.symm i), h, h0, w795580,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v w167635
  rw [w107972 S T Θ v w167635]
  exact (Equiv.sum_comp w679729.symm fun y => ev (w702044 p) _ T (A y) * ev (w702044 p) _ v (P y)).symm

end w817985

theorem w486112 : w407048 := by
  intro w313416 a G G' w878374 hJC w368594 hST w203611 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := w878374.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', w060663⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := w232013 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have w911673 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have w376869 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have w978335 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := w442213 hG g
    have := v119957 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := w877084 hG hg2 w978335
    have w004267 := v119957 hG h (by norm_num : 2 + 1 ≤ 9)
    have := w878374.2 g
    omega
  intro b p _ hp c hc w707638
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have w055743 : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := w664961 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have w624352 : G (b * g + 2 * g) ≤ G^[2] (g + b) := w134106 hG hg₁
  have w228860 : D' ≤ G^[2] (g + b) := w978335.trans (w496146 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := w877084 hG w624352 w228860
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (w705224 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (w878374.2 _)
  obtain ⟨P, hPdeg, w229202, w877698⟩ := w313416 γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc w707638
  have w618864 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, w936500, P', w218409, w595136, w003307⟩ :=
    w368594 γ Φ s 𝓜 I n (b * g + 2 * g) (w686104 hV w618864) hn (by omega) p c hc P hPdeg w229202
  obtain ⟨e₁, he₁, w655704⟩ := w203611 s n (G (b * g + 2 * g)) (by omega) hn
  have w941921 : e₁ ≤ G^[3] (g + b) := he₁.trans (w134106 hG w624352)
  have hpe : e₁ < p := (hfin _ (v119957 hG w941921 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, w767044, w768426, w640775, w817069⟩ := w655704 p hpe (w702044 p) N w595136 w936500
  obtain ⟨Δ, hΔ⟩ := w060663 p c hc
  have w560094 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := w442213 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, w505907⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (w686104 hV w560094) hn (by
      omega)
  choose! B w327331 w623360 using w505907 p c hc
  have w169809 : E ≤ G^[4] (g + b) := hE.trans (w134106 hG hg₂)
  have w948687 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let w786757 : w759676.w330045 (w702044 p) n Φ := X (w553746 hn a₁) - X (w553746 hn a₂)
  by_cases hδ : w649679 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v w167635
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
    exfalso
    have hu : IsUnit ((w002467
        (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (w167635.1.map WittVector.constantCoeff).pow _
    rw [← w162280 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine w124932 (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * w786757
          ^ (y.2.2 : ℕ))
    (h * w649679 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero w767044 (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add w768426 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((w343626 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := w475500 hG w169809 (hgx 4)
    have w911673 := w877084 hG (v119957 hG w941921 (by norm_num : 3 ≤ 5)) h5
    exact v119957 hG w911673 (by norm_num)
  ·
    intro y
    have hq := w050156 (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (w817069 y.1).1)).1 _ P' w218409
    refine w076270 (w161144 (w817069 y.1).2 (w327331 _ hmem y.2.2)) ?_
    have h4 := w134106 hG hg₂
    have h5 := w877084 hG (v119957 hG w941921 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (v119957 hG h5 (by norm_num))
  ·
    intro y
    have hq := w050156 (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (w817069 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P w877698
    have h2 := w676771 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans w948687)
    refine w331916 h2 (hfin _ ?_)
    have h3 := w877084 hG (v119957 hG hg₁ (by norm_num : 1 ≤ 2)) w228860
    have h4 := w877084 hG h3 (hgx 3)
    exact v119957 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v w167635
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
    have w755122 : Θ.coeff 0 = ev (w702044 p) _ v w786757 := by
      have hd := (hΘ (WittVector p S) _ T Θ v (w843271 hc S) w167635.1 w167635.2.1 w167635.2.2).1
      rw [← hd, map_sub, w695311, w695311]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, w162280 hn 𝓜 c T, w640775, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (w817069 i).1).2.2 N P P' w003307 S T Θ v w167635, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := w050156 (p := p) q.2
    have w500740 := w623360 _ ((hΔ _ (hq.2.trans (w817069 i).1)).1 _ P' w218409) S T Θ v w167635
    calc _ = ev (w702044 p) _ T (A i) * ev (w702044 p) _ v (Δ q.1.1 P) *
          ((w002467
              (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (w702044 p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [w500740, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, w755122]
          ring

end w403962.w820376.w057328
