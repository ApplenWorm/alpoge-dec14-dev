module
public import P.M19796

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

namespace w831822

variable {ι : Type}

def w614688 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def w830928 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def w189317 (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] v129527 K (fun _ : ι => 2) :=
  aeval fun l => X (w614688 l)

def w298478 (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* v129527 K (fun _ : ι => 2) :=
  eval₂Hom (w189317 K).toRingHom fun l => X (w830928 l)

def w887490 (K : Type) [CommRing K] (m : ι →₀ ℕ) : v129527 K (fun _ : ι => 2) :=
  m.prod fun l e => X (w830928 l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem w889084 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem w282860 {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : v129527 K (fun _ : ι => 2)} (hQ : Q ∈ w271546 p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ w271546 p (fun _ : ι => 2) K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w760001 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    w189317 K f = rename w614688 f := by
  have h : w189317 K = (rename w614688 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [w189317]
  rw [h]

theorem w947975 :
    Function.Injective (w614688 : ι → v973332 (fun _ : ι => 2)) := fun l l' h => by
  simpa [w614688] using congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.1) h

theorem w679654 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    w189317 K f ∈ w271546 p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [w606670]
  intro a ha
  rw [w760001, support_rename_of_injective w947975] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w795580 : v957260 p 1 (Finsupp.mapDomain w614688 b) = (b.degree : ℝ) / p := by
    simp only [v957260, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [w614688, w269440, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [w795580]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem w531466 (K : Type) [CommRing K] (l : ι) :
    (X (w830928 l) : v129527 K (fun _ : ι => 2)) ∈ w271546 p (fun _ : ι => 2) K 1 1 := by
  rw [w606670]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [v957260, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [w269440, w830928, hp0]

theorem w860551 (K : Type) [CommRing K] :
    (1 : v129527 K (fun _ : ι => 2)) ∈ w271546 p (fun _ : ι => 2) K 1 0 := by
  rw [w606670]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [v957260]

theorem w706297 (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    w887490 K m ∈ w271546 p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (w830928 l) : v129527 K (fun _ : ι => 2)) ^ m l ∈
      w271546 p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w860551 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := w539713 (w531466 p K l) (m l)
      rw [mul_one] at h
      exact w294710 h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem w784932 (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    w298478 K Q = ∑ m ∈ Q.support, w189317 K (Q.coeff m) * w887490 K m := by
  rw [w298478, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : v897773 ι)

omit [Fintype ι] [DecidableEq ι] in
theorem w767004 {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w864128 (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    w189317 K (map (Int.castRingHom K) G) = aeval (fun l => X (w614688 l)) G := by
  rw [w189317, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w390454 (K : Type) [CommRing K] (l : ι) :
    (w317477 p (fun _ : ι => 2) K l).coeff 0 = X (w614688 l) := by
  simp [w317477, w614688]

omit [Fintype ι] in
theorem w382182 :
    V.w647281 p = w189317 (w080701.w702044 p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have w462571 := w767004 p (R := v129527 (w080701.w702044 p) (fun _ : ι => 2))
    (fun l => X (w614688 l)) V.Δ
  rw [w864128]
  refine Eq.trans ?_ w462571.symm
  rw [v897773.w647281, w199037, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [w390454, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem w900127 (i : V.dependent) :
    (V.v064536 p i).coeff 0 =
      w189317 (w080701.w702044 p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [w864128, v897773.v064536, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def w553100 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem w610471 (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem w701695 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem w775863 :
    (p : MvPolynomial (Fin 2) ℤ) * w553100 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (w701695 p)
  simpa [w553100] using h

theorem w506997 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (w553100 p) := by
  apply mul_left_cancel₀ (w610471 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (w775863 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [w701695]
  linear_combination -h1

theorem w331386 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem w498966 :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (w610471 p _) (w331386 p)

theorem w059716 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (w553100 p) := by
  rw [WittVector.add_coeff, w506997]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem v560718 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, w498966]
  simp [WittVector.peval, Function.uncurry]

theorem w032465 : (w553100 p).totalDegree ≤ p := by
  by_cases h0 : w553100 p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := w775863 p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * w553100 p).totalDegree = (w553100 p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem w304631 {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (w573381 : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w573381 s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem w617469 {R : Type} [CommRing R] [Algebra (w080701.w702044 p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (w080701.w702044 p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem w459099 (f : MvPolynomial ι ℤ) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (map (Int.castRingHom _) f) =
      w189317 (w080701.w702044 p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (w317477 p (fun _ : ι => 2) (w080701.w702044 p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (w614688 l) : v129527 (w080701.w702044 p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [w317477, WittVector.coeff_mk, w614688]
  have hf : ∀ y : v129527 (w080701.w702044 p) (fun _ : ι => 2),
      y ^ p = frobenius (v129527 (w080701.w702044 p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [w199037, w189317, w617469, w617469, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def w627361 (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) G).coeff 0 =
      w189317 (w080701.w702044 p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (w080701.w702044 p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (w080701.w702044 p), h.totalDegree ≤ p * D ∧
      (aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) G).coeff 1 =
        ∑ j : ι, w199037 p (fun _ : ι => 2) (w080701.w702044 p) (map (Int.castRingHom _) (pderiv j G)) *
          X (w830928 j) + w189317 (w080701.w702044 p) h

omit [DecidableEq ι] in
theorem w627361.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : w627361 p D G)
    (h : D ≤ D') : w627361 p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem w799033 (c : ℤ) : w627361 p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (fun _ : ι => 2)))
        (c : WittVector p (w080701.w702044 p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (w080701.w702044 p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, w189317, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, w189317, aeval_C]
    simp

omit [DecidableEq ι] in
theorem w644502 (l : ι) : w627361 p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [w317477, WittVector.coeff_mk, w189317, w614688]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [w317477, WittVector.coeff_mk, w830928]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem w583429 {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (w080701.w702044 p)) :
    w189317 (w080701.w702044 p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => w189317 (w080701.w702044 p) (v s)) q := by
  change (w189317 (w080701.w702044 p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem w627361.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : w627361 p D G)
    (hH : w627361 p D H) : w627361 p D (G + H) := by
  obtain ⟨w736210, w779249, w063175, w074307, w417284⟩ := hG
  obtain ⟨w152520, w830699, w668608, w006533, w119855⟩ := hH
  have w573381 : (fun s => w189317 (w080701.w702044 p)
      (![map (Int.castRingHom (w080701.w702044 p)) G, map (Int.castRingHom (w080701.w702044 p)) H] s)) =
      ![(aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) G).coeff 0,
        (aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact w736210.symm
    · exact w152520.symm
  refine ⟨?_, ?_, w063175 + w668608 + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (w080701.w702044 p)) G, map (Int.castRingHom (w080701.w702044 p)) H]
    (w553100 p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, w736210, w152520, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le w779249 w830699)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le w074307 w006533)) ?_)
    refine (w304631 _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (w032465 p))
    intro s; fin_cases s
    · exact w779249
    · exact w830699
  · rw [map_add, w059716, w417284, w119855, map_add, map_add, w583429, w573381]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem w627361.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : w627361 p D G)
    (hH : w627361 p E H) : w627361 p (D + E) (G * H) := by
  obtain ⟨w736210, w779249, w063175, w074307, w417284⟩ := hG
  obtain ⟨w152520, w830699, w668608, w006533, w119855⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (w080701.w702044 p)) G ^ p * w668608 +
    map (Int.castRingHom (w080701.w702044 p)) H ^ p * w063175, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, w736210, w152520, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add w779249 w830699)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (w080701.w702044 p)) G) p).trans
        (Nat.mul_le_mul_left p w779249)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (w080701.w702044 p)) H) p).trans
        (Nat.mul_le_mul_left p w830699)
      nlinarith
  · rw [map_mul, v560718, w736210, w152520, w417284, w119855, ← w459099,
      ← w459099]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, w459099]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem w106190 (l : ι) (e : ℕ) :
    w627361 p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact w799033 p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (w644502 p l)

omit [DecidableEq ι] in
theorem w262648 (m : ι →₀ ℕ) (c : ℤ) :
    w627361 p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have w728137 : ∀ s : Finset ι, w627361 p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact w799033 p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (w106190 p a (m a)).mul p ih
  have := (w799033 p c).mul p (w728137 m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem w982608 (G : MvPolynomial ι ℤ) :
    w627361 p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (w799033 (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (w627361 p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (w262648 p m _).mono p (le_totalDegree hm)

theorem w727971 (i : V.dependent) :
    ∃ h : MvPolynomial ι (w080701.w702044 p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.v064536 p i).coeff 1 = ∑ j, w199037 p (fun _ : ι => 2) (w080701.w702044 p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (w830928 j) +
        w189317 (w080701.w702044 p) h := by
  obtain ⟨-, -, h, hh, he⟩ := w982608 p (V.eqn i)
  exact ⟨h, hh, he⟩

end w831822

end w439130.w611278
