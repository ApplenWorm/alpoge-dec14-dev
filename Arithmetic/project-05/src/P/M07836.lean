import P.M55407
import P.M19585

section

open w403962.w732699
namespace w595962

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def w141948 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def v820865 {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem w173689 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem w650039 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem w045954 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, v820865 ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [v820865]⟩

omit [Fintype I] [DecidableEq I] in
private theorem w117230 (a : w882018 (Fin h)) :
    a ∈ w429632 (Fin h) ↔ ∀ i, v820865 ε i a ∈ w429632 (Fin g) := by
  simp only [w429632, v820865, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem w730365 (w976298 : ∀ i, w021954 (Ω i)) :
    w021954 (w141948 ε Ω) := by
  have hs : (w141948 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (w976298 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (w141948 ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [w141948, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, w173689 ε]
  simp only [w650039]
  refine Finset.sum_pos' (fun i _ => (w976298 i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (w976298 _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem w845043 (a b : w882018 (Fin h)) :
    w126535 a b = ∑ i, w126535 (v820865 ε i a) (v820865 ε i b) := by
  simp only [w126535, w173689 ε a.1, w173689 ε a.2,
    Finset.sum_sub_distrib, v820865]

omit [DecidableEq I] in
private theorem w000318 (a b : w340506 (Fin h)) :
    w040172 a b = ∑ i, w040172 (v820865 ε i a) (v820865 ε i b) := by
  simp only [w040172, w173689 ε a.1, w173689 ε a.2,
    Finset.sum_sub_distrib, v820865]

omit [DecidableEq I] in
private theorem w321225 (t : I → ℂ) : w244397 (∑ i, t i) = ∏ i, w244397 (t i) := by
  simp only [w244397, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem w840369 :
    ∃ Q : w882018 (Fin h) ⧸ w429632 (Fin h) ≃+ (I →
    w882018 (Fin g) ⧸ w429632 (Fin g)),
    ∀ (a : w882018 (Fin h)) i, Q a i = (v820865 ε i a : w882018 (Fin g)) := by
  let φ : w882018 (Fin h) →+ (I → w882018 (Fin g) ⧸ w429632 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (v820865 ε i a : w882018 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := w045954 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : w429632 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [w117230 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem w844408 {F : I → w340506 (Fin g) → ℂ} (hF : ∀ i,
    w463289 (Ω i) (w429632 _) q (F i)) :
    w463289 (w141948 ε Ω) (w429632 _) q fun x => ∏ i, F i (v820865 ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : w340506 (Fin h)) (i : I) :
      (fun k => w635763 (w141948 ε Ω) a (ε.symm (k, i))) = w635763 (Ω i)
        (v820865 ε i a) :=
    congrArg (· + w903786 (v820865 ε i a).2) (w650039 ε Ω
      (w903786 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, w173689 ε (w903786 a.1), Finset.mul_sum, w321225,
      Finset.prod_mul_distrib]
    rfl
  · simp only [w360844, w000318 ε, Complex.ofReal_sum, Finset.mul_sum,
      w321225, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((w117230 ε l).1 hl i))
      (v820865 ε i a)

omit [DecidableEq I] in
theorem w455729 {F : I → w340506 (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : w340506 (Fin h) => ∏ i, F i (v820865 ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := w045954 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end w595962

end

section

open w403962.v724242
namespace w595962

def w296817 (g d t : ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K), Module.finrank ℚ K ≤ d →
  w752377 A ≤ g → {P : w511088 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : w620177 A | IsOfFinAddOrder P ∧ ∀ s : w115993 K, s • P = P}.encard ≤ t

end w595962

end

section

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem w958187 (X : w544855 g k Γ) (c₀ : c ≠ 0)
    {S T : Set (w882018 (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have w174628 : ∀ y : w882018 (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : v892385 (Fin g) (c * k),
    y = (k • w560311 b : w882018 (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      w869103.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (w869103.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (w882018 (Fin g) ⧸ X.lattice) × v892385 (Fin g) (c * k)) :
    w882018 (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • w560311 x.2 : w882018 (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := w174628 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def v478784 (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem w975252 (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((v478784 c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (v478784 c B G x))

private theorem w538388 {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((v478784 c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := w470174.w749405 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (w470174.w760388 .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (w470174.w760388 .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    w470174.w366488 (w470174.w912365 a k) .fst
  w470174.w028404 (w470174.w976327 (h := v478784 c B)
    ((w470174.w912365 (w470174.w912365 k k) a).pair
      (w470174.w912365 (w470174.w028404 .snd)
      (w470174.w760388 (w470174.w760388 b
      (w470174.w912365 p p)) (.const 1)))) .succ (.const _))

theorem w352552 (restrict : w436017) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : w544855 g k ⊤), g + k ≤ t → X.v144756.encard ≤ B t ∨
      ∃ p, X.w826904 p (c t) ∧ ∀ y ∈ X.v144756, ∃ a, c t • y = (p a : w882018 (Fin g)))
    (G j a : ℕ) (X : w544855 g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.v144756.encard ≤ ((v478784 c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (w975252 c B G j
        (v478784 c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (v478784 c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((w958187 X (c₀ (G + k)) (T := {y ∈ X.v144756 | ∃ a,
      y = (p a : w882018 (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.v144756.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem w344210 {K : w158202} (A : w440208 K) :
    {P : w511088 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : w620177 A | IsOfFinAddOrder P ∧ ∀ s : w115993 K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := w511088.w560990 A (algebraMap K w687479) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      w511088.ext ?_⟩) fun P _ Q _ e => w511088.ext ?_
  · change w134788 (s.1 : w687479 →+* w687479) ≫ w134788 (algebraMap K w687479) ≫ P.v036027 =
      w134788 (algebraMap K w687479) ≫ P.v036027
    rw [← Category.assoc, w134788, w134788, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      w001536]
  · have : Flat (w134788 (algebraMap K w687479)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (w134788 (algebraMap K w687479)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (w134788 (algebraMap K w687479))
    exact (cancel_epi (w134788 (algebraMap K w687479))).1 (congrArg w511088.v036027 e)

theorem w036698 (start : w941755) (induced : w482153) (zero : w470843)
    (restrict : w436017) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : w544855 g k ⊤), g + k ≤ t → X.w948751 (r t) → X.v144756.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      w296817 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : w544855 g 1 ⊤), g ≤ G → X.v144756.encard ≤ T G := by
    refine ⟨_, fun hc => w538388 (c := fun t => (H (t + r t)).factorial)
      (w470174.w910520 (hH.comp (w470174.w760388 .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (w352552 restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (w470174.w912365 (w470174.w912365 (.const 8) .fst)
      (hD.comp (w470174.w760388 .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(w344210 A).trans k, k⟩

end w595962

end
