module
public import P.M62110
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w748659
open AlgebraicGeometry NumberField TopologicalSpace w439130.V.w052580 w439130.V.w618655 w439130.v875870.w667230

variable {k : Type} [Field k] {V : w667230 k}

private theorem w693489 (x : V.X) : w784698 x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem w752185 {x : V.X} {u : V.K} (hu : w784698 x u) : ∀ m : ℕ, w784698 x (u ^ m)
  | 0 => by rw [pow_zero]; exact w693489 x
  | m + 1 => by rw [pow_succ]; exact (w752185 hu m).mul hu

private theorem w877445 {x : V.X} {u : V.K} (hu : w784698 x u) : ∀ m : ℤ, w784698 x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact w752185 hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (w752185 hu (m + 1)).v308409

private theorem w675812 {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, w784698 x (u a)) :
    w784698 x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact w693489 x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.v294081 F)

private theorem w958109 : P.v080867 1 = 1 := by
  rw [← map_one (algebraMap k V.K), v294081.v728586, map_one]

private theorem w797314 {u : V.K} (hu : w784698 P.pt u) :
    ∀ m : ℕ, P.v080867 (u ^ m) = P.v080867 u ^ m
  | 0 => by rw [pow_zero, pow_zero, w958109]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.w289981 (w752185 hu m).2.1 hu.2.1, w797314 hu m]

private theorem w939045 {u : V.K} (hu : w784698 P.pt u) :
    ∀ m : ℤ, P.v080867 (u ^ m) = P.v080867 u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, w797314 P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.w196657 (w752185 hu (m + 1)), w797314 P hu]

private theorem w214221 {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, w784698 P.pt (u a)) :
    P.v080867 (∏ a ∈ s, u a) = ∏ a ∈ s, P.v080867 (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w958109]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, w784698 P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.w289981 (hu a (Finset.mem_insert_self a s)).2.1 (w675812 s u hs).2.1, ih hs]

private theorem w331018 {σ : Type} (τ : σ → V.K) (hτ : ∀ j, w078076 P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    w078076 P.pt (MvPolynomial.aeval τ H) ∧
      P.v080867 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.v080867 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨w956822 _ _, ?_⟩
    rw [v294081.v728586]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(w461946 P.pt).add_mem hp.1 hq.1, by rw [P.w127389 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(w461946 P.pt).mul_mem hp.1 (hτ j), by rw [P.w289981 hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

private theorem w812091 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem w627644 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (w812091 hL w hx).ne' (w812091 hL w hy).ne']

private theorem w386339 : Real.log (w.norm 1) = 0 := by
  have h := w627644 hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem w335413 {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, w386339 hL w]; simp
  | m + 1 => by
    rw [pow_succ, w627644 hL w (pow_ne_zero m hx) hx, w335413 hx m]
    push_cast
    ring

private theorem w401654 {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, w335413 hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, w335413 hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem w333687 {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, w386339 hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w627644 hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem w708167 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem w718956 (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem w466648 : Real.log (w.bound 1) = 0 := by
  have h := w718956 hL w 1 1
  rw [mul_one] at h
  linarith

private theorem w956827 (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, w466648 hL w]; simp
  | m + 1 => by
    rw [pow_succ, w718956 hL w, w956827 N m]
    push_cast
    ring

private theorem w084563 {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, w466648 hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, w718956 hL w, ih]

end Norms

private theorem w998951 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' w837062 h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' w837062 m h' i) (not_le.2 hi))]

private theorem w765690 [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem w369102 [NumberField k] {q s : ℕ} (𝒜 : V.v420879 q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.v294081 F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : w877358 F) :
    ∃ i, 𝒜.w912014 P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.v080867 (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB w700477 j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => w700477 j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w634710 {ι : Type} [Fintype ι] (D : ι → V.v211053) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, w078076 x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).w660656 U (h a)) : ∀ x ∈ U.1, w078076 x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).w707000 x]
  rw [hsplit]
  exact (w461946 x).mul_mem (hreg x)
    (w675812 _ _ fun a _ => w877445 (hh a x hx) (n a)).2.1

private theorem w361804 [NumberField k] (hU : w064737) {q s : ℕ} (𝒜 : V.v420879 q s)
    (w713276 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.v211053) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ w784698 x f ∧
      (∀ a, x ∉ (D a).v843634) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → v992012 e H →
        w784698 x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ v992012 e H})
  have hΦ : Φ.Finite := (((w998951 e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact w765690 𝒜.independent hH.1 h
  obtain ⟨Z₁, w641926, w018198⟩ := h1 Φ hΦ h0
  choose Z₂ w369588 w311583 using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have w916030 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => w972705 (w713276 i).choose_spec)
  obtain ⟨Z, w512847, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [w641926, w916030, w369588 a])
  refine ⟨Z, w512847, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have w480935 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 w480935)
  · exact w018198 x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (w311583 a h))
  · exact fun H hH hb => w018198 x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end w439130.v875870.w748659

namespace w439130.v875870
open NumberField w439130.V.w052580 w439130.V.w618655 w667230 w748659

theorem w649111 : w748659 := by
  intro hL w552858 w241891 w133031 w577424 w472908 G w381350 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, w713276, heq⟩ := w552858 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.v074912 g := by
    choose w648733 hgs using fun i j => (w241891 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, w648733 i j, Nat.le_add_right _ _, fun i j => w968506 ?_ (hgs i j)⟩
    have h1 : w648733 i j ≤ ∑ j, w648733 i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, w648733 i j ≤ ∑ i, ∑ j, w648733 i j :=
      Finset.single_le_sum (f := fun i => ∑ j, w648733 i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.w817967 i) _).1
      (w634710 D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => w133031 k V (Fin s) (𝒜.t i) _ (hmem i) (v038148 (G g))
  choose N₂ hN₂ using fun a i =>
    w577424 k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.w817967 i)
      (v038148 (G g))
  obtain ⟨Z, w512847, w253622⟩ := w361804 w472908 𝒜 w713276 (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), w512847, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨w654338, hPf, hPs, w550723⟩ := w253622 P.pt hP
  have w525770 : ∀ i j, w078076 P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.w817967 i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (w654338 i)
  rcases w381350 g k V q s 𝒜 hg F P w654338 with ⟨H, w152520, w954584, w387121⟩ | hb
  · exfalso
    have w573381 := (w331018 P 𝒜.τ (fun j => w525770 0 (𝒜.base j)) H).2
    rw [w387121] at w573381
    exact (P.w603097.2 (w550723 H w152520 w954584)) w573381
  obtain ⟨i, hi⟩ := w369102 𝒜 P w654338 w
  have w700477 := hb w i hi
  have h1 := (hN₁ i F P w (w525770 i) w700477).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.v080867 (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (w654338 i) (hPs a) w700477
  have hu : ∀ a, w784698 P.pt (h a i) := fun a => by
    have he : w784698 P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (w654338 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).w707000 P.pt)] at this
  have hne' : ∀ a, P.v080867 (h a i) ≠ 0 := fun a => P.w603097.2 (hu a)
  have w029106 : P.v080867 f ≠ 0 := P.w603097.2 hPf
  have w107972 : P.v080867 (f * ∏ a, h a i ^ n a) = P.v080867 f * ∏ a, P.v080867 (h a i) ^ n a := by
    rw [P.w289981 hPf.2.1 (w675812 _ _ fun a _ => w877445 (hu a) (n a)).2.1,
      w214221 P _ _ fun a _ => w877445 (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => w939045 P (hu a) (n a))
  have w463900 : Real.log (w.norm (P.v080867 (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.v080867 f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.v080867 (h a i))) := by
    rw [w107972, w627644 hL w w029106 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      w333687 hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => w401654 hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.v080867 (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (w812091 hL w ?_) h1
    rw [w107972]
    exact mul_ne_zero w029106 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have w220495 : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.v080867 (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.v080867 (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [w718956 hL w, w084563 hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (w956827 hL w _ _).symm)
    rw [hi', w084563 hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => w708167 hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w220495 a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end w439130.v875870
