module
public import P.M28047
public import P.M29971
public import P.M21827

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307 w439130.w966260.w249689

namespace w378302

section w546284
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem w068503 (m : ℕ) (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1) := by
  simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem w075015 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1) ^ p ^ m := by
  rw [w199037, aeval_X, w068503, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem w296909 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * w269440 (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [w269440, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w846084.w182281
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => w075015 m l) hb
  have hw : v957260 (dep := fun _ : ι => m + 1) p τ (w846084.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    w846084.w720822 (fun l => w296909 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem w786542 (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p _ K ω t₀ := by
  have h := w094907 (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact w896042 hl h
end w546284

section w993968
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w923681 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → v129527 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact w860551 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w407040 {M : Submodule K (v129527 K dep)} {y : v129527 K dep} {s t : ℝ} (hy : y ∈ M * w271546 p dep K 1 s) :
    Submodule.span K {y} * w271546 p dep K 1 t ≤ M * w271546 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (w413573 hy hb)

theorem w562558 {A I S : Submodule K (v129527 K dep)} {x y : v129527 K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * w271546 p dep K 1 k) (hx : x ∈ (S ⊔ I) * w271546 p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * w271546 p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * w271546 p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (w896042 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (w407040 hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (w896042 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem w147493 {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (w606670.1 hQ) 0 (mem_support_iff.2 h)
  rw [v957260, map_zero] at h'
  linarith

theorem w948585 [IsEmpty (v973332 dep)] {ω : ι → ℝ} {P : v129527 K dep} (hP : P ∈ w360719 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (w910113.1 hP) 0 (mem_support_iff.2 h)
    rw [v957260, map_zero] at h'
    linarith
end w993968

section w903181

theorem w485515 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end w903181


section frobenius
variable {p : ℕ} [Fact p.Prime]

def w037445 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem w151993 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    w037445 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem w296524 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    w037445 (v129527 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => m + 1) K (y l)) P) =
      w199037 p (fun _ : ι => m + 1) K (rename y (map (w037445 K m) P)) := by
  have h : (w037445 (v129527 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => w317477 p (fun _ : ι => m + 1) K (y l)) =
      (w199037 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (w037445 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, w151993, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, w199037, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', w151993, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, w199037, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem w955726 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section w382262
variable {K σ μ : Type} [Field K]

theorem w723138 [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (w295639 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => w295639 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end w382262

def w925178 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : w007973 K n (v409706 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • w199037 p _ K (X ((.inr (.inr (.inr (b, j, false))) : v409706 α β μ), i))

def w841595 {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : w007973 K n ι) (h ℓ w : Fin d → w007973 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : w007973 K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem w000053 {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : w007973 K n ι) (h ℓ w : Fin d → w007973 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch w029224 w364621 : ℝ} (hg : g ∈ w271546 p _ K ω cg) (hh : ∀ i, h i ∈ w271546 p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ w271546 p _ K ω w029224) (hw : ∀ i, w i ∈ w271546 p _ K ω w364621) :
    w841595 g h ℓ w a G j ∈ w271546 p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * w029224 + G i * (d - 1) * w364621) else a * ch) := by
  unfold w841595
  refine w294710 hg (w923681 _ _ _ fun i _ => ?_)
  split_ifs
  · refine w294710 ?_ ?_
    · have h1 := w539713 (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := w923681 (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * w364621)
        fun i' _ => w539713 (hw i') (G i)
      refine w896042 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact w539713 (hh i) a
end degrees

section w427422
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem w190057 (ω : v409706 α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : w516845 (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ w271546 p _ K ω t₀ :=
  w786542 m ω _ (hω _).1 (hω _).2

theorem w713598 [CharP K p] (ω : v409706 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    w991323 (β := β) (μ := μ) p K (m + 1) den i ∈ w271546 p _ K ω (t₀ * N) := by
  have h := w296524 (K := K) m (fun l => (((.inl (.inl l)) : v409706 α β μ), i)) (den i)
  rw [w151993] at h
  rw [w991323, Nat.add_sub_cancel, h]
  refine w896042 (mul_le_mul_of_nonneg_left ?_ ht) (w094907 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((w955726 _ _).trans (hN i))

theorem w625416 [CharP K p] (ω : v409706 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    w076424 (β := β) (μ := μ) p K (m + 1) den E ∈ w271546 p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := w923681 Finset.univ
    (fun i => (w516845 (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * w991323 (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => w539713 (w294710 (w190057 ω hω 1 i) (w713598 ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem w472727 (ω : v409706 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    w881378 (β := β) (μ := μ) p K (m + 1) e f i ∈ w271546 p _ K ω (t₀ * κ) := by
  unfold w881378
  refine w896042 (mul_le_mul_of_nonneg_left ?_ ht) (w094907 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem w302792 [Fintype μ] (ω : v409706 α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → v409706 α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (y j, i)) ∈ w271546 p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w786542 m ω _ (h j).1 (h j).2)

theorem w146153 [CharP K p] (w546284 : w533142) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (w295639 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    w453350 (α := α) (β := β) p K (m + 1) mon f b i -
        (w199037 p _ K (X ((.inr (.inr (.inl b)) : v409706 α β μ), i)) * w881378 (β := β) (μ := μ) p K (m + 1) e f i +
          w516845 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * w925178 p K (m + 1) mon f b i) ∈
      w783971 p K (m + 1) k (w101140 p K (m + 1) den num e u a E mon) := by
  have hrel := (w546284 p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have w365541 : w881378 (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • w881378 (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [w723138 mon w295639 hsurj hf]
    simp only [w881378, map_sum, map_smul]
  rw [w365541]
  simp only [w453350, w925178, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end w427422

section w652370
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem w890903 {ι κ φ : Type} {k : ℕ} (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → v129527 K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ w271546 p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem w577862 (G : ℕ → ℕ) (j : ℕ) :
    v485645 (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, w516845 (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [v485645, w516845]

variable [Fact p.Prime]

theorem w260024 [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : v409706 α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : w007973 K n (v409706 α β μ × Fin d)}
    (h1 : y ∈ w271546 p _ K 1 k') (h2 : y ∈ w271546 p _ K (fun q : v409706 α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {v485645 (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      w783971 p K n k' (w101140 p K n den num e u a E mon) ⊔ w767405 p K n k' den num e u a E mon τ γ G (j + 1)) *
        w271546 p _ K 1 k') :
    y ∈ w767405 p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold w767405
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end w652370

end w378302

open w378302 in
theorem w081708 : w282373 := by
  intro w691511 w546284 d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := w691511 d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden w295639 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : w817672 (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [w817672, w076424]
    have e1 : w076424 (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [w076424]
    rw [e0]
    by_cases w528902 : 0 ≤ γ 0
    · unfold w767405
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w860551 (Nat.cast_nonneg _), w860551 w528902⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : v485645 (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [v485645]
      rw [hp]
      exact w375598 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ w767405 p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (v973332 fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [w948585 (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact w147493 (lt_of_not_ge w528902) (w890903 _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : w007973 K (m + 1) (v409706 α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have w578897 : 1 ≤ k' := by omega
    have w313712 : ∀ q : v409706 α β μ × Fin d,
        0 ≤ (1 : v409706 α β μ × Fin d → ℝ) q ∧ (1 : v409706 α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have w220635 : ∀ q : v409706 α β μ × Fin d, 0 ≤ (1 : v409706 α β μ × Fin d → ℝ) q ∧
        (1 : v409706 α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(w313712 q).1, (w313712 q).2.trans hc⟩
    let g := w076424 (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d) :=
      fun i => w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d) :=
      fun i => w453350 (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d) :=
      fun i => w199037 p _ K (X ((.inr (.inr (.inl (b i))) : v409706 α β μ), i))
    let w821038 : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d) :=
      fun i => w516845 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d) :=
      fun i => w925178 p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ w271546 p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine w896042 ?_ (w625416 1 zero_le_one w313712 den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have w424931 : ∀ j : Fin d, w841595 g hb ℓ w821038 a' G (j + 1) ∈ w271546 p _ K 1 k ∧
        w841595 g hb ℓ w821038 a' G (j + 1) ∈ (Submodule.span K {(∏ i, w821038 i) ^ G j} ⊔
          w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {w841595 g hb ℓ w821038 a' G j}) * w271546 p _ K 1 k :=
      hk p K _ (m + 1) (w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon)) g hb ℓ tb w821038 vb hg
        fun i => ⟨w896042 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (w472727 1 zero_le_one (fun q => (w313712 q).2) e (hhom i) i),
          w302792 1 _ _ i fun _ => w220635 _,
          w786542 m 1 _ (w220635 _).1 (w220635 _).2,
          w190057 1 w220635 3 i,
          w302792 1 _ _ i fun _ => w220635 _,
          w146153 w546284 w578897 den num e u mon w295639 hsurj (hhom i) (b i) i⟩
    have w443195 : ∀ j, j < d → w841595 g hb ℓ w821038 a' G j ∈
        (w767405 p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon)) * w271546 p _ K 1 c₁ →
        w841595 g hb ℓ w821038 a' G (j + 1) ∈ w767405 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := w424931 ⟨j, hj⟩
      refine w260024 (w896042 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := w000053 (fun q : v409706 α β μ × Fin d => τ q.1) g hb ℓ w821038 a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (w029224 := s) (w364621 := τ (.inr (.inl 3)))
          (w625416 _ ht (fun q => hτ q.1) den hden E)
          (fun i => w472727 _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => w302792 _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => w786542 m _ _ (hτ _).1 le_rfl)
        refine w896042 ?_ hF
        have hsum := w485515 (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have w538766 := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [w577862]
        exact w562558 (by omega) h2 hx
    have w264725 : ∀ j, j < d → w841595 g hb ℓ w821038 a' G (j + 1) ∈
        w767405 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine w443195 0 hj ?_
        have e0 : w841595 g hb ℓ w821038 a' G 0 = g * ∏ i, hb i ^ a' := by simp [w841595]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact w443195 (j + 1) hj (w375598 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : w841595 g hb ℓ w821038 a' G d = w817672 (β := β) p K (m + 1) den mon h a' E G b := by
      unfold w841595 w817672
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := w264725 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end w439130.v262029.w487073.w740849
