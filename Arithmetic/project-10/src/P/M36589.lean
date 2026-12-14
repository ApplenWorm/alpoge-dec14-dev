module
public import P.M16869
public import P.M67784

@[expose] public section

noncomputable section
namespace w439130.V.v801307.w914032
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V

variable {p : ℕ} [Fact p.Prime]

def w243271 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w519453 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w243271 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : w007973 K n ι :=
  (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def w057773 {ι : Type} (hn : 0 < n) (l : ι) : v973332 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem w390454 {ι : Type} (hn : 0 < n) (l : ι) :
    (w317477 p (fun _ : ι => n) K l).coeff 0 = X (w057773 hn l) := by
  simp [w317477, hn, w057773]

omit [Fact p.Prime] in
theorem w087503 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : w300491 p ι S) (l : ι) :
    ev K _ x ((w317477 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [w390454 hn]
  exact w695311 (K := K) x _

theorem w117167 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : w300491 p ι S) (l : ι) :
    ev K _ x (w516845 p K n l) = w243271 p n S (x l) := by
  rw [w516845, map_pow, w087503 hn, w519453]

theorem w190057 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    w516845 p K n l ∈ w271546 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w516845, w390454 hn, X_pow_eq_monomial]
  refine w606670.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [w269440, w057773, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem w375483 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ w271546 p (fun _ : ι => n) K 1 1 :=
  w190057 hn 1 l

theorem w282860 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω a) (hab : a ≤ b) :
    A ∈ w271546 p _ K ω b :=
  w606670.2 fun c hc => (w606670.1 h c hc).trans hab

theorem w744031 {ι : Type} {ω : ι → ℝ} {A : w007973 K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ w548977 p _ K 1 c) : A ∈ w271546 p _ K ω (t₀ * c) := by
  refine w360855.w333856 (ω' := fun _ => t₀) hω le_rfl (w606670.2 fun a ha => le_of_eq ?_)
  rw [← w423200.1 h a ha]
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w923681 {ι α : Type} (s : Finset α) (A : α → w007973 K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ w271546 p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ w271546 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w083366 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : w300491 p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((w092630 p K (fun a => w317477 p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (w092630 p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (w092630 p K (fun a => w317477 p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (w092630 p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [w092630, WittVector.map_coeff]
    · simp [w092630, w087503 hn]
  exact DFunLike.congr_fun h F

theorem w830735 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    w092630 p K x (specialize c F) = w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (w092630 p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [w092630, w021680]
  exact DFunLike.congr_fun h F

theorem w666800 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : w300491 p ι S)
    (h : MvPolynomial ι K) : ev K _ x (w199037 p (fun _ : ι => n) K h) = aeval (fun l => w243271 p n S (x l)) h := by
  have : (ev K _ x).comp (w199037 p (fun _ : ι => n) K) = aeval fun l => w243271 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w199037, aeval_X, aeval_X]
    show ev K _ x (w516845 p K n l) = _
    exact w117167 hn x l
  exact DFunLike.congr_fun this h

theorem w905161 [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (w092630 p K (fun a => w317477 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      w271546 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (w092630 p K (fun a => w317477 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((w243271 p n (w007973 K n α)).comp (WittVector.map (algebraMap K (w007973 K n α))))
        (fun a => w516845 p K n a) F := by
    rw [← w519453, w092630, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((w243271 p n (w007973 K n α)).comp (WittVector.map (algebraMap K (w007973 K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [w519453, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (w282860 (w923681 _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => w539713 (w375483 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def v089293 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem w163654 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem v786488 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (v089293 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := w163654 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem w631035 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (v089293 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [v089293, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := w163654 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem w970078 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    v089293 e h ≠ 0 := by
  intro H
  have := w631035 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem w315789 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : w007973 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : w300491 p (α ⊕ β) S),
      (w092630 p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, w092630 p K (x ∘ Sum.inl) den * x (.inr l) = w092630 p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    w138053 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have w428092 : ∀ F, w092630 p K (w300491.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (w092630 p K (x ∘ Sum.inl) F) := by
    intro F
    have : w092630 p K (w300491.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (w092630 p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [w092630, WittVector.map_coeff]
      · simp [w092630, w300491.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (w300491.map (j : S →+* AlgebraicClosure S) x)
    (by rw [w428092, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [w428092, w428092, ← hrel l, map_mul]; rfl)
  rw [← w968919] at key
  exact hj (by rw [key, map_zero])

theorem w423036 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem v467074 {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem w397572 {σ ν φ : Type} : Function.Injective (v810589.v412643 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [v810589.v412643]

def w618177 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → v810589 ι φ ⊕ v834387 ζ φ
  | none => .inl (v810589.v796865 f s)
  | some i => .inr (some (f, s, i))

theorem w698729 {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (w618177 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [w618177]

section w738162
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def w600798 (j : Fin 4) (s : Bool) (R' : φ → w007973 K n (Option ζ)) : w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  ∑ f, w516845 p K n (.inl (.inr (.inl (f, j)))) * pull p K n (w618177 s f) (R' f)

def w982053 (R' : φ → w007973 K n (Option ζ)) : w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  w516845 p K n (.inl (.inr (.inr 1))) * w600798 p K n 2 true R'

def w990461 (R' : φ → w007973 K n (Option ζ)) : w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  w600798 p K n 3 false R' + w516845 p K n (.inr none) * w600798 p K n 2 true R'

def w068763 {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ)
    (A' : w007973 K n (Option σ)) : w007973 K n (v810589 (σ ⊕ ν) φ) :=
  (w092630 p K (fun a => w317477 p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n v810589.v412643 A'
end w738162

end w439130.V.v801307.w914032

namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V w914032

open Classical in
theorem w904249 : w550979 := by
  intro w564485 bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨w445246, w627057, -⟩ := bound (Option γ) (v810589 (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + w445246, fun p _ c' c hc m Q A R h h0 he w640775 w180920 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, w275348, w798851⟩ := w564485 p (w080701.w702044 p) n
  choose R' hR' using fun i f => w798851 k (R i f) hn ((w180920 i).2 f).1
  choose A' hA' using fun i => w798851 k (A i) hn (w180920 i).1
  have hk : ((n * k + 2 + w445246 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have w595136 : (0 : ℝ) ≤ w445246 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, pull p _ n (w618177 (ι := σ ⊕ ν) b f) (R' i f) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact w360855.w123060 (hR' i f).1)
  have w703883 : ∀ i j b, w600798 p (w080701.w702044 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => w294710 (w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, pull p _ n (w618177 (ι := σ ⊕ ν) true f) (R' i f) ∈
      w271546 p (fun _ => n) (w080701.w702044 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w698729 true f)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S]
      (x : w300491 p (v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ) S),
      (w092630 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, w092630 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        w092630 p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (w080701.w702044 p) _ x (w982053 p _ n (R' i) -
        w516845 p _ n (.inl (.inr (.inr 0))) * w990461 p _ n (R' i)) = 0) ∧
      ev (w080701.w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den) *
          w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h)) -
        ∑ i, pull p _ n Sum.inl (w068763 p _ n c' cof (A' i)) * w982053 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    simp only [w830735] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c' g) with w234599
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g) with hcc
    have hden : IsUnit (w021680 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨w047007, w141814⟩ := hN.exists_left_inv
    have w947729 : w047007 * x (.inl (.inl none)) = 1 := w141814
    set t : σ ⊕ ν → WittVector p S := fun l => w047007 * x (.inl (.inl (some l))) with w467053
    have w626819 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * w947729
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -w021680 cc t (𝒜.W.coeff 0) with w407176
    have hΘ : w930919 cc t Θ 𝒜.W = 0 := by
      rw [w930919, 𝒜.monic.eq_X_add_C hW]
      simp [w407176]
    obtain ⟨hunit, w759487, w317217⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ w626819 ht hΘ
    obtain ⟨-, -, hD, hB, w247376, -, -⟩ := hunit.1 hden
    obtain ⟨hz, w400209⟩ := (w317217 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz w400209 w759487 w247376
    obtain ⟨w367326, w219030⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) =
        w243271 p n S (w367326 * w930919 cc t Θ (𝒜.β f)) *
          ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((w180920 i).2 f).2 S t Θ _ _ (v467074 hD) hΘ
        (fun j => w423036 w219030 _) (w423036 w219030 _)
    have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (v810589.v796865 f b)) * (w367326 * w930919 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
    have w666257 : ∀ i f b, ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) =
        w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
          ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(w275348 _ (w698729 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ w618177 b f) _ (v467074 (w247376 f b)) (fun j => w395399 f b j)
    have hd : w243271 p n S w367326 * w243271 p n S (w021680 cc t 𝒜.D) = 1 := by
      rw [← map_mul, w219030, map_one]
    have w459039 : ∀ i f b, ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) = w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
          w243271 p n S (w021680 cc t 𝒜.D) * ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [w666257, hQ i f, map_mul]
      linear_combination -(w243271 p n S (x (.inl (v810589.v796865 f b))) ^ (n * k) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) *
        ev (w080701.w702044 p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f))) *
          ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (w604323 (n * k) (x ∘ Sum.inl) (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) j b) *
          ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, w243271 p n S (w930919 cc t Θ (𝒜.β f'))) * w459039 i f b
    have w728137 : ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w243271 p n S)).ne_zero
    have w152260 := congrArg (w243271 p n S) w400209
    have w303391 := congrArg (w243271 p n S) w759487
    simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
    have w497699 : ∀ i (j : Fin 4) b, ev (w080701.w702044 p) _ x (w600798 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (w080701.w702044 p) _ x (pull p _ n (w618177 b f) (R' i f)) := fun i j b => by
      simp only [w600798, map_sum, map_mul, w117167 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, w982053, w990461, map_mul, map_add, map_mul, w497699, w497699, w117167 hn,
        w117167 hn, w117167 hn]
      refine (mul_left_inj' w728137).1 ?_
      rw [zero_mul]
      linear_combination w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * w243271 p n S (x (.inr none)) * hL i 2 true +
        ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) * w152260
    ·
      have w711256 : ev (w080701.w702044 p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) den) := by
        rw [w445050, map_pow, w083366 hn Sum.inl, w830735]
        rfl
      have w514821 := w666800 (K := w080701.w702044 p) hn (fun l => t (.inl l)) h
      have w274873 : ev (w080701.w702044 p) (fun _ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ => n) x
          (w199037 p _ _ (rename (fun s => Sum.inl (v810589.v412643 s)) (v089293 e h))) =
          w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) *
            ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [w666800 hn, aeval_rename, w631035 he _ (fun l => w243271 p n S (t (.inl l))) (fun l => by
          show w243271 p n S (x (.inl (.inl (some (.inl l))))) =
            w243271 p n S (x (.inl (.inl none))) * w243271 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← w514821, w640775, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (w080701.w702044 p) _ x (pull p _ n Sum.inl (w068763 p _ n c' cof (A' i))) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(w275348 _ Sum.inl_injective).2.2.1, w068763, map_mul, map_pow,
          w083366 hn (fun a => a), (w275348 _ w397572).2.2.1, w830735,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ v810589.v412643) (fun l => t (.inl l)) (v467074 hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, w711256, w274873, map_sum]
      simp only [map_mul, hAv, w982053, w117167 hn, w497699]
      refine (mul_left_inj' w728137).1 ?_
      rw [zero_mul]
      have hs : (∑ i, w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i)) * (w243271 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (w080701.w702044 p) _ x (pull p _ n (w618177 true f) (R' i f)))) *
            ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            w243271 p n S (x (.inl (.inr (.inr 1)))) * w243271 p n S (w604323 (n * k) (x ∘ Sum.inl)
              (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) * ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) * w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (w080701.w702044 p) _ (fun l => t (.inl l)) (A i) *
        ev (w080701.w702044 p) _ (fun l => t (.inl l)) (Q i)) * w303391 - hs
  refine ⟨m, fun i => w982053 p _ n (R' i), fun i => w990461 p _ n (R' i),
    fun i => w068763 p _ n c' cof (A' i), v089293 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    w970078 he h0, v786488 he,
    w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine w282860 (w294710 (w190057 hn τ _) (Submodule.sum_mem _ fun f _ =>
      w294710 (w282860 (w190057 hn τ _) (hτ f).2.1) (w146279 i f))) (le_of_eq ?_)
    ring
  · exact w282860 (w294710 (w375483 hn _) (w703883 i 2 true)) (by linarith)
  · exact add_mem (w282860 (w703883 i 3 false) (by linarith))
      (w282860 (w294710 (w375483 hn _) (w703883 i 2 true)) (by linarith))
  · refine w282860 (w294710 (w905161 hn _)
      ((w275348 _ w397572).1 1 _ _ (by rw [Pi.one_comp]; exact w360855.w123060 (hA' i).1))) ?_
    have := w627057 (WittVector p (w080701.w702044 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ w445246 := by exact_mod_cast this
    linarith
  · exact w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end w439130.V.v801307
