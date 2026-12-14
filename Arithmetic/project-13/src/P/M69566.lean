import P.M47699
import P.M23488
import P.M67784

section

noncomputable section
namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
open w439130.v896959 (w168457 w627752)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def w363468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (w007973 K n (α ⊕ β)), 𝒳 ≤ w271546 p _ K 1 k ∧ 𝒳 ≤ w271546 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ w271546 p (fun _ : α ⊕ β => n) K 1 k,
        w445050 p K n den ^ E * (Q - w397321 p K n u ^ a * B) ∈
      w783971 p K n k (rel p K n den num) * w271546 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      w445050 p K n den ^ E * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ w783971 p K n k (rel p K n den num)) * w271546 p _ K 1 k

def v861911 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → w007973 K n (α ⊕ β)) (A : Fin m → w007973 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ w271546 p _ K τ γ ∧ P i ∈ w271546 p _ K 1 k ∧ R i ∈ w271546 p _ K 1 k ∧ A i ∈ w271546 p _ K 1 k ∧
      w138053 p K n den num (P i - w397321 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w138053 p K n den num (w445050 p K n den * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure w980936 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : w627752 F ≤ ρ * J
  small : ∀ g, w168457 (c g) ≤ ρ * J
  size : ∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k
  w330723 : w021680 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, w021680 c (z ∘ .inl) den * z (.inr l) = w021680 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ v023688 M ≤ k * J

def w094033 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, w168457 (H.coeff a) ≤ r) ∧ eval y H = 0

def w836271 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * v023688 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (w080701.w702044 p),
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w452771 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ w168457 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ w627752 F ∧ ∀ x y : 𝓞 F,
  w168457 (x * y) ≤ w168457 x + w168457 y ∧ w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 ∧ w168457 (-x) = w168457 x ∧ 0 ≤ w168457 x ∧
  (y ≠ 0 → w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y) ∧ ht (x : F) ≤ w168457 x ∧
  v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * w168457 x ∧
  (x ≠ 0 → v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      w168457 (n : 𝓞 F) = v023688 n

abbrev v409706 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def w101214 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (v409706 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev v810589 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev v834387 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def v810589.v796865 {ι φ : Type} (f : φ) (s : Bool) : v810589 ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def v810589.v412643 {σ ν φ : Type} (o : Option σ) : v810589 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def w604323 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : v810589 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (v810589.v796865 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def w807485 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (num : v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R),
    (IsUnit (w021680 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → w930919 c t Θ 𝒜.W = 0 →
      let D := w021680 c t 𝒜.D
      let β := fun f => w930919 c t Θ (𝒜.β f)
      (IsUnit (w021680 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (v810589.v796865 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (w604323 A x D β 2 true)) ∧
      w021680 c' x den * x (.inl none) ^ e * ∏ f, β f =
        w021680 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * w604323 A x D β 2 true ∧
      (IsUnit (w021680 c' x den) → ∀ w : v834387 ζ φ → R,
          (∀ l, w021680 c' x den * w l = w021680 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (v810589.v796865 f s) * w930919 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * w604323 A x D β 2 true =
          x (.inr (.inr 0)) * (w604323 A x D β 3 false + w none * w604323 A x D β 2 true))

end w439130.V.v801307

end

end

section

noncomputable section
namespace w439130.V.v801307.w914032
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V

variable {p : ℕ} [Fact p.Prime]

def w243271 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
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
theorem w087503 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : w300491 p ι S)
    (l : ι) :
    ev K _ x ((w317477 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [w390454 hn]
  exact w695311 (K := K) x _

theorem w117167 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : w300491 p ι S)
    (l : ι) :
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

theorem w375483 {ι : Type} (hn : 0 < n) (l : ι) :
    w516845 p K n l ∈ w271546 p (fun _ : ι => n) K 1 1 :=
  w190057 hn 1 l

theorem w282860 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω a)
    (hab : a ≤ b) :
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
    exact w294710 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w083366 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : w300491 p ι S)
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
    w092630 p K x (specialize c F) = w021680
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (w092630 p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [w092630, w021680]
  exact DFunLike.congr_fun h F

theorem w666800 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : w300491 p ι S)
    (h : MvPolynomial ι K) : ev K _ x (w199037 p (fun _ : ι => n) K h) =
        aeval (fun l => w243271 p n S (x l)) h := by
  have : (ev K _ x).comp (w199037 p (fun _ : ι => n) K) = aeval fun l => w243271 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w199037, aeval_X, aeval_X]
    show ev K _ x (w516845 p K n l) = _
    exact w117167 hn x l
  exact DFunLike.congr_fun this h

theorem w905161 [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (w092630 p K (fun a => w317477 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      w271546 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (w092630 p K (fun a => w317477 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((w243271 p n (w007973 K n α)).comp (WittVector.map (algebraMap K (w007973 K n α))))
        (fun a => w516845 p K n a) F := by
    rw [← w519453, w092630, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((w243271 p n (w007973 K n α)).comp (WittVector.map (algebraMap K (w007973 K n α))))
      (F.coeff a) =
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

theorem w163654 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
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
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem w970078 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    v089293 e h ≠ 0 := by
  intro H
  have := w631035 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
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

theorem w423036 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem v467074 {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem w397572 {σ ν φ : Type} :
    Function.Injective (v810589.v412643 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [v810589.v412643]

def w618177 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → v810589 ι φ ⊕ v834387 ζ φ
  | none => .inl (v810589.v796865 f s)
  | some i => .inr (some (f, s, i))

theorem w698729 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (w618177 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [w618177]

section w738162
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def w600798 (j : Fin 4) (s : Bool) (R' : φ → w007973 K n (Option ζ)) :
    w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  ∑ f, w516845 p K n (.inl (.inr (.inl (f, j)))) * pull p K n (w618177 s f) (R' f)

def w982053 (R' : φ → w007973 K n (Option ζ)) : w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  w516845 p K n (.inl (.inr (.inr 1))) * w600798 p K n 2 true R'

def w990461 (R' : φ → w007973 K n (Option ζ)) : w007973 K n (v810589 ι φ ⊕ v834387 ζ φ) :=
  w600798 p K n 3 false R' + w516845 p K n (.inr none) * w600798 p K n 2 true R'

def w068763 {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ)
    (A' : w007973 K n (Option σ)) : w007973 K n (v810589 (σ ⊕ ν) φ) :=
  (w092630 p K (fun a => w317477 p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n v810589.v412643 A'
end w738162

end w439130.V.v801307.w914032

namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V w914032

end w439130.V.v801307

end

end

section

noncomputable section
namespace w439130.V.v801307
open MvPolynomial

namespace w966555

theorem w499047 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    w021680 c x (X v) = Sum.elim c x v := by
  simp [w021680]

theorem w663411 {γ ι ζ φ : Type} (𝒜 : v748001 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : w930919 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c t Θ q = w021680 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = w021680 c t (-𝒜.W.coeff 0) := by
    rw [w930919, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, w930919, Polynomial.eval₂_at_apply]

theorem w546326 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem w905933 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [w546326 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end w966555

end w439130.V.v801307

end

end
