import P.M69566
import P.M52590
import P.M21827
import P.M44118
import P.M01568
import P.M93537
import P.M91635

section

noncomputable section
namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w338814
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w282860 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ w271546 p _ K ω y := w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

theorem w923681 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → w007973 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ w271546 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ w271546 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w300165 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → w007973 K n ι)
    (h : ∀ j, A j ∈ w271546 p _ K ω γ) : ∏ j, A j ∈ w271546 p _ K ω (a * γ) := by
  have := w923681 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem w413573 {ι : Type} {M : Submodule K (w007973 K n ι)} {c c' : ℝ} {x y : w007973 K n ι}
    (hx : x ∈ M * w271546 p _ K 1 c) (hy : y ∈ w271546 p _ K 1 c') : x * y ∈ M * w271546 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (w294710 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem w446490 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    w783971 p K n b r * w271546 p _ K 1 c ≤ w783971 p K n k r * w271546 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      w282860 h (by exact_mod_cast hb)))
    fun _ h => w282860 h hc

def v412643 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : v973332 fun _ : ι => n := ⟨(l, j), h⟩

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : w007973 K n ι :=
  (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def w541857 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w851645 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w541857 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem w465393 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ w271546 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (w317477 p (fun _ : ι => n) K l).coeff 0 = (X (v412643 l 0 hn) : w007973 K n ι) := dif_pos hn
  rw [w516845, hu, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [w269440, v412643, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem w686671 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((w317477 p (fun _ : α => n) K a).coeff j) =
      (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = X (v412643 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem w108034 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → w007973 K n (α ⊕ β)) (g : w007973 K n (α ⊕ β))
    (h : ∀ j, w138053 p K n den num (P j - g * R j)) :
    w138053 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem w337314 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : w007973 K n (α ⊕ β)} (a : ℕ) (h : w138053 p K n den num (Y - Z)) :
    w138053 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem w687279 {α β : Type} (u : α) :
    w397321 p K n (β := β) u = pull p K n Sum.inl (w516845 p K n u) := by
  rw [w516845, map_pow, w686671]
  rfl

theorem w664838 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    w445050 p K n (β := β) den =
      pull p K n Sum.inl ((w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, w445050]
  congr 1
  have w428092 : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (w092630 p K (w317477 p (fun _ : α => n) K)) = w092630 p K fun a =>
          w317477 p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact w686671 a j
  rw [← w428092, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem w974630 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : w445050 p K n (β := β) den ∈ w271546 p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : w445050 p K n (β := β) den =
      ((w541857 p n (w007973 K n (α ⊕ β))).comp
          (w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, w092630, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((w541857 p n (w007973 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (w007973 K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (w007973 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, w851645, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w282860 (w923681 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => w539713 (w465393 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end w338814

end w439130.V.v801307

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.V.v801307.w468141
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.w249689

section w546284
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def w299630 (m : ℕ) (l : ι) : v973332 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem w068503 (m : ℕ) (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (w299630 m l) := by
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem w075015 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (w299630 m l) ^ p ^ m := by
  rw [w199037, aeval_X, w068503, Nat.add_sub_cancel]

theorem w296909 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * w269440 p (w299630 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [w269440, w299630, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w125452 (m : ℕ) {κ : Type} (r : w300491 p κ (v129527 K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ w783971 p K (m + 1) k r := by
  have hd : v957260 p (1 : κ → ℝ)
      (Finsupp.single (w299630 m i) (p ^ m)) = 1 := by
    rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
    exact w296909 m 1 i
  have hs : ∀ a ∈ (X (w299630 m i) ^ p ^ m :
      v129527 K fun _ : κ => m + 1).support, a = Finsupp.single (w299630 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (w299630 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨w910113.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (w299630 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w846084.w182281
    (f := fun l => w299630 m l) (e := fun _ => p ^ m)
    (fun l => w075015 m l) hb
  have hw : v957260 p τ (w846084.up (fun l => w299630 m l)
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
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end w546284

section frobenius
variable {p : ℕ} [Fact p.Prime]

def w280455 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem w567809 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    w280455 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem w244309 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    w280455 (v129527 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => m + 1) K (y l)) P) =
      w199037 p (fun _ : ι => m + 1) K (rename y (map (w280455 K m) P)) := by
  have h : (w280455 (v129527 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => w317477 p (fun _ : ι => m + 1) K (y l)) =
      (w199037 p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (w280455 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, w567809,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, w199037, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', w567809, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, w199037, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem w372345 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    w445050 p K (m + 1) (β := β) den = w199037 p _ K (rename Sum.inl (map (w280455 K m) den)) := by
  rw [← w244309 m Sum.inl den, w567809, w445050, w092630, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem w264736 {α β : Type} (n : ℕ) (a : α) : w397321 p K n (β := β) a =
    w199037 p _ K (X (.inl a)) := by
  rw [w397321, w199037, aeval_X]

theorem w342021 {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    w199037 p (fun _ : ι => m + 1) K (rename (y q) (map (w280455 K m) (Rel q))) ∈
      w783971 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← w244309, w567809]
  exact w125452 m _ k q hk

theorem w889084 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem w786542 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p _ K τ (τ l) := by
  have h := w094907 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w751216 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem w634049 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (w317477 p (fun _ : σ => n) K l) =
        w317477 p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (w317477 p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [w317477, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact w695311 _ _
  · simp only [w317477, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem w003238 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, w751216]
  · funext l
    exact w634049 n e (y l)
end pull

section w993968
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w615887 {M : Submodule K (v129527 K dep)} {x y : v129527 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ w271546 p dep K 1 c)
    (hy : y ∈ w271546 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * w271546 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine w896042 ?_ (w294710 (w539713 hx i) (w539713 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end w993968

end w439130.V.v801307.w468141

end

end

noncomputable section
namespace w439130.V.v801307
open NumberField Module w439130.v896959 w439130.F w351061

theorem w726462 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ w168457 x := by
  have h := w558565 F x 1 one_ne_zero
  have w477261 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : w370835 (1 : 𝓞 F) = 0 := by simp [w370835]
  rw [w477261, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w168457 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold w168457
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (w577574 w _))
  rw [← Finset.sum_mul, w889461] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * w168457 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem w347384 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = w370835 x := by
  unfold v023688 w370835
  rw [max_eq_right (w315140.w630491 x hx)]

theorem w692435 : w291650 := by
  intro F _ _
  refine ⟨w116434, fun x y => ?_⟩
  obtain ⟨hmul, w081924, hneg, hnn, w157548, hnorm, -, hint⟩ := w220073 F x y
  refine ⟨hmul, w081924, hneg, hnn, w157548, w726462 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * w168457 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [v023688] using this
    · rw [w347384 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [w347384 x hx, w961397 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, w601612 hL⟩
    have h1 : w (x : F) ≤ Real.exp (w168457 x) := by
      unfold w168457
      rw [Real.exp_log (by positivity)]
      exact (w577574 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end w439130.V.v801307

end
