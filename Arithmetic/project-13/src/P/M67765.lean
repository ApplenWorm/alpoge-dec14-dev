import P.M23488
import P.M34589
import P.M61759

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

def w347241 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : v973332 fun _ : σ => n) : v973332 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem w082368 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (w347241 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : v973332 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : v973332 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem w705017 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : v174850 fun _ : σ => n) :
    v957260 p ω (Finsupp.mapDomain (w347241 n e) a) = v957260 p (ω ∘ e) a := by
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : v973332 fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * w269440 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem w164061 {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (v973332 fun _ : σ => n) R} {b : v174850 fun _ : ι => n}
    (hb : b ∈ (rename (w347241 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (w347241 n e) a := by
  classical
  rw [support_rename_of_injective (w082368 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem w701161 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : w007973 K n σ}
    (hA : A ∈ w271546 p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ w271546 p _ K ω γ := by
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact w606670.1 hA a ha

theorem w550806 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : w007973 K n σ}
    (hA : A ∈ w360719 p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ w360719 p _ K ω γ := by
  refine w910113.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact w910113.1 hA a ha

omit [Fact p.Prime] in
theorem w932967 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (w347241 n e) ((w317477 p (fun _ : σ => n) R s).coeff j) =
        (w317477 p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem w619889 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((w317477 p (fun _ : σ => n) R s).coeff j) =
        (w317477 p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem w626043 (e : σ → ι) : pull p K n e = rename (w347241 n e) := by
  refine algHom_ext fun v => ?_
  have w573381 : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [w317477, WittVector.coeff_mk, w573381, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem w394340 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : w300491 p ι S) (A : w007973 K n σ) :
    ev K _ x (rename (w347241 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem w084816 {κ : Type} (e : σ → ι) (r : w300491 p κ (w007973 K n σ)) (F : w007973 K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def w593535 (e : σ → ι) : v129527 (w007973 K n σ) (fun _ : σ => n) →+* v129527 (w007973 K n ι) (fun _ : ι => n) :=
  (rename (R := w007973 K n ι) (w347241 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (w347241 n e)).toRingHom)

theorem w440039 (e : σ → ι) (A : w007973 K n σ) :
    w073250 p _ K (rename (w347241 n e) A) = w593535 K e (w073250 p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (w593535 K e)
      (w300491.map (C : w007973 K n σ →+* v129527 (w007973 K n σ) (fun _ : σ => n))
      (w317477 p (fun _ : σ => n) K) s) = w300491.map (C : w007973 K n ι →+* v129527 (w007973 K n ι) (fun _ : ι => n))
      (w317477 p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [w300491.map, WittVector.map_coeff, w593535, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, w932967]
  have h₂ : ∀ s : σ, WittVector.map (w593535 K e) (w317477 p (fun _ : σ => n) (w007973 K n σ) s) =
      w317477 p (fun _ : ι => n) (w007973 K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [w619889, w932967]
  have key : (w073250 p (fun _ : ι => n) K).toRingHom.comp (rename (w347241 n e)).toRingHom =
      (w593535 K e).comp (w073250 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [w593535, w073250, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, w073250, ev,
          aeval_X]
      rw [← WittVector.map_coeff (w593535 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem w635461 {e : σ → ι} (he : Function.Injective e) (I : v174850 fun _ : σ => n) (A : w007973 K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (w347241 n e) I) (pull p K n e A) := by
  rw [w626043]
  show rename (w347241 n e) ((w073250 p _ K A).coeff I) = (w073250 p _ K (rename (w347241 n e) A)).coeff _
  rw [w440039]
  simp only [w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (w082368 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem w312490 [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (w199037 p _ K h) = w199037 p _ K (rename e h) := by
  rw [w626043]
  have key : (rename (w347241 n e)).comp (w199037 p (fun _ : σ => n) K) =
      (w199037 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, w199037, aeval_X, rename_X, map_pow, w932967]
  exact DFunLike.congr_fun key h

theorem w933498 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : w300491 p κ (w007973 K n σ))
    (r' : w300491 p κ' (w007973 K n ι)) (k : ℕ) (w681963 : Function.Injective e')
    (hr : ∀ i, w439130.w966260.Core.w647678 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (w439130.w783971 p K n k r).map (pull p K n e).toLinearMap ≤ w439130.w783971 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (w347241 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact w550806 p K w681963 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact w701161 p K w681963 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [w394340, w084816]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end w439130.w966260.w279396

theorem w439130.w966260.w279396.w572395 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    w439130.w966260.v542217.w455595 p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (w347241 n e) I, ?_, fun A =>
      w635461 p K he I A⟩,
    fun S _ _ x A => by rw [w626043]; exact w394340 p K e x A, fun h => w312490 p K e h,
    fun e' r r' k w681963 hr => w933498 p K e e' r r' k w681963 hr⟩
  · rw [w626043]
    exact w701161 p K he τ γ hA
  · rw [w705017, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) I

def w078326 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (v174850 dep) :=
  (w563870 (p := p) (dep := dep) b).toFinset

def w861882 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (v174850 dep) :=
  (w078326 p dep t).filter fun I => v957260 p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w082873 {ζ : Type} (k : ℕ) (R : w007973 K n ζ) : w007973 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((w317477 p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - w724118 p a)) *
    ev K _ (fun w => w317477 p (fun _ : Option ζ => n) K (some w) * w588920 n
        (w317477 p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end w439130.w966260.w279396

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def w712334 {ι κ : Type} (w : ℝ) (r : w300491 p κ (w007973 K n ι)) : Submodule K (w007973 K n ι) :=
  (w548977 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def w649324 : WittVector p (w007973 K n (α ⊕ β)) := w092630 p K (fun a => w317477 p _ K (.inl a)) den

def v805014 : w300491 p (α ⊕ β) (w007973 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -w588920 n (w649324 p K n den)

def v209279 [Finite α] [Finite β] (t : ℕ) : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β) :=
  ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((w649324 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end w439130.w966260.w279396

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

def w126998 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  w647678 n (D * w588920 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def w347211 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (w007973 K n ι)),
  (∀ j < n, D.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (w588920 n D).coeff j ∈ w271546 p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-w588920 n D).coeff j ∈ w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w790259 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (w649324 p K n (β := β) den).coeff j ∈ w271546 p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ w271546 p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w186466 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : w300491 p κ (w007973 K n ι)) (i : κ)
  (Z : WittVector p (w007973 K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * w271546 p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w961100 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (v805014 p K n den num (.inr l)).coeff j ∈
      w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * w271546 p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w706934 : Prop := w347211 → w790259 → w186466 → w961100

def w831616 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : w007973 K n (α ⊕ β)),
  0 < n → w445050 p K n (β := β) den ≠ 0 → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
  ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num)
        (monomial I 1)) = 0

def w180145 : Prop := w126998 → w831616

def w518688 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : w007973 K n α) (A : w007973 K n (α ⊕ β)),
  v209279 p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * v209279 p K n den num t A

def w721636 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  v209279 p K n den num t 1 = w445050 p K n (β := β) den ^ (n * t)

def w524374 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : w007973 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ w271546 p _ K τ γ →
    v209279 p K n den num t A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def w768826 : Prop := w347211 → w790259 → w524374

def w376244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → w445050 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : w007973 K n (α ⊕ β)), t ≤ b → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
    w445050 p K n (β := β) den ^ (n * (b - t)) * v209279 p K n den num t A ∈
      w717044 p K n t b (rel p K n den num) * w271546 p _ K 1 (b + n * c * b : ℕ)

def w478137 : Prop := w831616 → w961100 → w790259 → w376244

end w439130.w966260.w279396

end

end

section

noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

theorem w363927 (hE : w126998) (hD : w347211) (hR : w790259)
    (hW : w186466)
    (hC : w706934) (hT : w180145) (hP : w518688) (h1 : w721636)
    (w542852 : w768826) (hRT : w478137) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum w640775
  exact ⟨v209279 p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => w542852 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum w640775 b A
        hb hA hV⟩

theorem w818269
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w332132 p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w425830 p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w455595 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), v462320 p K n) : v483322 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end w439130.w966260.w279396

end

end

section

noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 w439130.w966260.v542217 w439130.w966260.Core

theorem w238763 : w706934 := by
  intro hInv w831082 w668883 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (w649324 p K n (β := β) den).coeff j ∈
      w271546 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (w831082 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have w512847 := fun j hj => (hInv p K n (α ⊕ β) 1 c (w649324 p K n (β := β) den) hD j hj).2
  exact w668883 p K n (α ⊕ β) β (rel p K n den num) l (-w588920 n (w649324 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) w512847 j hj

end w439130.w966260.w279396

end

end
