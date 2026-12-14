import P.M96474
import P.M43630

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)
open E (w870640)
open w926680 (w871141)

abbrev w509195 := ℂ ≃+* ℂ
section
variable {F : w870640} {σ τ ρ : w509195} {a c : Type}
theorem w548210 {A : Matrix a c ℂ} (h : w650035 F A) (e : w822690 F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem w396956 : w822690 F σ σ := fun _ _ => rfl
theorem w398216 (e : w822690 F σ τ) : w822690 F τ σ := fun z m => (e z m).symm
theorem w950208 (e : w822690 F σ τ) (e' : w822690 F τ ρ) : w822690 F σ ρ := fun z m => (e z m).trans (e' z m)
theorem w138079 : w822690 F (σ.trans τ.symm) (.refl ℂ) ↔ w822690 F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem w540095 {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : w650035 F A) (q : w650035 F B) : w650035 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem w454989 (σ : w509195) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem w489005 (σ : w509195) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem w125672 (σ ρ : w509195) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := w489005 ρ (A.map σ)
theorem w085679 (σ : w509195) (A : Matrix a c ℚ) : (w871141 A).map σ = w871141 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem w210872 {n : ℕ} {U : w508236 n} (σ : w509195) {x : w295602 n ℂ} (m : x ∈ v015092 U) : σ ∘ x ∈ v015092 U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ v015092 U) ?_ (by simp [v098781]) (fun x y _ _ p q => v689061 σ x y ▸ add_mem p q)
    (fun t x _ p => w921474 σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [v337716, w729349]⟩
variable {l : ℕ} [Fact l.Prime] {v : v921748 l}
theorem w306792 : v.v821721 (.refl ℂ) := fun _ => rfl
theorem w239863 (h : v.v821721 ρ) : v.v821721 ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem w116623 (h : v.v821721 ρ) (h' : v.v821721 τ) : v.v821721 (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem w619954 (h : v.v821721 ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem w933837 (h : v.v821721 ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem w717835 (h : v.v821721 ρ) {r : ℝ} {y : a → ℂ} : v080436 v.toVal r (ρ ∘ y) ↔ v080436 v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem w599121 (h : v.v821721 ρ) {r : ℝ} {A : Matrix a c ℂ} : w779333 v.toVal r (A.map ρ) ↔ w779333 v.toVal r A := forall_congr' fun _ => w717835 h
theorem w106565 {r : ℝ} {y : a → ℚ_[l]} : v080436 v.toVal r (v.κ ∘ y) ↔ v080436 (w972854 l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem w613336 {r : ℝ} {A : Matrix a c ℚ_[l]} : w779333 v.toVal r (A.map v.κ) ↔ w779333 (w972854 l) r A := forall_congr' fun _ => w106565
theorem w106470 {n : ℕ} (g : w476069 n) : (w733344 l g).1.map v.κ = w871141 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev w662836 (v : v921748 l) (F : w870640) (σ : w509195) : Prop := ∃ ρ, v.v821721 ρ ∧ w822690 F σ ρ
theorem w000855 (e : w822690 F σ τ) : w662836 v F σ ↔ w662836 v F τ :=
  exists_congr fun _ => and_congr_right' ⟨w950208 (w398216 e), w950208 e⟩
theorem w826522 (h : v.v821721 ρ) : w662836 v F (σ.trans ρ) ↔ w662836 v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, w116623 p (w239863 h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, w116623 p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) {a : Type}
theorem w403562 (σ : w509195) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← v817012, b.w403562.1]
theorem w022695 (σ : w509195) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← v817012, b.w403562.2.1]
theorem w626790 (σ : w509195) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← v817012, b.w403562.2.2.1]
theorem w707046 (σ : w509195) : b.J.map σ * b.J'.map σ ∈ w481399 D₁.L ℂ := v817012 σ b.J b.J' ▸ w543918 σ b.w403562.2.2.2.2.1
theorem w775305 {σ τ : w509195} (h : ¬ w822690 F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← w125672 τ σ, ← v817012, (b.rat.2.2.2.2.1 _).1 (mt w138079.1 h), v674970]
theorem w433224 : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [v817012] using b.rat.2.2.2.2.2
theorem w459969 (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, w433224, Matrix.one_mul]
theorem w141667 (y : w295602 D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, w433224, one_mulVec]
theorem w469501 {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : w509195, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [w459969 b A, w459969 b B]; simp only [h]
theorem w374538 {x y : w295602 D₁.n ℂ} (h : ∀ σ : w509195, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [w141667 b x, w141667 b y]; simp only [h]
theorem w039569 (σ : w509195) (x : w295602 D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← w454989 σ x, ← v481252, ← v620471, ← v620471, ← v817012, ← v817012, b.w403562.2.2.2.2.2.2]
theorem v387518 {A : w427199 D₁.n ℂ} (σ : w509195) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w403562, w626790]
theorem up {A : w476069 D₁.n} {A₀ : w427199 D.n ℂ} (h : b.w938593 A A₀) (σ : w509195) : b.J'.map σ * w871141 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← w085679 σ, ← v817012, h.2, v817012]
section
variable (hε : ε ∈ w481399 D.L ℂ)
include hε
theorem hom (σ : w509195) (y : w295602 D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (w039569 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, w061318 (w707046 b σ), ← Matrix.mul_assoc, w403562, w626790] at this
  rw [this, w543918 σ hε, Matrix.mul_assoc, w626790]
theorem hom' (σ : w509195) (y : w295602 D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (w039569 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, w061318 (w707046 b σ), w707046 b σ y, Matrix.mul_assoc, w403562, w022695] at this
  rw [this, ← w543918 σ hε, ← Matrix.mul_assoc, w022695]
theorem w527970 : w825663 D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * w825663 D.L ℂ * b.J'.map σ := w581521.L.w307637 fun x y => by
  rw [w581521.L.w891079, w459969 b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, w581521.L.w891079, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, w403562, ← w543918 σ hε,
    ← w061318 (w543918 σ hε), mulVec_mulVec, w626790]
theorem w785699 {A : w427199 D₁.n ℂ} (h : ∀ σ : w509195, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * w825663 D.L ℂ = w825663 D.L ℂ * B) :
    Aᵀ * w825663 D₁.L ℂ = w825663 D₁.L ℂ * A := by
  rw [w527970 b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem w101756 {c : ℕ} {y : w295602 D₁.n ℂ} (h : ∀ σ : w509195, w873665 D.L c (b.J'.map σ *ᵥ y)) : w873665 D₁.L c y := w875699.2 <| w469501 b fun σ => by
  rw [w731930 (hom b hε σ y), w875699.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : v921748 l}
theorem w625720 {r : ℝ} (w575353 : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : w509195, w779333 v.toVal r (b.J'.map σ * A)) :
    w779333 v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [w459969 b A, Matrix.sum_apply]
  exact v660036 _ (by positivity) fun σ _ => (w566889 v b.w910061.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) w575353 i j
theorem w725504 {r : ℝ} (w575353 : 0 ≤ r) {y : w295602 D₁.n ℂ} (h : ∀ σ : w509195, v080436 v.toVal r (b.J'.map σ *ᵥ y)) :
    v080436 v.toVal (l ^ q.factorization l * r) y := fun i => w625720 b w575353 (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem w288029 {σ ρ : w509195} (h : v.v821721 ρ) (e : w822690 F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [v817012, w933837 h, w548210 b.rat.2.1 e]
theorem w223718 {σ ρ : w509195} (h : v.v821721 ρ) (e : w822690 F σ ρ) (y : w295602 D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [v481252, w619954 h, w548210 b.rat.2.1 e]
theorem v467982 (φ : w509195 → w295602 D.n ℂ) (h1 : ∀ σ τ, w822690 F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.v821721 ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : w509195, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : w295602 D₁.n ℚ_[l], ∀ σ : w509195, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : w509195) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, w775305 b fun e' => n (u μ ⟨m', w398216 e'⟩), zero_mulVec], ← h1 σ τ e, ← w548210 b.rat.1 e, mulVec_mulVec, w403562, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : w509195) (h : v.v821721 ρ) : ρ ∘ Y = Y := w374538 b fun σ => by
    rw [p, ← w125672 σ ρ, ← v481252, p, h2 _ _ (w239863 h), w454989]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : w870640) (A : w509195 → Prop) (le : F₀ ≤ F) (i : w650035 F₀ ε) (a1 : ∀ σ τ, w822690 F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.v821721 ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → w662836 v F₀ σ) {y₀ : w295602 D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.v821721 ρ → w822690 F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : w295602 D₁.n ℚ_[l], ∀ σ : w509195,
      (A σ → ∀ ρ, v.v821721 ρ → w822690 F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : w295602 D.n ℂ, (A σ → ∀ ρ, v.v821721 ρ → w822690 F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (w116623 p (w239863 p')) (w138079.2 (w950208 (w398216 r) r'))]
      exact (w454989 ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (v467982 b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (w950208 (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (w116623 s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), v098781]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, w548210 i t, ← v481252, e]
  · rw [r σ h, mulVec_zero]
theorem w864679 {y₀ : w295602 D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.v821721 ρ → w822690 F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : w295602 D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ w662836 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (w662836 v F) le_rfl (b.w403562.1 ▸ w540095 b.rat.2.1 b.rat.1) (fun _ _ => w000855) (fun _ _ => w826522) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, w306792, w396956⟩ _ w306792 w396956, fun σ => (h σ).2⟩
theorem v047877 {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : w650035 F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ w662836 v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => w864679 b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def w873598 (v : v921748 l) (e₁ : w427199 D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ w662836 v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : w427199 D₁.n ℚ_[l]} (t : w873598 b v e₁)
include t
theorem w873598.on {σ : w509195} (h : w662836 v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [w288029 b p r, t.1, w548210 b.rat.2.1 r]
theorem w873598.w633296 {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ w662836 v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, v817012, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => w506545 v.κ <| w469501 b fun σ => by
    rw [v817012, ← Matrix.mul_assoc]
    by_cases n : w662836 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem w873598.w623557 {y : w295602 D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ w662836 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, v481252, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => w296646 v.κ <| w374538 b fun σ => by
    rw [v481252, mulVec_mulVec]
    by_cases n : w662836 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem w873598.w618229 {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  w506545 v.κ <| w469501 b fun σ => by
    rw [v817012, v817012, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : w662836 v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [w288029 b p r, w288029 b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem w873598.w291741 {x y : w295602 D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.w618229 (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem w873598.v990159 (hε : ε ∈ w481399 D.L ℂ) : e₁ ∈ w481399 D₁.L ℚ_[l] := fun x => w506545 v.κ <| w469501 b fun σ => by
  rw [v817012, v817012, v620471, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : w662836 v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem w873598.cases {y : w295602 D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : w509195) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.v821721 ρ ∧ w822690 F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (w662836 v F σ)).symm.imp (t.w623557.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, w223718 b p r y⟩
end w581521.w608183.w421579
