module

public import P.M80787

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : v747052.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w664263 {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem w188078 {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem w181075 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := w664263 ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := w188078 (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := w188078 (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem w116778 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.v663963 (w996693 R f)).map (w996693 R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.w708436.1 h
    exact Sub.w336600.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.w708436.2 ⟨_, Sub.w336600.2 (e.symm ▸ h), e⟩

theorem w988087 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.v663963 (w996693 R (Sum.map f id))).map (w996693 R Sum.inl) = (T.map (w996693 R Sum.inl)).v663963 (w996693 R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.w708436.1 h
    exact Sub.w336600.2 (Sub.w708436.2 ⟨_, Sub.w336600.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.w708436.1 (Sub.w336600.1 h)
    refine Sub.w708436.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.w336600.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem w738582 (c : M.v341837) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem w289756 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem w484630 (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.v663963 (w996693 R f)) :=
  Submodule.ext fun _ => by rw [w289756, w289756, Sub.w336600]; rfl

theorem w121840 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem w991745 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := w289756.1 (h (w289756.2 (e.symm ▸ hy)))
  rwa [e] at this

def w662836 (M : v747052.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem w067303 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : w662836 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem w662836.mono {s t : Set X} {A} (h : w662836 M s A) (hst : s ⊆ t) : w662836 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact w067303 (hx.trans hst) S

theorem w208856 (s : Set X) : w662836 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem w662836.v467638 {s : Set X} {A B} (hA : w662836 M s A) (hB : w662836 M s B) : w662836 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.w530411 T, by simp [hx, hy], rfl⟩

theorem w432865 {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, w662836 M s (A j)) : w662836 M s (G.inf A) :=
  Finset.inf_induction (w208856 s) (fun _ a _ b => a.v467638 b) h

def Le (c : M.v341837) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.v341837} {A B C : Submodule R (X → M.W)}

theorem w868594 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.v571030 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.v640685 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem w662836.v283549 {s : Set X} (h : w662836 M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact w868594 x (c.of_le le_rfl)

theorem w861664 : Le c A ⊤ := (w208856 univ).v283549.v571030 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := w181075 x y
  simp only [w484630] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (w991745 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.v467638 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := w181075 x y
  simp only [w484630] at h₁ h₃ h₁' h₃'
  exact ((w868594 w (w738582 c (c.comap _ h₂) (c.comap _ h₂'))).v571030 (le_inf h₁ h₁')).v640685
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := w181075 z y
  simp only [w484630] at h₁ h₃
  have h := c.trans (c.of_le (w991745 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (w991745 hw h₃)))
  simpa only [w116778 hz.of_comp] using c.map (w996693 R f) h

theorem Le.elim {s : Set X} (hC : w662836 M s C) (hA : w662836 M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (w336925 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (w996693 R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := w664263 (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := w188078 (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := w188078 (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := w188078 (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => w336925 j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.v663963 (w996693 R Sum.inl)) := fun S =>
    w484630 (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [w484630] at h ⊢
  rw [e₁, e₁, ← w121840] at h
  have h' := c.map (w996693 R Sum.inl) (h.congr hwy)
  rw [w116778 Sum.inl_injective, inf_comm, Sub.w394889, w988087, inf_comm] at h'
  exact w868594 w h'

def ev (M : v747052.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem w606511 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def v993887 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem w368169 {α : Type} (x : α → X) (ω : X → M.W) : ev M (v993887 R x) ω = ω ∘ x := by
  funext i; simp [w606511, v993887]

theorem w225904 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (v089970 (X →₀ R) t v) ω = v089970 M.W t (ev M v ω) := by
  funext k; simp [w606511, w830422]

theorem w265443 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [w606511]

theorem w606434 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [w606511]

theorem w615984 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [w606511]

theorem w558381 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [w606511]

theorem w227578 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = v089970 (X →₀ R) V (v993887 R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := w664263 (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [w830422, v993887, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def v121055 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem v609111 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ v121055 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem w068358 {α : Type} (x : α → X) (S : M.Sub α) : v121055 (v993887 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [v609111, w368169, w289756]

theorem w351910 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    v121055 (v089970 (X →₀ R) t v) S = v121055 v (S.v663963 t) :=
  Submodule.ext fun ω => by rw [v609111, w225904, v609111, Sub.v205885]

theorem v568535 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (v121055 v S) (v121055 v T) := by
  obtain ⟨n, x, V, rfl⟩ := w227578 v
  rw [w351910, w351910, w068358, w068358]
  exact w868594 x (c.comap V h)

end w357961.v982146
