module

public import P.M80787

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u v

variable {R : Type} [CommRing R] {M : v747052.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem w664263 {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem w188078 {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem w181075 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := w664263 ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := w188078 (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := w188078 (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem w116778 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.v663963 (w996693 R f)).map (w996693 R f) = S := by
  ext z
  rw [Sub.w708436]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.w336600.1 hx,
    fun hz => ⟨extend f z 0, Sub.w336600.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem w457285 {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.v663963 (w996693 R (Sum.map f g))).map (w996693 R Sum.inl) =
      (T.map (w996693 R Sum.inl)).v663963 (w996693 R f) := by
  ext y
  simp only [Sub.w708436, Sub.w336600]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem w988087 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.v663963 (w996693 R (Sum.map f id))).map (w996693 R Sum.inl) =
      (T.map (w996693 R Sum.inl)).v663963 (w996693 R f) :=
  w457285 f injective_id T

theorem w738582 (c : M.v341837) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem w289756 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem w484630 (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.v663963 (w996693 R f)) :=
  Submodule.ext fun ω => (Sub.w336600 (x := ω ∘ z)).symm

theorem w121840 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem w363833 {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem w991745 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.v186788]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [w289756, extend_comp hz])
  rwa [w289756, extend_comp hz] at hm

def w662836 (M : v747052.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem w067303 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : w662836 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem w662836.mono {s t : Set X} {A} (h : w662836 M s A) (hst : s ⊆ t) : w662836 M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem w208856 (s : Set X) : w662836 M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (w363833 _).symm⟩

theorem w662836.v467638 {s : Set X} {A B} (hA : w662836 M s A) (hB : w662836 M s B) : w662836 M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.v663963 (w996693 R Sum.inl) ⊓ T.v663963 (w996693 R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [w121840, ← w484630, ← w484630]; rfl⟩

theorem w432865 {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, w662836 M s (A j)) : w662836 M s (G.inf A) := by
  exact Finset.inf_induction (p := w662836 M s) (w208856 s) (fun _ ha _ hb => ha.v467638 hb) h

def Le (c : M.v341837) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.v341837} {A B C : Submodule R (X → M.W)}

theorem w868594 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.v571030 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.v640685 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem w662836.v283549 {s : Set X} (h : w662836 M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact w868594 x (c.of_le le_rfl)

theorem w861664 : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [w363833]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, w911673⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := w181075 x y
  rw [w484630] at h1 h3 h4 w911673
  refine ⟨Fin n, inferInstance, w, S.v663963 (w996693 R f), T'.v663963 (w996693 R g), h1, ?_, w911673⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (w991745 hw (h3.trans h4))) (c.comap _ h5))

theorem Le.v467638 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, w911673⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := w181075 x y
  rw [w484630] at h1 h3 h4 w911673
  refine ⟨Fin n, inferInstance, w, S.v663963 (w996693 R f) ⊓ S'.v663963 (w996693 R g),
    T.v663963 (w996693 R f) ⊓ T'.v663963 (w996693 R g), ?_, w738582 c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [w121840]
    exact le_inf h1 h4
  · rw [w121840]
    exact inf_le_inf h3 w911673

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := w181075 z x
  have hf : Injective f := hz.of_comp
  rw [w484630, w484630] at h1 h3
  simpa only [w116778 hf] using c.map (w996693 R f) <|
    c.trans (c.of_le (w991745 hw h1)) (c.trans (c.comap _ h2) (c.of_le (w991745 hw h3)))

theorem Le.elim {s : Set X} (hC : w662836 M s C) (hA : w662836 M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (w336925 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (w996693 R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := w664263 (tfin.inter_of_left s)
  obtain ⟨m, e, he, w270717⟩ := w664263 (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (w270717.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := w188078 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := w188078 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := w188078 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := w188078 (x := y) (w := e) (by
    rw [w270717]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, w336925 j⟩)
  obtain ⟨hu, rfl⟩ := w188078 (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, w270717, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have w860464 : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have w977972 : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [w484630, w484630, w484630, ← w121840] at w860464
  rw [w484630, w484630] at w977972
  rw [← w970506, ← Sub.v915491] at w860464 w977972
  have key := c.map (w996693 R Sum.inl) (c.trans (c.of_le (w991745 hz w860464))
    (c.trans (c.comap (w996693 R hu) h2) (c.of_le (w991745 hz w977972))))
  rw [w116778 Sum.inl_injective, inf_comm, Sub.w394889,
    w457285 fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (w996693 R Sum.inl)).v663963 (w996693 R fx) ⊓ P.v663963 (w996693 R fa),
    Q.v663963 (w996693 R fb), ?_, key, ?_⟩
  · rw [w121840, ← w484630, ← w484630, inf_comm]
  · rw [← w484630]

def ev (M : v747052.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem w606511 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def v993887 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem w368169 {α : Type} (x : α → X) (ω : X → M.W) : ev M (v993887 R x) ω = ω ∘ x :=
  funext fun i => by simp [w606511, v993887]

theorem w225904 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (v089970 (X →₀ R) t v) ω = v089970 M.W t (ev M v ω) :=
  funext fun k => by simp [w606511, w830422, map_sum, map_smul]

theorem w265443 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [w606511]

theorem w606434 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [w606511]

theorem w615984 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [w606511]

theorem w558381 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [w606511]

theorem w227578 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = v089970 (X →₀ R) V (v993887 R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := w664263 (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [w830422, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [v993887]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def v121055 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem v609111 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ v121055 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem w068358 {α : Type} (x : α → X) (S : M.Sub α) : v121055 (v993887 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [v609111, w289756, w368169]

theorem w351910 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    v121055 (v089970 (X →₀ R) t v) S = v121055 v (S.v663963 t) :=
  Submodule.ext fun ω => by rw [v609111, v609111, w225904, Sub.v205885]

theorem v568535 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (v121055 v S) (v121055 v T) := by
  obtain ⟨n, x, V, rfl⟩ := w227578 v
  rw [w351910, w351910, w068358, w068358]
  exact w868594 x (c.comap V h)

end w357961.v982146
