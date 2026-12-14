import P.M23189

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754
variable {D : w063846} {Γ : Subgroup (w473129 D.n)}

theorem w077921 {n : ℕ} (L : w148367 n) (P) (α : w427199 n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ w548916 L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, w581521.L.w889875⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem w452492 (n N : ℕ) : {U : w508236 n | v721114 U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (w684624 (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem w963431 (v : w579524) (ar : v724242 D.L D.y₀ Γ) (h : v227629 D.L D.y₀ Γ) (c : w067722 D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.w943908 s d J ∧ IsLeast {S | w733592 D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((w452492 D.n ((d + 1) ^ e)).image fun U => w059429 Γ (v232593 D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (w059429 Γ) (w405687 ⟨w893910 v.lv ((w441847 v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun w057777 _) _).symm.trans (k.unique b))⟩
theorem w163929 (v : w579524) (w685942 : w262357) (g : Γ ≤ D.w499190 1) (c : w067722 D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.w943908 s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := w622782 v w685942 g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem w461559 {y} (h : D.w296332 y) {m : ℕ} (L' : w148367 m) (P) : y ∈ w832418 D.L L' P := by
  refine ⟨(⊤ : w508236 m).prod (D.v804134 y), fun a u b w => ⟨trivial, (L.w958473 h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.w359305 (W := ⊥) (fun a i z j => w058938.le (L.w663332 (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.w958473 h.1).2.2 _ (L.w663332 u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.w934931 (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.w889875) ((L.w934931 (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.w958473 h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem w567258 (v : w579524) (ar : v724242 D.L D.y₀ Γ) {S} (s : w733592 D.L D.y₀ Γ S) {m : ℕ} (L' : w148367 m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ w832418 D.L L' P) ∧ w486858 D.L D.y₀ Γ (w832418 D.L L' P) S := by
  have h := w441847 v ar
  unfold w486858 dim v043199 w989219
  rw [h.e]
  refine ⟨fun d y u => w461559 (((v.w059456 D).2.1 y (v805736.w446365.w253824 ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.w788870 v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.w002797 v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, w207706⟩ := (v805736.w446365.w844588.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.w059456 D).2.2 U y a) fun x t => w207706 x (l ⟨w461559 t.2 L' P, w828154 _ _ t.1⟩)))

end w581521.v405338
