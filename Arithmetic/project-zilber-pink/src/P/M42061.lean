import P.M43008

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.X
open LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {𝔲 V : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔲 V] [LieModule ℂ 𝔲 V]
  {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {x y μ : 𝔲} {u v : V} {s t : ℂ} {C W : Submodule ℂ V}

theorem wt (a : ⁅μ, x⁆ = s • x) (b : ⁅μ, u⁆ = t • u) : ⁅μ, ⁅x, u⁆⁆ = (t + s) • ⁅x, u⁆ := by
  rw [leibniz_lie, a, b, smul_lie, lie_smul, add_smul, add_comm]
theorem w399479 (c : ⁅μ, ⁅μ, ⁅μ, u⁆⁆⁆ = ⁅μ, u⁆) (a : ⁅μ, u⁆ = t • u) (n : t * t * t ≠ t) : u = 0 := by_contra fun z =>
  n (smul_left_injective ℂ z (by simpa only [a, lie_smul, smul_smul] using c))
variable (𝔥) in
def v568754 (Y : Submodule ℂ V) : Prop := ∀ h ∈ 𝔥, ∀ u ∈ Y, ⁅h, u⁆ ∈ Y
variable (c : ∀ y : 𝔲, ⁅μ, ⁅μ, ⁅μ, y⁆⁆⁆ = ⁅μ, y⁆) (m : μ ∈ 𝔥)
include c m
theorem low (a : ⁅μ, v⁆ = t • v) (p : ∀ u : V, ⁅μ, u⁆ = (t + 1) • u → u = 0) (l : ∀ u : V, ⁅μ, u⁆ = t • u → u ∈ ℂ ∙ v) :
    ∃ Y : Submodule ℂ V, v ∈ Y ∧ v568754 𝔥 Y ∧ (∀ Z : Submodule ℂ V, v ∈ Z → (∀ h ∈ 𝔥, ⁅μ, h⁆ = -h → ∀ u ∈ Z, ⁅h, u⁆ ∈ Z) → Y ≤ Z) ∧
      ∀ u ∈ Y, ⁅μ, u⁆ = (t + -1) • u → ∃ h ∈ 𝔥, ⁅μ, h⁆ = -h ∧ ⁅h, v⁆ = u := by
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : Submodule ℂ V, v ∈ Y ∧ (∀ h ∈ 𝔥, ⁅μ, h⁆ = -h → ∀ u ∈ Y, ⁅h, u⁆ ∈ Y) ∧
      ∀ Z : Submodule ℂ V, v ∈ Z → (∀ h ∈ 𝔥, ⁅μ, h⁆ = -h → ∀ u ∈ Z, ⁅h, u⁆ ∈ Z) → Y ≤ Z :=
    ⟨sInf {Z | v ∈ Z ∧ ∀ h ∈ 𝔥, ⁅μ, h⁆ = -h → ∀ u ∈ Z, ⁅h, u⁆ ∈ Z}, Submodule.mem_sInf.2 fun _ k => k.1, fun h k e u o =>
      Submodule.mem_sInf.2 fun Z z => z.2 h k e u (Submodule.mem_sInf.1 o Z z), fun Z a b => sInf_le ⟨a, b⟩⟩
  let ev : 𝔲 →ₗ[ℂ] V := (toEnd ℂ 𝔲 V).toLinearMap.flip v
  refine ⟨Y, w223984, fun h k u o => ?_, w501625, fun u o e => ?_⟩
  · have := w501625 (⨅ x ∈ 𝔥, Y.comap (toEnd ℂ 𝔲 V x))
    simp only [Submodule.mem_iInf, Submodule.mem_comap, toEnd_apply_apply, SetLike.le_def] at this
    refine this (fun x => w881442 (W := Y.comap ev) c m ?_) (fun h k e u o x q => ?_) o h k
    · rintro x q ((e | e) | e) <;> change ⁅x, v⁆ ∈ Y
      exacts [Set.mem_of_eq_of_mem (p _ (wt (e.trans (one_smul ℂ x).symm) a)) Y.zero_mem, y2 x q e v w223984,
        (Submodule.span_singleton_le_iff_mem _ _).2 w223984 (l _ (add_zero t ▸ wt (e.trans (zero_smul ℂ x).symm) a))]
    · rw [leibniz_lie]
      exact add_mem (o _ (𝔥.lie_mem q k)) (y2 h k e _ (o x q))
  let E := (toEnd ℂ 𝔲 V μ).eigenspace
  have w : ∀ h : 𝔲, ⁅μ, h⁆ = -h → ∀ t, ∀ u ∈ E t, ⁅h, u⁆ ∈ E (t + -1) := fun h e t u o => End.mem_eigenspace_iff.2
    (wt (e.trans (neg_one_smul ℂ h).symm) (End.mem_eigenspace_iff.1 o))
  have v0 : v ∈ E t := End.mem_eigenspace_iff.2 a
  have q : ∀ h, h ∈ (LieAlgebra.ad ℂ 𝔲 μ).eigenspace (-1) ↔ ⁅μ, h⁆ = -h := fun h => End.mem_eigenspace_iff.trans (by simp)
  let Z := (ℂ ∙ v) ⊔ ⨆ k : ℕ, E (t + -1 + -1 - k)
  let D := (𝔥.toSubmodule ⊓ (LieAlgebra.ad ℂ 𝔲 μ).eigenspace (-1)).map ev
  have w617143 : ∀ (j : ℕ) u, u ∈ E (t + -1 + -1 - j) → u ∈ D ⊔ Z := fun j u o =>
    Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j o))
  have w020316 : ∀ h ∈ 𝔥, ⁅μ, h⁆ = -h → D ⊔ Z ≤ (D ⊔ Z).comap (toEnd ℂ 𝔲 V h) := fun h k e => by
    refine sup_le ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left (S := D) ⟨h, ⟨k, (q h).2 e⟩, rfl⟩))
      (iSup_le fun j u o => w617143 (j + 1) ⁅h, u⁆ (by convert w h e _ u o using 2; push_cast; ring)))
    rintro _ ⟨x, q', rfl⟩
    exact w617143 0 ⁅h, ⁅x, v⁆⁆ (by simpa using w h e _ _ (w x ((q x).1 q'.2) t v v0))
  have w209388 : Z ≤ ⨆ (c) (_ : c ≠ t + -1), E c := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem (by simp) v0))) (iSup_le fun j => le_iSup₂_of_le (t + -1 + -1 - j)
      (fun z => Nat.cast_add_one_ne_zero (R := ℂ) j (by linear_combination -z)) le_rfl)
  obtain ⟨_, ⟨h, k, rfl⟩, z, o', rfl⟩ := Submodule.mem_sup.1 (w501625 (D ⊔ Z) (Submodule.mem_sup_right (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self v))) w020316 o)
  exact ⟨h, k.1, (q h).1 k.2, left_eq_add.2 (((toEnd ℂ 𝔲 V μ).eigenspaces_iSupIndep (t + -1)).le_bot ⟨(add_mem_cancel_left
    (w h ((q h).1 k.2) t v v0)).1 (End.mem_eigenspace_iff.2 e), w209388 o'⟩)⟩
variable [FiniteDimensional ℂ V]
theorem w928543 (D : w007618 𝔥 𝓜) (sp : ∀ μ ∈ 𝓜, ∀ x : 𝔲, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ∀ u : V, ⁅x, ⁅x, u⁆⁆ = 0) (a : ⁅μ, v⁆ = t • v)
    (p : ∀ u : V, ⁅μ, u⁆ = (t + 1) • u → u = 0) (l : ∀ u : V, ⁅μ, u⁆ = t • u → u ∈ ℂ ∙ v)
    (i : ∀ y : 𝔲, ⁅μ, y⁆ = -y → ⁅y, v⁆ = 0 → y = 0) (e : ⁅μ, y⁆ = -y) : y ∈ 𝔥 := by
  obtain ⟨Y, w223984, y2, -, w822701⟩ := low c m a p l
  obtain ⟨h, k, o, q⟩ := w822701 _ (v784864 D (toEnd ℂ 𝔲 V) (fun μ m x k => (pow_two _).trans (LinearMap.ext (sp μ m x k)))
    (S := ⟨⟨⟨⟨{T | ∀ u ∈ Y, T u ∈ Y}, fun a b u k => a _ (b u k)⟩, fun _ => id⟩, fun a b u k => add_mem (a u k) (b u k),
      fun _ _ => Y.zero_mem⟩, fun r u k => Y.smul_mem r k⟩) y2 y v w223984) (wt (e.trans (neg_one_smul ℂ y).symm) a)
  exact sub_eq_zero.1 (i (h - y) (by rw [lie_sub, o, e]; abel) (by rw [sub_lie, q]; exact sub_self _)) ▸ k
variable [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔥] (d : ∀ u : V, ⁅μ, ⁅μ, ⁅μ, u⁆⁆⁆ = ⁅μ, u⁆) (a : ⁅μ, v⁆ = v) (n : v ≠ 0)
include d a n
omit c in
theorem w224517 (s : v568754 𝔥 C) (k : v ∈ C) : ∃ u ∈ C, u ≠ 0 ∧ ⁅-μ, u⁆ = u := by_contra fun q => by
  let Y : LieSubmodule ℂ 𝔥 V := ⟨C, fun {x} => s x x.2 _⟩
  have : IsIdempotentElem (toEnd ℂ 𝔥 Y ⟨μ, m⟩) := LinearMap.ext fun u => Subtype.ext (sub_eq_zero.1 (by_contra fun z =>
    q ⟨⁅μ, ⁅μ, u.1⁆⁆ - ⁅μ, u.1⁆, sub_mem (s μ m _ (s μ m u u.2)) (s μ m u u.2), z, by simp [d]; abel⟩))
  exact n (a.symm.trans (congrArg Subtype.val (LinearMap.congr_fun (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero this
    (trace_toEnd_eq_zero_of_mem_lcs ℂ 𝔥 Y le_rfl (derivedSeries_le_lowerCentralSeries ℂ 𝔥 1 (W.w323419.ge trivial)))) ⟨v, k⟩)))
variable (l : ∀ u u' : V, u ≠ 0 → ⁅μ, u⁆ = u ∧ ⁅μ, u'⁆ = u' ∨ ⁅-μ, u⁆ = u ∧ ⁅-μ, u'⁆ = u' → u' ∈ ℂ ∙ u)
include l
theorem w755921 (o : C ⊔ W = ⊤) (c1 : ∀ Y, v568754 𝔥 Y → (∀ u : V, ⁅μ, u⁆ ∈ Y) → C ≤ Y) (c2 : ∀ u : V, ⁅μ, u⁆ ∈ C) (w247127 : v568754 𝔥 W)
    (w187560 : ∀ u ∈ W, ⁅μ, u⁆ = 0) (e : ⁅μ, y⁆ = -y) :
    ∃ h ∈ 𝔥, ⁅μ, y - h⁆ = -(y - h) ∧ (∀ u ∈ C, ⁅y - h, u⁆ ∈ W) ∧ ∀ u ∈ W, ⁅y - h, u⁆ ∈ C := by
  have a' := a.trans (one_smul ℂ v).symm
  obtain ⟨Y, w223984, y2, w501625, w822701⟩ := low c m a' (fun u k => w399479 (d u) k (by norm_num)) fun u k => l v u n (.inl ⟨a, by simpa using k⟩)
  obtain ⟨v', p1, p2, w042049⟩ := w224517 m d a n y2 w223984
  replace c1 := c1 Y y2 fun u => by
    convert Y.smul_mem 2⁻¹ (sub_mem ((Submodule.span_singleton_le_iff_mem _ _).2 w223984 (l v (⁅μ, ⁅μ, u⁆⁆ + ⁅μ, u⁆) n (.inl ⟨a, by
      simp [d, add_comm]⟩))) ((Submodule.span_singleton_le_iff_mem _ _).2 p1 (l v' (⁅μ, ⁅μ, u⁆⁆ - ⁅μ, u⁆) p2 (.inr ⟨w042049, by
      simp [d]; abel⟩)))) using 1
    module
  obtain ⟨p, q, w, r, s⟩ := Submodule.mem_sup.1 (o.ge (Submodule.mem_top (x := ⁅y, v⁆)))
  obtain ⟨h, k, e', rfl⟩ := w822701 p (c1 q) (by simpa [← s, w187560 w r] using wt (e.trans (neg_one_smul ℂ y).symm) a')
  have g : ⁅μ, y - h⁆ = -(y - h) := by rw [lie_sub, e, e']; abel
  have g' := g.trans (neg_one_smul ℂ _).symm
  refine ⟨h, k, g, c1.trans (w501625 (W.comap (toEnd ℂ 𝔲 V (y - h))) (by simpa [← s]) fun x k e u z => ?_), fun u z => ?_⟩
  · change ⁅y - h, ⁅x, u⁆⁆ ∈ W
    rw [leibniz_lie, w399479 (c _) (wt g' (e.trans (neg_one_smul ℂ x).symm)) (by norm_num), zero_lie, zero_add]
    exact w247127 x k _ z
  · have := c2 ⁅y - h, u⁆
    rwa [wt g' ((w187560 u z).trans (zero_smul ℂ u).symm), zero_add, neg_one_smul, neg_mem_iff] at this
omit c d a n l in
theorem w883369 : ∃ C W : Submodule ℂ V, IsCompl C W ∧ v568754 𝔥 C ∧ v568754 𝔥 W ∧ (∀ Y, v568754 𝔥 Y → (∀ u : V, ⁅μ, u⁆ ∈ Y) → C ≤ Y) ∧
    (∀ u : V, ⁅μ, u⁆ ∈ C) ∧ (∀ u ∈ W, ⁅μ, u⁆ = 0) ∧ ∀ z : 𝔲, (∀ h ∈ LieSubmodule.lieSpan ℂ 𝔲 {μ}, ⁅h, z⁆ = 0) →
      (∀ u ∈ C, ⁅z, u⁆ ∈ C) ∧ ∀ u ∈ W, ⁅z, u⁆ ∈ W := by
  have := W.w345583 ℂ 𝔥 inferInstance V
  let 𝔫 : LieIdeal ℂ 𝔥 := LieSubmodule.lieSpan ℂ 𝔥 {⟨μ, m⟩}
  have n0 : ⟨μ, m⟩ ∈ 𝔫 := LieSubmodule.subset_lieSpan rfl
  have n1 : ∀ N : LieIdeal ℂ 𝔥, ⟨μ, m⟩ ∈ N → 𝔫 ≤ N := fun N k => LieSubmodule.lieSpan_le.2 (Set.singleton_subset_iff.2 k)
  let C : LieSubmodule ℂ 𝔥 V := ⁅𝔫, ⊤⁆
  let W : LieSubmodule ℂ 𝔥 V := ⟨⟨⟨⟨{u | ∀ x ∈ 𝔫, ⁅x, u⁆ = 0}, fun a b x k => by simp [a x k, b x k]⟩, fun x _ => lie_zero x⟩,
    fun _ _ a x k => by simp [a x k]⟩, fun {z u} a x k => by rw [leibniz_lie, a x k, a _ (lie_mem_left ℂ 𝔥 𝔫 x z k)]; simp⟩
  have c0 : ∀ Y : Submodule ℂ V, (∀ x ∈ 𝔫, ∀ u : V, ⁅x, u⁆ ∈ Y) → C.toSubmodule ≤ Y := fun Y k =>
    (LieSubmodule.lieIdeal_oper_eq_linear_span' _ _).trans_le (Submodule.span_le.2 fun _ ⟨x, a, u, _, e⟩ => e ▸ k x a u)
  have c1 : ∀ Y, v568754 𝔥 Y → (∀ u : V, ⁅μ, u⁆ ∈ Y) → C.toSubmodule ≤ Y := fun Y s k => c0 Y (n1 ⟨⟨⟨⟨{x | ∀ u : V, ⁅x, u⁆ ∈ Y},
    fun {x y} a b u => add_lie x y u ▸ add_mem (a u) (b u)⟩, fun u => by simp⟩, fun t x a u =>
    smul_lie t x u ▸ Y.smul_mem t (a u)⟩, fun {z x} a u => lie_lie z x u ▸ sub_mem (s z z.2 _ (a u)) (a _)⟩ k)
  have c2 : ∀ x ∈ 𝔫, ∀ u : V, ⁅x, u⁆ ∈ C := fun x k u => LieSubmodule.lie_mem_lie k trivial
  have o : IsCompl C.toSubmodule W.toSubmodule := by
    obtain ⟨C', p⟩ := exists_isCompl W
    obtain ⟨W', q⟩ := exists_isCompl C
    refine LieSubmodule.isCompl_toSubmodule.2 ⟨p.disjoint.symm.mono_left (c0 C' fun x k u => ?_),
      q.codisjoint.mono_right fun u z x k => q.disjoint.le_bot ⟨c2 x k u, W'.lie_mem z⟩⟩
    obtain ⟨w, s, u, t, rfl⟩ := (LieSubmodule.mem_sup _ _ u).1 (p.sup_eq_top.ge trivial)
    rw [lie_add, s x k, zero_add]
    exact C'.lie_mem t
  refine ⟨_, _, o, fun h k _ => C.lie_mem (x := ⟨h, k⟩), fun h k _ => W.lie_mem (x := ⟨h, k⟩), c1, c2 _ n0, fun u k => k _ n0,
    fun z q => ?_⟩
  have g : ∀ h ∈ 𝔫, ∀ u : V, ⁅h, ⁅z, u⁆⁆ = ⁅z, ⁅h, u⁆⁆ := fun h k u => (leibniz_lie h.1 z u).trans (by
    rw [q h.1 (n1 (LieIdeal.comap 𝔥.incl (LieSubmodule.lieSpan ℂ 𝔲 {μ})) (LieIdeal.mem_comap.2 (LieSubmodule.subset_lieSpan rfl)) k),
      zero_lie, zero_add]; rfl)
  exact ⟨c0 (C.toSubmodule.comap (toEnd ℂ 𝔲 V z)) fun h k u => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (g h k u).symm
    (c2 h k _)), fun u a h k => by rw [g h k, a h k, lie_zero]⟩
theorem v821038 [IsKilling ℂ 𝔲] (r : w682062 𝔥) (i : ∀ y : 𝔲, ⁅μ, y⁆ = -y → ⁅y, v⁆ = 0 → y = 0) (e : ⁅μ, y⁆ = -y) : y ∈ 𝔥 := by
  obtain ⟨C, W, o, s1, s2, c1, c2, w187560, w915672⟩ := w883369 (V := V) m
  obtain ⟨θ, t1, t2⟩ : ∃ θ : End ℂ V, (∀ u ∈ C, θ u = u) ∧ ∀ u ∈ W, θ u = -u := ⟨LinearMap.ofIsCompl o C.subtype (-W.subtype),
    fun u k => LinearMap.ofIsCompl_apply_left o ⟨u, k⟩, fun u k => LinearMap.ofIsCompl_apply_right o ⟨u, k⟩⟩
  have w685942 := fun u => Submodule.mem_sup.1 (o.sup_eq_top.ge (Submodule.mem_top (x := u)))
  let T := fun x x' : 𝔲 => ∀ u : V, θ ⁅x, u⁆ = ⁅x', θ u⁆
  have w744651 : ∀ (c : ℂ) x y x' y', T x y → T x' y' → T (c • x + x') (c • y + y') ∧ T ⁅x, x'⁆ ⁅y, y'⁆ := fun c x y x' y' a b =>
    ⟨fun u => by simp [a u, b u], fun u => by simp only [lie_lie, map_sub, a _, b _]⟩
  have T1 : ∀ x : 𝔲, (∀ u ∈ C, ⁅x, u⁆ ∈ C) ∧ (∀ u ∈ W, ⁅x, u⁆ ∈ W) → T x x := fun x a u => by
    obtain ⟨p, q, w, r, rfl⟩ := w685942 u
    simp [t1 _ q, t2 _ r, t1 _ (a.1 p q), t2 _ (a.2 w r)]
  have w074002 : ∀ x : 𝔲, (∀ u ∈ C, ⁅x, u⁆ ∈ W) ∧ (∀ u ∈ W, ⁅x, u⁆ ∈ C) → T x (-x) := fun x a u => by
    obtain ⟨p, q, w, r, rfl⟩ := w685942 u
    simp [t1 _ q, t2 _ r, t2 _ (a.1 p q), t1 _ (a.2 w r)]
  have w561525 := fun x k => T1 x ⟨s1 x k, s2 x k⟩
  have h1 := fun y => w755921 (y := y) c m d a n l o.sup_eq_top c1 c2 s2 w187560
  obtain ⟨v', -, p2, w042049⟩ := w224517 m d a n (C := ⊤) (fun _ _ _ _ => trivial) trivial
  have h2 := fun y => w755921 (y := y) (μ := -μ) (fun y => by simp only [neg_lie, lie_neg, c, neg_neg]) (neg_mem m)
    (fun y => by simp only [neg_lie, lie_neg, d, neg_neg]) w042049 p2 (fun u u' z k => l u u' z (by simpa only [neg_neg] using k.symm))
    o.sup_eq_top (fun Y s k => c1 Y s (by simpa using k)) (by simpa using c2) s2 (by simpa using w187560)
  obtain ⟨S, s⟩ : ∃ S : LieSubalgebra ℂ 𝔲, ∀ x, x ∈ S ↔ ∃ x', T x x' := ⟨⟨⟨⟨⟨{x | ∃ x', T x x'}, fun a b => a.elim fun x a =>
    b.elim fun y b => ⟨x + y, fun u => by simp [a u, b u]⟩⟩, _, w561525 0 𝔥.zero_mem⟩, fun t _ a => a.elim fun y a => ⟨t • y, fun u => by
    simp [a u]⟩⟩, fun a b => a.elim fun _ a => b.elim fun _ b => ⟨_, (w744651 1 _ _ _ _ a b).2⟩⟩, fun _ => .rfl⟩
  have tot : ∀ x, ∃ x', T x x' := fun x => by
    obtain ⟨j, p, q⟩ := v989340 (LieSubmodule.lieSpan ℂ 𝔲 {μ}) x
    refine (s x).1 (sub_add_cancel x j ▸ add_mem ((s _).2 ⟨_, T1 _ (w915672 _ fun h k => v888293 k q)⟩) (gen c (fun y k => ?_) j p))
    obtain ⟨h, k, z⟩ := k.elim (fun k => (h2 y ((neg_lie μ y).trans (congrArg _ k))).imp fun _ z => z.imp_right And.right)
      fun k => (h1 y k).imp fun _ z => z.imp_right And.right
    exact sub_add_cancel y h ▸ add_mem ((s _).2 ⟨_, w074002 _ z⟩) ((s _).2 ⟨_, w561525 h k⟩)
  have adj : ∀ x x', T x x' → ∃ k ∈ LieModule.ker ℂ 𝔲 V, x' - k - x ∈ (LieModule.ker ℂ 𝔲 V)ᶜ ∧ T x (x' - k) := fun x x' a =>
    (v989340 _ (x' - x)).imp fun k b => ⟨b.1, sub_right_comm x' x k ▸ b.2, fun u => by
      rw [sub_lie, (LieModule.mem_ker _ _ _ k).1 b.1, a, sub_zero]⟩
  obtain ⟨h, k, g, z⟩ := h1 y e
  obtain ⟨j, p, q⟩ := adj _ _ (w074002 _ z)
  have := congrArg (⁅·, v⁆) (r.rel (R := fun x x' => x' - x ∈ (LieModule.ker ℂ 𝔲 V)ᶜ ∧ T x x') (fun c x y x' y' a b =>
    ⟨⟨(v694194 c a.1 b.1).1, (w744651 c _ _ _ _ a.2 b.2).1⟩, (v694194 c a.1 b.1).2, (w744651 c _ _ _ _ a.2 b.2).2⟩) (fun x => (tot x).elim fun x' a =>
    (adj x x' a).elim fun _ b => ⟨_, b.2⟩) (fun y a => w732350 ((LieModule.mem_ker _ _ _ y).2 fun u => by
      obtain ⟨p, q, w, r, rfl⟩ := w685942 u
      simpa [t1 _ q, t2 _ r] using (a.2 (p - w)).symm) (sub_zero y ▸ a.1)) (fun x k => ⟨by simp, w561525 x k⟩) q)
  simp only [sub_lie _ j, (LieModule.mem_ker _ _ _ j).1 p, sub_zero, neg_lie] at this
  exact sub_eq_zero.1 (i _ g ((smul_eq_zero.1 ((two_smul ℂ _).trans (neg_eq_iff_add_eq_zero.1 this))).resolve_left
    two_ne_zero)) ▸ k

end w581521.w260135.X
