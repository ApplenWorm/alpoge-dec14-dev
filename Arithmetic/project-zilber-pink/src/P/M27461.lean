import P.M42255
import P.M15935
import P.M38006
import P.M15673
import P.M13361
import P.M29069
import P.M11044
import P.M04731

set_option autoImplicit false
noncomputable section
namespace w837530.B
open w581521 hiding w059429
open w175273 w175273.w892357 Function
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : w892357 g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : w295602 B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem w416297 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem w978569 : Countable (B.L r) :=
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := w416297 (w810138.v460876 (g + r) ℚ)
  have : Countable (w810138.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := w416297 (w295602 B.E.n ℚ)
  inferInstance
theorem w040917 (x : B.P r) : (w059429 M {x}).Countable := by
  have : Countable (w427199 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (w473129 B.D.n) := Units.val_injective.countable
  have : Countable (w810138.v460876 (g + r) ℤ) := inferInstanceAs (Countable (w810138.w613553 (g + r) → w810138.w613553 (g + r) → ℤ))
  have : Countable (w810138.w467740 (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : w810138.w467740 (g + r) × w473129 B.D.n => v481252 c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem w419095 : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem v463399 (𝔩 : w810138.Lie (g + r)) : w228282.v482476 g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open w234091.w544874 w399838.U in
theorem w974012 (lv : F.w249175) (D : w063846) : ∀ j (E : w063846) (e : Fin j × Fin D.n ≃ Fin E.n), w542701.w353565 e → ∀ δ : Fin j → w473129 D.n,
    (∀ i, δ i ∈ D.w499190 3) → ∃ η ∈ E.w499190 3, ∀ p, v089970 η (w542701.w283160 e p) = w542701.w283160 e fun i => v089970 (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := w542701.w857491 D j
    obtain ⟨η, u, v⟩ := w974012 lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (w005403 (h.w938532.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [w542701.w650165 e, w542701.w650165 e, w055416, v]; rfl

variable (a : w481439) (y : w037870) (t : w432984) (l1 : w436873)
include a
theorem w409305 : ∀ j (γ : Fin j → w810138.w467740 (g + r)), (∀ i, w228282.w419489 (γ i)) → ∃ η : w810138.w467740 (g * j + r * j), w228282.w419489 η ∧
    ∀ p, (∀ i, p i ∈ w228282.w982834 g r) → w810138.v089970 η.1 (w228282.w018871.w283160 j p) = w228282.w018871.w283160 j fun i => w810138.v089970 (γ i).1 (p i)
  | 0, _, _ => ⟨1, w228282.w822929 (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := w409305 j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.w055765 (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (w228282.w018871.w419421 j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (w228282.w228578 · _) (v _ fun _ => h _))⟩
theorem w246441 (h : x ∈ B.X r) (u : z ∈ w059429 M {x}) : x ∈ w059429 M {z} := by
  obtain ⟨_, rfl, v, -⟩ := w568053 a (Set.singleton_subset_iff.2 h) u
  exact v
theorem w935268 {W} (h : W ⊆ B.X r) (u : z ∈ w059429 M W) (v : w ∈ w059429 M {z}) : w ∈ w059429 M W :=
  w573963 a h (w253176 (Set.singleton_subset_iff.2 u) v)
theorem w519493 (h : x ∈ B.X r) : v460018 (w228282.v482476 g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨w228282.w529582 _ h.1, L.w105584 h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine w228282.w129794.w399674 (a.l.w751528 g r _ u.1.1).1 (a.l.w751528 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (v463399 ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.w349374 _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.w058938.le u.2.2))).trans (L.w349374 _ _))
include l1
omit a in
theorem w216981 (h : x ∈ B.X r) : w668408 (w240665 ⊥ x) x := ((l1 g r B).1 ⊥ w419095 x h).1
omit a in
theorem w262043 (h : w668408 l x) : w496948 l x ∧ x ∈ v460018 l x ∧ v460018 l x ⊆ B.X r ∧ v460018 l x = {z | w668408 l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem w292500 (h : w668408 l x) : v460018 (w240665 ⊥ x) x ⊆ v460018 l x := fun _ u =>
  have s := w625678 a h (v463399 _)
  ⟨⟨u.1.1, w228282.w819045 s.1 u.1.2⟩, L.w208748 s.2 u.2⟩
variable (L : w779333 B r M θ)
include L
theorem w671524 (h : x ∈ B.X r) : w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M {x}) ∧
    w810138.F.dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ w419095 x h
  have := L.alg _ _ n
  rwa [w519493 a h, e, finrank_bot] at this
theorem w333558 (h : x ∈ B.X r) (u : z ∈ w059429 M {x}) : z ∈ B.X r := w228282.v542856.w042137 (w671524 a l1 L h).1.1 u
theorem v609327 {W} (c : w810138.F.v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) W) (h : x ∈ W) (u : z ∈ w059429 M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := w333558 a l1 L h.1 u
  exact ⟨m, fun f v => (w228282.w858241 (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem w700070 {W P} (s : w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ w059429 M P) :
    ∃ z ∈ P, W ⊆ v657442 M ⊥ z := by
  obtain ⟨𝒯, w097175⟩ := L.mod
  have := w978569 (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := v286093.w660881 a.G.f.w508321 w097175 (𝒞 := v657442 M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => w059429 M {z | w668408 l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (w262043 l1 (w216981 l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (w262043 l1 (w216981 l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := w568053 a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, w253176 (Set.singleton_subset_iff.2 (w262043 l1 (w216981 l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem w287841 (h : x ∈ B.X r) : IsLeast {S | w060384 M ⊥ S ∧ x ∈ S} (v657442 M ⊥ x) := by
  refine ⟨⟨⟨_, _, w216981 l1 h, v463399 _, rfl⟩, w884074 (w262043 l1 (w216981 l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := w262043 l1 o
  refine (w253176 fun p q => ?_).trans (w573963 a s)
  obtain ⟨p', q', rfl⟩ := (w031880 t l1 w419095 (w228282.w822929 a.l u) (w912113 y.lv _ L.w499190.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((w262043 l1 (e.le m)).2.2.2.le (w292500 a l1 (e.le m) q')), rfl⟩
end w837530.B
