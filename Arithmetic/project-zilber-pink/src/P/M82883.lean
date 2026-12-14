import P.M17517
import P.M50068
import P.M98250

set_option autoImplicit false
noncomputable section
namespace w175273.T
open w581521 w581521.w234091 w581521.w234091.w544874 w892357 Module
open w810138 (w478944)
open w810138.F
open w228282 (v482476)
open w228282.v542856 (up w042137 w594651 v467137 v105279 w744000)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}

theorem w416297 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem w978569 : Countable (B.L r) :=
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := w416297 (w810138.v460876 (g + r) ℚ)
  have : Countable (w810138.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := w416297 (w295602 B.E.n ℚ)
  inferInstance
theorem w057660 {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem w965465 {l l' : B.L r} (h : l ≤ l') (z : B.P r) : v460018 l z ⊆ v460018 l' z := fun _ t => ⟨w228282.w208748 h.1 _ t.1, t.2.1, v286093.w627527 h.2 t.2.2⟩
theorem w566718 {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : w892357.v833398 V z ≤ w892357.v833398 W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : w481439) (x : w037870) (w749342 : w432984) (w894543 : 3 ∣ M)
include a x w749342 w894543
theorem w872739 {κ : Type} {θ : B.P r → κ → ℂ} (w097175 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (θ x) (θ z) ↔ z ∈ w059429 M (v460018 (v482476 g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ w228282.w457624 g r M) {δ} (v : δ ∈ B.D.w499190 M) : v481252 γ δ z ∈ B.X r ∧ w478944 (θ z) (θ (v481252 γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (w749342 g r B).1 γ (w228282.w822929 a.l u) δ (w912113 x.lv _ w894543 v)
  ⟨(t z m).1, (w097175 z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨w228282.w529582 _ m.1, v286093.w529582 ((w105584 B m.1).2 m.2)⟩, rfl⟩⟩

theorem w264989 (y : w281848) (l1 : w436873) (w079641 : w968803) (w731930 : w616915) {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (w855738 : w028215 e)
    (w419095 : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 w111452 ζ}
    (w097175 : v827334 (B.X r) θ 𝒯) (w302158 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (θ x) (θ z) ↔ z ∈ w059429 M (v460018 (v482476 g 𝔲, ⊥) x))
    (w728557 : v827334 (B₂.X (r + r)) Θ w111452)
    (w427993 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), w478944 (Θ x) (Θ z) ↔ z ∈ w059429 M (v460018 (v482476 (g + g) (w780697 𝔲), ⊥) x))
    (al : ∀ l x, w496948 l x → v482476 g 𝔲 ≤ l.1 → w989219 (B.X r) (w357546 θ) (w059429 M (v460018 l x)) ∧
      dim (B.X r) (w357546 θ) (w059429 M (v460018 l x)) + finrank ℚ 𝔲 = w457948 l x)
    (al₂ : ∀ l x, w496948 l x → v482476 (g + g) (w780697 𝔲) ≤ l.1 → w989219 (B₂.X (r + r)) (w357546 Θ) (w059429 M (v460018 l x)) ∧
      dim (B₂.X (r + r)) (w357546 Θ) (w059429 M (v460018 l x)) + finrank ℚ (w780697 𝔲) = w457948 l x)
    (w579066 : ∀ W (𝒞 : Set (Set (B.P r))), w989219 (B.X r) (w357546 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, v556251 (B.X r) (w357546 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (w573453 : Spec (B₂.X (r + r)) Θ (w060384 M (w780697 𝔲)) (v657442 M (w780697 𝔲)) (w632472 M) ζ)
    (zp : w485932 (B₂.X (r + r)) (w357546 Θ) (w060384 M (w780697 𝔲)))
    (c2 : ∀ W, v556251 (B.X r ×ˢ B.X r) (w357546 fun p => w504903 (θ p.1) (θ p.2)) W ↔ v556251 (B.X r ×ˢ B.X r) (w357546 fun p => Θ (w403562 e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : w755641 (B.X r) (w357546 θ) (w879484 M 𝔲 p) ∧ w485932 (B.X r) (w357546 θ) (w879484 M 𝔲 p) := by
  have no := (a.G.f.w602140 _ _ _ _ _ w097175).1
  have w138401 := (a.G.f.w602140 _ _ _ _ _ w728557).1
  have m : ∀ z ∈ B.X r, w403562 e p z ∈ B₂.X (r + r) := fun z t => (w645524 w855738).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, w403562 e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (w645524 w855738).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have w962180 := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have w684822 := @w859119 g r M 𝔲 B B₂ e a y w855738 p w419095 w731930
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have w731930 := (w731930 g r B B B₂ e E₂ e₂ w855738 p₂).1 p hp
  have cl : ∀ W, v556251 (B.X r) (w357546 θ) W ↔ v556251 (B.X r) (w357546 fun z => Θ (w403562 e p z)) W := fun W => ⟨fun c =>
    w876644 ((c2 (B.X r ×ˢ W)).1 (w003400 (w341567 (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (w876644 c Prod.snd id (Set.prod_mono_right (w042137 c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => w097175.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (w042137 c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => w844588.2 ⟨w042137 c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (w844588.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (w844588.1 (w475768 (v := θ p) (ψ := θ) (w876644 (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (w403562 e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (w403562 e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨w042137 c h, v q h⟩, w'⟩⟩⟩
  have w234395 : v556251 (B₂.X (r + r)) (w357546 Θ) (up (B₂.X (r + r)) Θ (w403562 e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.w055765 g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, w668408 (𝔥, ⊤) (w403562 e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (w105584 B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.w889875⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (w018338 a.l (w139071 w419095) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (w584336 a.l w419095 hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : v556251 (B₂.X (r + r)) (w357546 Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => w403562 e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => w576349 c (w884074 ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := w133794 e t
      have s := w442121 w855738 (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := w872739 a x w749342 w894543 w427993 ((w645524 w855738).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert w594651 c' ((c2 _).1 (w341567 (v500975 (φ := fun q : B.P r × B.P r => θ q.1) (w097175.ne p hp) fun q t => w097175.ne _ t.1) fun q t => w097175.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, w929155 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, w228282.C.w864450 (w576349 ((c2 _).2 (v500975 (w728557.ne _ (m _ u.2)) fun q t => w728557.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, w929155 _⟩ u (w390009 v (w929155 _))).2 s⟩
  have w141970 : ∀ W, v556251 (B.X r) (w357546 θ) W → {z ∈ B.X r | w403562 e p z ∈ up (B₂.X (r + r)) Θ (w403562 e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (w744000 m ((cl W).1 c) h.1).1 h.2, fun h => ⟨w042137 c h, (w744000 m ((cl W).1 c) (w042137 c h)).2 h⟩⟩
  have hy : w228282.K.w745139.v724991 (B.X r) (w357546 θ) (B₂.X (r + r)) (w357546 Θ) (up (B₂.X (r + r)) Θ (w403562 e p)) :=
    ⟨fun W W₁ => by ext T; simp only [w228282.v542856.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [w228282.v542856.up], ⟨fun W c => ⟨w594651 w234395 ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, w042137 c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← w141970 W c, e, w141970 W₁ c₁], fun W' c => ⟨_, (cl _).2 (v105279 m c.1), v467137 m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have w506766 : ∀ l z, w668408 l (w403562 e p z) → v482476 (g + g) (w780697 𝔲) ≤ l.1 → w989219 (B.X r) (w357546 θ) (w059429 M {w | w668408 l (w403562 e p w)}) ∧
      dim (B.X r) (w357546 θ) (w059429 M {w | w668408 l (w403562 e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(w892357.v833398 (v460018 l (w403562 e p z)) (w403562 e p z) ⊓ w892357.v833398 (w403562 e p '' B.X r) (w403562 e p z)) := fun l z h u => by
    have t := (w442121 w855738 h).2
    obtain ⟨k, o, u', q⟩ := v892529 a y w855738 w419095 h u
    obtain ⟨k₁, o₁, q₁, d⟩ := w731930 k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := w731930 (𝔭, ⊤) z ⟨(p2 _ t.1).1.w831843 a.l, (w105584 B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
    rw [show v460018 (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (w105584 B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (w105584 B s.1).2 s.2, L.w889875⟩⟩] at q₂
    have q₃ : v460018 l (w403562 e p z) ∩ v460018 k₂ (w403562 e p z) = v460018 k₁ (w403562 e p z) := by
      rw [show v460018 k₂ (w403562 e p z) = _ from q₂, show v460018 k₁ (w403562 e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (w442121 w855738 s).2, rfl⟩
    rw [← q, ← show v460018 k₂ (w403562 e p z) = w403562 e p '' B.X r from q₂, ← (w079641 _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((w962180 _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (w079641 _ _ B₂ k₁ (w403562 e p z) o₁).2.1, show w457948 k₁ (w403562 e p z) = _ from d]
    exact al k z o u'
  have w743629 : ∀ S, w879484 M 𝔲 p S → w989219 (B.X r) (w357546 θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := w684822.1 h
    exact (w506766 l z k u).1
  have am : ∀ z ∈ B.X r, w668408 (w240665 (w780697 𝔲) (w403562 e p z)) (w403562 e p z) := fun z t => ((l1 _ _ B₂).1 _ (w139071 w419095) _ (m z t)).1
  let F := fun z => w059429 M {w | w668408 (w240665 (w780697 𝔲) (w403562 e p z)) (w403562 e p w)}
  have w589363 : ∀ z ∈ B.X r, w879484 M 𝔲 p (F z) := fun z t => w684822.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have w222901 : ∀ S, w879484 M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := w684822.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (w253176 fun t k => ?_).trans (w573963 a fun _ s => (w442121 w855738 s).2)
    have w383109 := (w442121 w855738 s).2
    have i' := w228282.w822929 a.l i
    have mt := (w872739 a x w749342 w894543 w302158 (w442121 w855738 k).2 (inv_mem i) (inv_mem j)).1
    have w601501 : v481252 γ δ (v481252 γ⁻¹ δ⁻¹ t) = t := by simpa using w764554 a (w228282.w208700 a.l i') δ⁻¹ (w442121 w855738 k).2
    obtain ⟨γ', c, δ', d, f⟩ := w482160 a w855738 x.lv hp i' (w912113 x.lv _ w894543 j)
    have k' := ((ad _ _ (am _ (w872739 a x w749342 w894543 w302158 w383109 i j).1)).2 _).2 k
    rw [f w w383109, ← (w031880 w749342 l1 (w139071 w419095) c d (m w w383109)).2.1, ← w601501, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (w965465 (w625678 a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, w601501.symm⟩
    rwa [Set.mem_setOf_eq, ← w764554 a c δ' (m _ mt), ← q, w764554 a c δ' ⟨z.1.1, (w105584 B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, w989219 (B.X r) (w357546 θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @w978569 _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := w579066 W (F '' W) h ((Set.countable_range fun l => w059429 M {w | w668408 l (w403562 e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (w743629 _ (w589363 z (w042137 h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, w884074 (am z (w042137 h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, w989219 (B.X r) (w357546 θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | w879484 M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨w589363 z (w042137 h.1 u), v⟩, fun S s => w222901 S s.1 z (s.2 u)⟩
  have w309973 : ∀ W, w989219 (B.X r) (w357546 θ) W → ∀ z ∈ W, W ⊆ F z →
      w316019 (B₂.X (r + r)) (w357546 Θ) (w060384 M (w780697 𝔲)) (up (B₂.X (r + r)) Θ (w403562 e p) W) + finrank ℚ (w780697 𝔲) + dim (B.X r) (w357546 θ) (F z) =
        w316019 (B.X r) (w357546 θ) (w879484 M 𝔲 p) W + w457948 (w240665 (w780697 𝔲) (w403562 e p z)) (w403562 e p z) := fun W h z u v => by
    have t := w042137 h.1 u
    obtain ⟨s1, s2⟩ := w573453.least _ (m z t)
    have c := (w573453.sub _ s1.1).1.1
    have c' := (cl _).2 (v105279 m c)
    have w624511 : ∀ w ∈ F z, w403562 e p w ∈ v657442 M (w780697 𝔲) (w403562 e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, w570428⟩ := w872739 a x w749342 w894543 w302158 (w442121 w855738 f).2 b d
      exact (w576349 c' ⟨(w442121 w855738 f).2, w884074 (((ad _ _ (am z t)).2 _).2 f)⟩ n1 w570428).2
    rw [w523262 a.G.f.w398042 no (le W h z u v), w523262 a.G.f.w398042 w138401 (w060384 := w060384 M (w780697 𝔲)) (Z := v657442 M (w780697 𝔲) (w403562 e p z))
      (W := up (B₂.X (r + r)) Θ (w403562 e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => w576349 c (w624511 w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, w929155 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := w228282.K.w745139.v896824 hy h.1
    unfold w892357.v657442
    omega
  refine ⟨⟨w743629, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((w228282.K.w745139.v313736 hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(w228282.K.w745139.v313736 hy o.1.1).1 o.1, w228282.K.w745139.mono hy o.2.1, fun W' c1 c2 w915672 => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := w228282.K.w745139.v403300 hy c1.1 (w915672.trans (w228282.K.w745139.w373349 hy hV.1).2)
  have s := (w228282.K.w745139.v313736 hy c).2 c1
  have w833695 := (w228282.K.w745139.w953415 hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s w833695 (w228282.K.w745139.v419109 hy c hV.1 w915672)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (w833695.1 u)
  have w383109 := (w442121 w855738 f).2
  have d1 := w309973 W o.1 w (w576349 o.1.1 u w383109 (w228282.C.w203803 (w872739 a x w749342 w894543 w302158 w383109 b d).2))
    (v.trans (w222901 _ (w589363 w w383109) _ ⟨γ, b, δ, d, w, am w w383109, rfl⟩))
  have d2 := w309973 W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (w506766 _ w (am w w383109) le_sup_right).2
  have w485701 : dim _ _ (F z₁) + _ = _ := (w506766 _ w f le_sup_right).2
  have w531433 := w057660 (w566718 (w965465 (w625678 a f le_sup_right) (w403562 e p w)) (w403562 e p w)) (w892357.v833398 (w403562 e p '' B.X r) (w403562 e p w))
  rw [(w079641 _ _ B₂ _ _ (ad _ _ (am w w383109)).1).2.1, (w079641 _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((w962180 _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (w042137 c u₁)))).2.2.1] at w531433
  omega
omit w749342 w894543

theorem w028960 (y : w281848) (w079641 : w968803) : w749217 := by
  intro w749342 l1 _ w731930 _ w097175 _ al w579066 S sp zp g
  refine w228282.w143928.mono (w228282.w143928.v873474 (w228282.w143928.v873474 (w228282.w143928.v873474 (a.b.w043067 g) (w228282.w143928.v873474 (a.b.w043067 (g + g)) (a.b.w866508 (g + g))))
    (w228282.w143928.v873474 (w097175 g) (w228282.w143928.v873474 (al g) (w579066 g)))) (w228282.w143928.v873474 (w097175 (g + g)) (w228282.w143928.v873474 (al (g + g)) (w228282.w143928.v873474 (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, w061222, hg₂⟩, mu⟩, w097175, al, w579066⟩, w728557, al₂, sp, zp⟩ r 𝔲 𝒟 w894543 B p hp
  obtain ⟨B₂, e, w855738⟩ : ∃ (B₂ : w892357 (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), w028215 e :=
    let ⟨D, e, w855738⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.w728920 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, w855738⟩
  obtain ⟨w002542⟩ := mu (r + r) _ (w139071 𝒟.symm)
  have b := ((S.C B.D).base M m0 w894543).1
  have b₂ := ((S.C B₂.D).base M m0 w894543).1
  obtain ⟨⟨𝒯, w097175⟩, w302158⟩ := w097175 r 𝔲 𝒟 w894543 B _ _ _ b
  obtain ⟨⟨w111452, w728557⟩, w427993⟩ := w728557 _ _ w002542 w894543 B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ w002542 w894543 B₂
  exact w264989 a x w749342 w894543 y l1 w079641 w731930 w855738 𝒟.symm w097175 w302158 w728557 w427993 (al r 𝔲 𝒟 w894543 B _ _ _ b) (al₂ _ _ w002542 w894543 B₂ _ _ _ b₂)
    (w579066 r 𝔲 𝒟 w894543 B _ _ _ b).2 sp (zp _ _ w002542 w894543 B₂)
    (w485342 a x w855738 w894543 (a.b.w860498 g r M c 𝒮 hg) (a.b.w860498 _ _ M c₂ w061222 hg₂) 𝒟 w002542 b b₂) hp
end w175273.T
