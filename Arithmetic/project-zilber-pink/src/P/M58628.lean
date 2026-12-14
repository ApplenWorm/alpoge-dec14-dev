import P.M71857
import P.M31021
import P.M34072

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w581521.L w175273.L w892357 Matrix Polynomial
open w581521.w234091.w544874 (w426023 w900012 v908891 w055416 w005403 w133794 w584070 w416178 w939346 w719340)
open w581521.w234091.w475849 (v024928 mono v777704)
open w228282 (w228578 v482476 w419489)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : w063846} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : w234091.w028215 e)
include q
theorem w111110 {U : w508236 E.n} (s : E.Sub U) {X : ℕ} (h : w234091.w591806 U X) (h' : w234091.w591806 (w234091.w568142 E U U) X) : ∃ G, E₂.Sub G ∧ w234091.w591806 G X ∧
    ∀ a b, w426023 e a b ∈ w398963 G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ w729349 x ∈ w398963 U) ∧ a - b ∈ w398963 U := by
  let G := w601501 (e ∘ .inr) (w225675 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, w426023 e a b ∈ G ↔ b ∈ w225675 E U U ∧ a - b ∈ U := fun a b => by
    show w234091.v780494 e a b ∘ (e ∘ .inr) ∈ w225675 E U U ∧ w234091.v780494 e a b ∘ (e ∘ .inl) - w234091.v780494 e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [w578995, w349374]
  have t : w234091.w568142 E U U = w225675 E U U := Submodule.ext fun a => by
    simp only [w234091.w568142, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [w605519, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (w133794 e a) (w133794 e b)
    rw [m] at u v
    rw [w234091.w544874.w936440 q, m]
    refine ⟨w600698 le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [w605519 b']
    simp only [w550753, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := w133794 e z
    rw [m] at u
    rw [show w426023 e a b = w426023 e (a - b) 0 + w426023 e b b by rw [w416178, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (v777704 (W := W.comap (w900012 ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, w426023 e c 0, by rw [w939346]; rfl, N.w527758 (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (v777704 (W := W.comap (w900012 ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, w426023 e c c, by rw [w939346]; rfl, N.w527758 (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← w383994]
    simp only [w990276, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ w426023 e a b = w426023 e (φ ∘ a) (φ ∘ b) from w853860 φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem w866009 (x : w037870) (w942729 : w234091.w481345) : ∃ c : ℕ, ∀ (N : ℕ) y y', w219439 E N y y' → ∃ G, E₂.w668408 G (w426023 e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.v699124 G N') ∧
    ∀ w, E₂.w668408 G (w426023 e y' w) → w ∈ E.v460018 (E.v804134 y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (w942729 E) (w942729 E₂)
  choose C1 h1 using fun P : w473129 E.n => w234091.w006108.w120055 x.w120055 P hc
  obtain ⟨k, hk⟩ := v024928 (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := v286093.v159054 x.lv x.w599009 g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (v286093.w497516 g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, w731638⟩ := w111110 q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.w668408 G (w426023 e (v089970 γ v) (v089970 γ y)) := ⟨(w719340 q _ _).2 ⟨m'.1, o'.1⟩, g1, (w731638 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, w807418⟩ := (hb _ _ g2).1 _ (w115923 ad)
  have p := (((x.lv E₂ 3).1 _).1 ((w005403 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : v089970 (v908891 e (η * γ⁻¹) γ⁻¹) (w426023 e (v089970 γ v) (v089970 γ y)) = w426023 e (v089970 η v) y := by
    rw [w055416, ← v286093.w963817, ← v286093.w963817, inv_mul_cancel_right, inv_mul_cancel, v286093.v834731]
  have w570428 := (v286093.v159054 x.lv x.w599009 p (w115923 ad)).1
  refine ⟨_, e1 ▸ ⟨w570428.1, w570428.2.1, v286093.w035153 ad.2.2⟩, ⟨N', nb.trans (hk _), v286093.w497516 p w807418⟩, fun w u => ?_⟩
  have u1 := v286093.w035153 (γ := (v908891 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : w426023 e (v089970 η v) w = v089970 (v908891 e (η * γ⁻¹) γ⁻¹) (w426023 e (v089970 γ v) (v089970 γ w)) := by
    rw [w055416, ← v286093.w963817, ← v286093.w963817, inv_mul_cancel_right, inv_mul_cancel, v286093.v834731]
  rw [v924111, e2, ← v286093.w963817, inv_mul_cancel, v286093.v834731] at u1
  have w247127 := ((w719340 q _ _).1 u.1).2
  obtain ⟨w', w187560, w850106⟩ := t.ge (show v089970 γ w ∈ _ from ⟨v286093.w688049 g w247127, by simpa using sub_mem m'.2 ((w731638 _ _).1 u1).2⟩)
  have := congrArg (v089970 γ⁻¹) w850106
  rw [← v286093.w963817, ← v286093.w963817, inv_mul_cancel, v286093.v834731, v286093.v834731] at this
  exact w208748 hm (this ▸ w187560)
end
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {p z : B.P r} (a : w481439) (l1 : w436873) (w419095 : w228282.w642562.w886607 𝔲)
theorem w813017 {l : B.L r} {N N' : ℕ} (h : w117227 l N) (u : N ≤ N') : w117227 l N' := ⟨w228282.w622667 h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def w096865 {B₂ : w892357 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : w228282.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, w668408 l (w403562 e s p) ∧ w117227 l N ∧ ∀ z ∈ B.X r, w668408 l (w403562 e s z) → z ∈ v460018 (w240665 𝔲 p) p
include a l1 w419095
theorem w118672 (h : p ∈ B.X r) (u : z ∈ v460018 (w240665 𝔲 p) p) (m : w457948 (w240665 𝔲 p) p ≤ w457948 (w240665 𝔲 z) z) : v460018 (w240665 𝔲 p) p = v460018 (w240665 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 w419095 p h).1
  obtain ⟨n1, w570428, w074350, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := w625678 (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← w570428]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 w419095 z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, w074350])).antisymm (w596890 le)
theorem w396265 (h : p ∈ B.X r) (u : z ∈ v460018 (v482476 g 𝔲, ⊥) p) : z ∈ B.X r ∧ v460018 (w240665 𝔲 z) z = v460018 (w240665 𝔲 p) p ∧
    w457948 (w240665 𝔲 z) z = w457948 (w240665 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ v460018 (v482476 g 𝔲, ⊥) p, z ∈ v460018 (w240665 𝔲 p) p ∧ w240665 𝔲 z ≤ w240665 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => w625678 a ((((L _ p).1 ((l1 g r B).1 𝔲 w419095 p h).1).2 z).1 v) le_sup_right).2
      (w596890 ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, w570428, w074350, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 w419095 p h).2.1
  rw [(k p h z u).2.antisymm (k z (w570428 u) p ((w074350 z u).2.1.ge n1)).2]
  obtain ⟨-, w809400, w888237, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 w419095 p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨w570428 u, w809400, w888237⟩
theorem w710985 (x : w037870) (y : w281848) (w749342 : w432984) (two : w616915) {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : w234091.w028215 e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, w228282.w642562.w775760 𝔲 N s.1 p.1 → w219439 B.E N (B.v687841 p) (B.v687841 s) → ∀ z ∈ v460018 (v482476 g 𝔲, ⊥) p,
      ∀ γ₁ γ, w419489 γ₁ → w419489 γ → ∀ δ₁ ∈ B.D.w499190 3, ∀ δ ∈ B.D.w499190 3, w096865 e 𝔲 (v481252 γ₁ δ₁ s) ((N + 2) ^ c) (v481252 γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := w866009 q₂ x y.w942729
  obtain ⟨-, c', w731930⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, w109143⟩ := w228282.N.w492873 (g := g) a.G a.l w419095 g r
  obtain ⟨k, hk⟩ := v024928 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, w731638⟩, w969539⟩ := hc N _ _ nb
  obtain ⟨U, u1, w780697⟩ := w731930 G
  obtain ⟨n₂, w991243, u4⟩ := u1 _ _ (w115923 g1) w731638
  obtain ⟨𝔥, h1, h2⟩ := w109143 𝔮 _ n a1 a2
  obtain ⟨w617143, w020316, -⟩ := w396265 a l1 w419095 hp hz
  have w747348 : w668408 (𝔥, U) (w403562 e s z) := (w780697 𝔥 s z).2 ⟨(h2 _ hs.1 _ w617143.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (w058938.le hz.2.2)]⟩
  have w583709 : w117227 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨w228282.w622667 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((w991243.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.w055765 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, v481252 γ₂ (v908891 e δ₁ δ) (w403562 e s w) = w403562 e (v481252 γ₁ δ₁ s) (v481252 γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (w055416 _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (w749342 _ (r + r) B₂).1 γ₂ i₂ _ ((w005403 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, w570428⟩ := (L _ _).1 w747348
  obtain ⟨-, w823203, w748634, -⟩ := t2 _ n1
  refine ⟨l, e2 z w617143 ▸ w823203 w747348, t1 _ w583709, fun w h u => ?_⟩
  have w247127 := (w031880 w749342 l1 w419095 (w228282.w208700 a.l i) (inv_mem d) h).1
  have w187560 := w764554 a (w228282.w208700 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at w187560
  obtain ⟨v, v1, v2⟩ := w748634.ge ((((L _ _).1 (w823203 w747348)).2 _).2 u)
  have v3 := congrArg (v481252 γ₂⁻¹ (v908891 e δ₁ δ)⁻¹) v2
  rw [w764554 a i₂ _ (((L _ _).2 n1).2.1 v1), ← w187560, ← e2 _ w247127, w764554 a i₂ _ ⟨((a.l.w055765 g r g r).1 _ _).1.2 ⟨hs.1, w247127.1⟩,
    (w719340 q _ _).2 ⟨hs.2, w247127.2⟩⟩] at v3
  obtain ⟨w490815, w269817⟩ := (w780697 𝔥 s _).1 (v3 ▸ (w570428 v).1 v1)
  obtain ⟨T, v6, w623771⟩ := (h2 _ hs.1 _ w247127.1).1 w490815
  refine (w031880 w749342 l1 w419095 i d w617143).2.1.le ⟨_, w020316.ge ⟨⟨w247127.1, ?_⟩, w969539 _ w269817⟩, w187560⟩
  simpa [w240665] using sub_mem (a3 _ (w228282.w529582 _ hs.1) T v6.1 w623771).2 (w228282.w819045 le_sup_right v6.2)
end w175273.J
