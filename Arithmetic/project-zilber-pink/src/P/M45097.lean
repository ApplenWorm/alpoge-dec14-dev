import P.M36625
import P.M44305
import P.M58628
import P.M34420
import P.M83926
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w837530.w173385
open w581521 w581521.L w175273 w175273.L w175273.w892357 Matrix
open w581521.w234091.w544874 (w426023 w900012 v908891 w055416 w005403 w133794 w416178 w939346 w719340)
open w581521.w234091.w475849 (mono v777704)
open w399838 (w524132 A w265480 w733626 w224615)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E w878712 E' E₂ : w063846} {e' : Fin w878712.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : w508236 E.n} {t : w295602 E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem w482155 (U V : w508236 E.n) : w234091.w568142 E U V = w225675 E U V := Submodule.ext fun a => by
  simp only [w234091.w568142, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [w605519, neg_mem_iff]
theorem v784864 (h : w234091.w028215 e') (q : w234091.w028215 e₂) (s : E.Sub U) {W : w508236 E.n} (s' : E.Sub W) (l : W ≤ w225675 E U U) {X : ℕ} (o : 1 ≤ X) (h1 : w234091.w591806 U X)
    (h2 : w234091.w591806 W X) : ∃ G, E₂.Sub G ∧ w234091.w591806 G X ∧ ∀ a c b, w426023 e₂ a (w426023 e' c b) ∈ w398963 G ↔ b ∈ w398963 W ∧ a - b ∈ w398963 U := by
  let G := w601501 ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, w426023 e₂ a (w426023 e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (w234091.v780494 e₂ a (w234091.v780494 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      w234091.v780494 e₂ a (w234091.v780494 e' c b) ∘ (e₂ ∘ .inl) - (w234091.v780494 e₂ a (w234091.v780494 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [w578995, w349374, w349374]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (w133794 e₂ a) (w133794 e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (w133794 e' a') (w133794 e' b')
    rw [m] at u v
    rw [w234091.w544874.w936440 q, w234091.w544874.w936440 h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [w605519 b']
    simp only [w550753, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := w133794 e₂ z
    obtain ⟨c, b, rfl⟩ := w133794 e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}).comap (w900012 ℚ e₂ ∘ₗ LinearMap.id.prodMap (w900012 ℚ e'))
    have k : ∀ (a : w295602 E.n ℤ) (c : w295602 w878712.n ℤ) (b : w295602 E.n ℤ), w684624 b ∈ W → w684624 a - w684624 b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (w684624 a, w684624 c, w684624 b) ∈ V :=
      fun a c b w456038 w475049 w303567 w824431 w353047 => Submodule.subset_span ⟨(m _ _ _).2 ⟨w456038, w475049⟩, w426023 e₂ a (w426023 e' c b), by rw [w939346, w939346]; rfl,
        N.w527758 (P := (|·| ≤ (X : ℤ))) w303567 (N.w527758 (P := (|·| ≤ (X : ℤ))) w824431 w353047)⟩
    have z0 : ∀ n, w684624 (0 : w295602 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have w456038 : (a - b, 0, 0) ∈ V := v777704 (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have w475049 : (b, 0, b) ∈ V := v777704 (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have w303567 : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show w684624 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [w684624, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem w456038 w475049) w303567
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [w990276, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ w426023 e₂ a (w426023 e' c b) = w426023 e₂ (φ ∘ a) (φ ∘ w426023 e' c b) from w853860 φ, show φ ∘ w426023 e' c b = w426023 e' (φ ∘ c) (φ ∘ b) from w853860 φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def w062698 (U : w508236 E.n) (t : w295602 E.n ℤ) (a b : w295602 E.n ℝ) : Prop := E.w496948 U a ∧ b ∈ E.v460018 U a ∧ w234091.w290982 E U t b
theorem w465623 {n : ℕ} (γ : w473129 n) (y : w295602 n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731]
theorem w899648 (s : w224615 E R) {R' : ℕ} (l : R ≤ R') : w224615 E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem v512875 (g : w265480 F) (_ : w524132 R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (w599283 l _)).trans (g.le _)).trans (w922984 g le_rfl)
theorem w710186 (w942729 : w399838.w651187.w349564) (g : w265480 F) (s : w224615 E R) {j : ℕ} (l : 4 ≤ j) {U : w508236 E.n} (h : w234091.w591806 U (F^[j] R)) :
    (∀ y, E.w496948 U y → ∃ N ≤ F^[j + 1] R, E.v699124 U N) ∧ ∀ V, w234091.w591806 V (F^[j] R) → w234091.w591806 (U ⊓ V) (F^[j + 1] R) ∧ w234091.w591806 (w225675 E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := w942729 E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : w524132 (F^[j] R) := le_trans s.1 (w805401 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := v512875 g s.1 (w399838.w693945.w857491 b (w399838.w693945.ad (j := 0) b le_rfl (w399838.w693945.w220534 b (by decide)))
    (w399838.w693945.v381367 (((c1.trans (w599283 (by decide) R)).trans (w283641 g 4 R)).trans (w805401 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, w482155 U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : w037870)
include x
theorem w062698.v481252 {γ : w473129 E.n} (g : γ ∈ E.w499190 3) {a b} (h : w062698 U t a b) : w062698 (U.map (w430843 γ).mulVecLin) (γ.1 *ᵥ t) (v089970 γ a) (v089970 γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(v286093.v159054 x.lv x.w599009 g h.1).1, (v286093.v159054 x.lv x.w599009 g h.1).2.1.le ⟨b, h.2.1, rfl⟩, w234091.w006108.w921872 g h.2.2⟩
theorem w174028 {γ : w473129 E.n} (g : γ ∈ E.w499190 3) {a} (h : E.w668408 U a) : E.w668408 (U.map (w430843 γ).mulVecLin) (v089970 γ a) :=
  have n := (v286093.v159054 x.lv x.w599009 (((x.lv E 3).1 γ).1 g).1 (w115923 h)).1
  ⟨n.1, n.2.1, v286093.w035153 h.2.2⟩
theorem v040221 (w942729 : w399838.w651187.w349564) (g : w265480 F) (h : w234091.w028215 e') (q : w234091.w028215 e₂) (s : w224615 E R) (u : E.Sub U) (m : w684624 t ∈ U) (h1 : w234091.w591806 U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, w234091.w591806 G (F^[8] R) ∧ ∀ a c b, E₂.w668408 G (w426023 e₂ a (w426023 e' c b)) ↔ c ∈ w878712.X ∧ w062698 U t a b := by
  have w277002 : ∀ X, w234091.w591806 (⊥ : w508236 E.n) X := fun _ => show (⊥ : w508236 E.n) ≤ _ from bot_le
  have s1 := ((w710186 w942729 g s le_rfl (U := Submodule.span ℚ {w684624 t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (w277002 _)).2
  have s2 := ((w710186 w942729 g s (j := 5) (by decide) (mono h1 (w805401 g (by decide) R))).2 _ s1).1
  have w624511 := ((w710186 w942729 g s (j := 6) (by decide) s2).2 _ (w277002 _)).2
  have w886459 := ((w710186 w942729 g s (j := 7) (by decide) (mono ((w710186 w942729 g s le_rfl h1).2 _ h1).2 (w805401 g (by decide) R))).2 _ w624511).1
  obtain ⟨G, g1, g2, w731638⟩ := v784864 h q u (W := _ ⊓ _) (fun a p b r => ⟨w600698 le_rfl a p.1 b r.1, w600698 bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (w805401 g (Nat.zero_le 8) R))) (mono h1 (w805401 g (by decide) R)) w886459
  have hC : ∀ a, a ∈ U ⊓ w225675 E (Submodule.span ℚ {w684624 t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ w684624 t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := w731638 a c b
  rw [w442435, Submodule.mem_inf, w383994, w383994, w058938] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, w042049, w182631⟩ => ⟨(w719340 q _ _).2 ⟨p2.1, (w719340 h _ _).2 ⟨p1, w042049.1⟩⟩, g1, this.2
    ⟨⟨((x.w497427 E U a p2).1 b w042049).1.2.2, fun a v => w182631.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem w042049.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (w719340 q _ _).1 p1
  obtain ⟨r2, w080042⟩ := (w719340 h _ _).1 r2
  obtain ⟨⟨w773159, w126696⟩, w884570⟩ := this.1 p2
  exact ⟨r2, ((x.w497427 E U b ⟨w080042, u, w773159⟩).1 a ⟨r1, w884570⟩).1, ⟨w080042, by simpa using neg_mem w884570⟩, m, fun a v w => w126696 a ((hC a).2 ⟨v, w⟩)⟩
theorem v451400 (t1 : w234091.v999912) (w942729 : w399838.w651187.w349564) (g : w265480 F) (re : w399838.w883958 F) (pt : w399838.w764516.w458504 F) (h : w234091.w028215 e') (q : w234091.w028215 e₂) (s : w224615 E R)
    (s₂ : w224615 E₂ R) {y c₀} (n : E.w496948 U y) (c0 : c₀ ∈ w878712.X) {N : ℕ} (l : N ≤ R) (d : E.v699124 U N) : ∃ t G, (∀ y, E.w496948 U y → ∃ y', w062698 U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.v699124 G n) ∧ ∀ a c b, E₂.w668408 G (w426023 e₂ a (w426023 e' c b)) ↔ c ∈ w878712.X ∧ w062698 U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have w109143 := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (v286093.v159054 x.lv x.w599009 w109143 n).1
  obtain ⟨v, w573381⟩ := ((x.w924829 E _ _ n').2.1 N).1 (v286093.w497516 w109143 d)
  obtain ⟨t₀, t2, w823203⟩ := pt E R _ s le_rfl
  have b : ∀ j, w524132 (F^[j] R) := fun j => le_trans s.1 (w805401 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := v512875 g s.1 (j := 2) (w399838.w693945.v665522 (b 2) (w399838.w693945.v381367 le_rfl) (w399838.w693945.w857491 (j := 0) (b 2)
    (l.trans (w805401 g (Nat.zero_le 2) R)) (w399838.w693945.w220534 (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (w899648 s (w576097 g R).le)).2.1 _ _ N v r n' w573381 i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := v512875 g s.1 (j := 3) (w399838.w693945.v665522 (b 3) (w399838.w693945.v381367 (s.2.1.1.trans (w805401 g (Nat.zero_le 3) R)))
    (w399838.w693945.v665522 (j := 0) (b 3) le_rfl (w805401 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := v040221 x w942729 g h q s n'.2.1 (w573381.2 t₀).1 (w234091.w006108.w487574 w573381 n' fun i => Submodule.subset_span ⟨(w573381.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (w805401 g (by decide) R))⟩) fun i => (w234091.w475849.w236842 (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (w005403 q x.lv dvd_rfl _).2 ⟨_, hγ, _, (w005403 h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, v089970 (v908891 e₂ γ (v908891 e' 1 γ)) (w426023 e₂ a (w426023 e' c b)) = w426023 e₂ (v089970 γ a) (w426023 e' c (v089970 γ b)) := fun a c b => by
    rw [w055416, w055416, v286093.v834731]
  have w601501 : ∀ a b, w062698 _ (v *ᵥ t₀) (v089970 γ a) b → w062698 U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (v089970 γ⁻¹ b) := fun a b w => by
    have := w062698.v481252 x (U := U.map (w430843 γ).mulVecLin) (inv_mem hγ) w
    rwa [v924111, w465623] at this
  have ex : ∀ y, E.w496948 U y → ∃ y', w062698 _ (v *ᵥ t₀) (v089970 γ y) y' := fun y n =>
    have n' := (v286093.v159054 x.lv x.w599009 w109143 n).1
    (t1 E t₀ _ _ N v w823203 n' w573381).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (w710186 w942729 g s₂ (by decide) g1).1 _ (w115923 ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, w601501 y y' w⟩, ⟨N', d1, v286093.w497516 (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := w174028 x (inv_mem (inv_mem p)) w
    rw [v924111, inv_inv, e1, g2] at this
    exact ⟨this.1, w465623 γ b ▸ w601501 a _ this.2⟩
  · have := w062698.v481252 x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := w174028 x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, w465623] at this

theorem w470628 (a : w481439) (t1 : w234091.v999912) (sl : w056784.w157560) (w942729 : w399838.w651187.w349564) (S : w911996) (g : w265480 F) (re : w399838.w883958 F) (pt : w399838.w764516.w458504 F) :
    w820061 (w733626 F) S := by
  intro g₀ M lv b _ R w785716 E' E₂ e' h e₂ q _ s₂ l z n u ⟨w617143, N, w020316, w209388⟩
  obtain ⟨𝔮, 𝔟, w271382, w200115, 𝒟, γ, a1, a2, a3, s, w379032, hγ, hs⟩ := sl g₀ M lv b.r R w785716.1.1 b.𝔲 l.1 z.1 n.1 u w617143
  obtain ⟨t, G, p1, ⟨N', p2, w042049⟩, w182631⟩ := v451400 x t1 w942729 g re pt h q w785716.2.2.2.1 s₂ n.2 ((b.B.w938532.2.1 _ _).1 n.2.1).1 w020316 w209388
  obtain ⟨𝔥, w746137, w707706⟩ := w228282.w753698.w405115 a.l.w751528 𝔮 𝔟 w271382 a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs w271382 (.inr (.inr rfl))
  have e1 : w299695.E 20 R ≤ F^[1] R := w029068 g (m := 0) s₂.1 le_rfl
  have w747348 : w524132 (F^[1] R) := le_trans s₂.1 (w576097 g R).le
  have e2 := w399838.w693945.v665522 (j := 0) w747348 e1 e1
  have w694113 := (v512875 g s₂.1 (w399838.w693945.ad w747348 e2 e2)).trans (w805401 g (n := 99) (by decide) R)
  replace e1 := e1.trans (w805401 g (n := 99) (by decide) R)
  have nb : ∀ T, w228282.w668408 𝔮 T → w228282.w496948 𝔟 T := fun T k =>
    (((a.l.w556812 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.w731507 a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, w271382, w200115, 𝒟, t, a1, a2, a3, ⟨⟨w379032.1.1.trans e1, w379032.1.2.trans e1⟩, w379032.2.1.trans e1, fun i => (w379032.2.2.1 i).trans e1,
    le_trans w379032.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨w228282.w622667 ⟨γ, hγ, w228282.w753698.w951664 c1 s1⟩ e1, N, w020316.trans (w805401 g (Nat.zero_le 99) R), w209388⟩, 𝔥, G,
    w228282.w753698.w546246 a.l hγ a1.2.1 s.le.1 s.le.2.2.1 w746137 e1 w694113 (w228282.w753698.w951664 c1 s1) (w228282.w753698.w951664 c2 s2),
    ⟨N', p2.trans (w805401 g (by decide) R), w042049⟩, w707706, fun w w' => ⟨fun ⟨w456038, w475049⟩ => ?_, fun ⟨k, r⟩ => ⟨(w707706 _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (w182631 _ _ _).2 ⟨((h.2.1 _ _).1 (w105584 (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, w303567, w824431, w353047⟩ := (w707706 _).1 w456038
  obtain ⟨rfl, rfl⟩ := w857999 e
  obtain ⟨-, w629055, w839076⟩ := (w182631 _ _ _).1 w475049
  exact ⟨w303567, ⟨nb _ w303567, w629055⟩, w353047, w824431, w839076⟩
end w837530.w173385
