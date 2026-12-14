import P.M72383
import P.M36061
import P.M58252
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
open w299695 (E w524132 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def w484432 (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem w378386.w033404 [Fintype n] {A : Matrix n n ℚ} (h : w378386 X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem w300769 [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : w591806 U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, w378386 X x → w341306 Y (β x)) : w273579 (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | w378386 X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem w882531 {Y : ℕ} {t : v460876 g ℚ} (h : w378386 Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    w273579 𝔷.toSubmodule (Fintype.card (w613553 g) * (1 * Y) + Fintype.card (w613553 g) * (Y * 1)) :=
  ⟨Set.range fun p : w613553 g × w613553 g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact w534772.2 fun a b => w534772.1 (((w980423 a b).mul h).v121055 (h.mul (w980423 a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem w657725 (m1 : w819929) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, w155687 A) (hw : v599993 g r ∈ 𝔮) {X : ℕ}
    (h : w591806 𝔮.toSubmodule X) : w591806 (v918797 𝔮).toSubmodule X ∧ w591806 (v527400 𝔮) X ∧ w591806 (v638756 𝔮) X := by
  have e0 : ∀ c a v S, w484432 (fun i => w694113 g r (.inl i)) (fun i => w694113 g r (.inl i)) (v602622 c a v S) = a :=
    fun c a v S => by ext i j; change v602622 c a v S (w694113 g r _) (w694113 g r _) = _; rw [v602622, w001122]; rfl
  have e1 : ∀ c a v S, w484432 (fun i => w694113 g r (.inl i)) (fun i => w694113 g r (.inr (.inr i))) (v602622 c a v S) = v :=
    fun c a v S => by ext i j; change v602622 c a v S (w694113 g r _) (w694113 g r _) = _; rw [v602622, w001122]; rfl
  have e2 : ∀ c a v S, w484432 (fun i => w694113 g r (.inr (.inl i))) (fun i => w694113 g r (.inr (.inr i))) (v602622 c a v S) = S :=
    fun c a v S => by ext i j; change v602622 c a v S (w694113 g r _) (w694113 g r _) = _; rw [v602622, w001122]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ v918797 𝔮, ∃ v ∈ v527400 𝔮, ∃ S ∈ v638756 𝔮, A = v602622 c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (w294847 m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := w582376 m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (w058410 m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change w906864 ℚ m1 (0, a, 0, 0) = w906864 ℚ m1 (c, a, 0, 0) - c • w906864 ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((w058410 m1 hp).1 ha)
    refine ⟨?_, w378386.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((w993607 m1).1 ha)
    refine ⟨?_, w378386.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((w746400 m1).1 ha)
    refine ⟨?_, w378386.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def w186492 (𝔫 : Lie g) (t : v460876 g ℚ) : Prop := ∀ τ, w810138.w496948 𝔫 τ → ∃ τ' ∈ w810138.v460018 𝔫 τ, w040329 τ' * toR t = toR t * w040329 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → w040329 τ' * toR A = toR A * w040329 τ'
theorem w348780 (w924829 : w311857) (t1 : w645496.v999912) (g R : ℕ) (d1 : Fintype.card (w613553 g) ≤ R) (d2 : Fintype.card (w613553 g × w613553 g) ≤ R) :
    ∃ f, v921748 18 R f ∧ ∀ (𝔫 : Lie g) X, w591806 𝔫.toSubmodule X → ∃ t ∈ 𝔫, w378386 (f X) t ∧ w186492 𝔫 t := by
  have k := w697355 R (w613553 g × w613553 g)
  have n := v921748.const R (Fintype.card (w613553 g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((v921748.const R 1).mul (v921748.v011996 R))))).add
    (v921748.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (v460876 g ℚ) := (LinearMap.mul ℚ (v460876 g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := w191347 (w300769 h β fun x hx => w534772.2 fun i j => ((w980423 i j).mul hx).w033404)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize w091031 (w613553 g × w613553 g) (Fintype.card (w613553 g) * _) = Y at s1 ⊢
  have s2 : w591806 (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, w378386.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      w863697.mono (Nat.le_add_left 1 Y)⟩))
  have w624511 := w191347 ((w540013 h).v467638 (w540013 s2))
  generalize w091031 (w613553 g × w613553 g) (w091031 (w613553 g × w613553 g) X + _) = Z at w624511 ⊢
  have w403562 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := w794504 ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), w378386 Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, w838305⟩, ⟨B, b, rfl⟩, w862646⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 w838305
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact w862646 (by rwa [← e, zero_smul, add_zero]))
    have e1 : v886128 ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [v886128, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, w403562, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have w911673 : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → w040329 τ' * toR A = toR A * w040329 τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, w911673 _ x1 rfl, w911673⟩
  · refine ⟨0, zero_mem _, w416803, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (w924829 g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : v886128 t ∈ W := (w624511.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [w403562, neg_sub, sub_add_cancel]⟩⟩
    have z : v886128 (0 : v460876 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', w911673, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • v886128 (J (Fin g) ℤ)) (v886128 t) ▸ W.add_mem h4 h5))
    have w376869 : ∀ A ∈ 𝔫, A * 0 = 0 * A → w040329 τ' * toR A = toR A * w040329 τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', w911673, w376869 _ (zero_mem _) rfl, w376869⟩
theorem w343002 (l1 : v804937) (w285968 : w129794) (m1 : w819929) (w894543 : w907858) (w743280 : w008834) (w605206 : w537219) (w475316 : w149117) {𝔮 𝔟 : Lie (g + r)}
    {T : w300491 (g + r)} (hA : w668408 𝔮 T) (hw : v599993 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : v460876 g ℚ} (ht : w186492 (v918797 𝔟) t) (L : Sub r) (hL : L = v638756 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      w279396 (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L ∧
      v811615 𝔮 𝔟 (mk true (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L) (L ⊓ v638756 𝔟) := by
  have w837989 := hA.2.1
  have pb : ∀ A ∈ 𝔟, w155687 A := fun A h => w837989 A (h1 h)
  obtain ⟨w150603, -, eq, -⟩ := (w605206 g r T hA.1).2.2.1 𝔮 w837989 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, w668408 𝔮 T → w496948 𝔟 T := fun T h =>
    (((w743280 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((w743280 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, w668408 𝔮 T → (w810138.w496948 (v918797 𝔟) (v918804 T) ∧ ∀ b ∈ v527400 𝔟, w040329 (v918804 T) * w343542 b ∈ w821985 ℝ (v527400 𝔟)) ∧ _ := fun T h =>
    have a := (w605206 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((w605206 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := w507046 l1 hA.1.2 (gb T hA).1.2
  have w692547 : v918797 𝔟 ≤ v918797 𝔮 := fun _ h => (w058410 m1 w837989).2 (h1 ((w058410 m1 pb).1 h))
  have w389279 : v527400 𝔟 ≤ v527400 𝔮 := fun _ h => (w993607 m1).2 (h1 ((w993607 m1).1 h))
  have w872992 : v638756 𝔟 ≤ v638756 𝔮 := fun _ h => (w746400 m1).2 (h1 ((w746400 m1).1 h))
  have L2 := hL.le
  have w556393 : v638756 𝔮 ≤ L ⊔ v638756 𝔟 := hL.ge.trans le_sup_left
  have w129794 := fun x hx y hy => hL.ge (w150603.2.2.2 x hx y hy)
  obtain ⟨𝔷, w617143, w020316⟩ := (w285968 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at w617143 w020316
  have tr : w279396 (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L := ⟨fun a h => w150603.1 a h.1, fun S h => w150603.2.1 S (L2 h),
    fun a ha v w573381 => ⟨w150603.2.2.1 a ha.1 v w573381.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((w058410 m1 w837989).1 ha.1)) _ ((w993607 m1).1 hx)
      rw [w474558 _ _ _ _ _ _ m1 (w150603.1 a ha.1) w770359] at h4
      have h5 := (w582376 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (w963437 (w150603.1 a ha.1) x v).trans (neg_eq_zero.2 (w573381.2 _ h5))⟩, fun x hx y hy => w129794 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, w573381, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ w150603).1 A).2 ⟨c, hc, a, ha.1, v, w573381.1, S, L2 hS, e⟩)
  have hw' := w342153 m1 tr true
  have w437290 := fun T h => ((w605206 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, w617143, tr, ?_⟩
  generalize mk true (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L = w271382 at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(w746400 m1).1 (e2.ge hS.1), (w746400 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((w605206 g r T h.1).2.1 _ _ _ w150603).1.1 (eq ▸ h :)
  obtain ⟨τ', w747348, w583709, w462446⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (w407574 ℝ (A := v527400 𝔟) (B := v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ w389279, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, w410163⟩ := Submodule.mem_sup.1 (w407574 ℂ w556393 a2)
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 g r).2.1 τ' w747348.1 v' s' (w173464 ℂ tr.2.1 _ hs')
  have d1 : w668408 w271382 (v749107 τ' v' s') := w437290 _ c1 (by
    rw [c2, w915672, w905775]
    refine ⟨⟨w747348.1, tr.1, ?_⟩, hv', hs'⟩
    have := (w285968 g).1 {v918797 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (w040329 τ') (w040329 (v918804 T)) ▸ (w398963 (v918797 𝔮)).add_mem (w414560 ℝ (A := (v918797 𝔟).toSubmodule) w692547 w747348.2)
      a0.2.2, (w020316 _).2 w583709⟩)
  have d2 : v749107 τ' v' s' ∈ v460018 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ w747348, ?_, ?_⟩
    · rw [w915672, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [w905775, ← w410163, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((w475316 g r _ _ (((w743280 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((w475316 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have w485701 := (((w605206 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(w271382.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : v527400 (w271382 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v w573381 => cp.disjoint.le_bot
    ⟨(w993607 m1).2 ((w993607 m1).1 w573381).2, (e1.le ((w993607 m1).2 ((w993607 m1).1 w573381).1)).2⟩
  have f2 : v638756 (w271382 ⊓ 𝔟) = L ⊓ v638756 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, w746400 m1, w746400 m1, w746400 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, w076223 l1 w747348.1 fun A hA => by
    have := (w058410 m1 d3.2.1).1 hA
    exact w462446 A ((w058410 m1 pb).2 this.2) ((w617143 A).1 (e0.le ((w058410 m1 d1.2.1).2 this.1)).2)] at w485701
  exact ⟨_, d2, d1, by omega⟩
theorem w814389 (w079641 : v972529) (w258653 : w781981) (w399601 : w573018) {α : v460876 (g + r) ℚ} (w837989 : v879467 α) {𝔮 𝔟 𝔨 w735951 w179003 w132848 : Lie (g + r)}
    {𝔲 : Sub r} (w729349 : w773707 α 𝔮 w735951) (w246440 : w773707 α 𝔟 w179003) (w292559 : w773707 α 𝔨 w132848) (s : v811615 w735951 w179003 w132848 𝔲) : v811615 𝔮 𝔟 𝔨 𝔲 := by
  have hu := w315547 w837989
  obtain ⟨pq', w144888, -, w911673⟩ := w399601 g r _ w837989
  obtain ⟨⟨w450000, w456038, w475049, w303567⟩, w824431⟩ := s
  have ci : w773707 α (𝔨 ⊓ 𝔟) (w132848 ⊓ w179003) := fun A => and_congr (w292559 A) (w246440 A)
  refine ⟨⟨(w907795 hu w246440 w729349).2 w450000, (w907795 hu w729349 (w278286 hu w246440)).2 w456038, (w907795 hu w292559 w729349).2 w475049, (w907795 hu (w144888 𝔲) ci).2 w303567⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := w824431 _ (((w911673 _ _ w729349).2.2 T h.1).2.1 h)
  rw [← ((w911673 _ _ w246440).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have w560602 := (((w399601 g r _ pq').2.2.2 _ _ (w066414 hu w292559)).2.2 _ a2.1).2.1 a2
  have w531508 := w891188 w079641 w258653 w399601 pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at w531508
  exact ⟨T', a1, w531508 ▸ w560602, ((w911673 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem w896067 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (t1 : w645496.v999912) (m1 : w819929) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (w475316 : w149117) (w293067 : w580425.w299075) (w656176 : w056784.w638137) (mu : w056784.w494990) :
    w056784.w157560 := by
  intro g M lv r R₀ w785716 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := w785716.w641148 lv
  obtain ⟨c, c1, c0, c2⟩ := w293067 g R₀ hB hg
  obtain ⟨e, w681963, he⟩ := w668472 l1 w079641 w924829 s1 w624511 m1 w066881 w894543 w258653 w743280 w399601 w605206 g r c0 _ (hB.E 1) (w299695.w718892 1 hg) (w299695.w718892 1 hr) c1
    (E 10 R₀) (w299695.w579519 9 1 R₀).le
  have hd : w688233 g r (E 10 R₀) := w141596 hB hg hr (w299695.w848451 (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (w299695.w718892 10 hr)
  have w034423 : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.v570375 (w299695.w633640 10 R₀)).add Le.v952775).pow w681963
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := w299695.v791119 hB
  generalize E 10 R₀ = R at hd d0 w034423 fin
  obtain ⟨d1, d2, d3, w485701, w531433, w644158⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (w743280 g r).2.1
  obtain ⟨f, pf, hf⟩ := w167007 m1 w066881 g r R d1
  obtain ⟨fn, w153357, hn⟩ := w902565 (w613553 (g + r)) R w531433 w644158
  obtain ⟨w379032, pi, hi⟩ := w729243 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨w001209, w044465, hz⟩ := w348780 w924829 t1 g R d1 d2
  have n := v921748.const R (Fintype.card (w613553 g))
  have o := v921748.const R 1
  have w260135 := pi.comp (w153357.comp pf)
  have w645496 := (w697355 R (w613553 g × w613553 g)).comp (((w697355 R (w613553 g × w613553 g)).comp w260135).add
    ((n.mul (o.mul w044465)).add (n.mul (w044465.mul o))))
  have w239012 := (w697355 R (w613553 g × Fin r)).comp (((w697355 R (w613553 g × Fin r)).comp w260135).add
    ((v921748.const R (Fintype.card (Fin r))).mul (n.mul ((v921748.v011996 R).mul (n.mul (o.mul o))))))
  have w397505 := fin ((v921748.mono (j := 57) (pf.comp ((((v921748.v011996 R).add w260135).add w645496).add w239012))).val w034423).mono
  replace w034423 := fin w034423.mono
  obtain ⟨γ, hγ, hT⟩ := (w894543 g r).2.2.2.2.2.2 c c2 T hN.1
  have w015134 := ((w066881 g r).2.2.1 γ hγ).1
  obtain ⟨w139789, cn⟩ := w922011 (w315547 w015134) 𝔫
  have w393090 := (w399601 g r _ w015134).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, w087246, hs, w573381, hs', w391106, hw, -, s0, s1, s2⟩ := he w139789 _ R₀ hT
    (by rw [(w079641 _).1]; exact (w393090.2.2 T hN.1).1 hN) (w393090.1 γ rfl _ hS)
  have w136914 : w378386 ((R₀ + 2) ^ e) (w973183 ℚ v) := ⟨v, by exact_mod_cast w573381, rfl⟩
  have is : w378386 ((R₀ + 2) ^ e) (w973183 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at w397505
  generalize (R₀ + 2) ^ e = X at w087246 s0 s1 s2 w136914 is w034423 w397505
  obtain ⟨α, pa, w391106, key⟩ : ∃ α, v879467 α ∧ w773707 α 𝔨 w139789 ∧ ∀ ε 𝔥 B L (w431854 : Lie (g + r)) Y, w279396 𝔥 B L → X ≤ Y →
      w773707 α (mk ε 𝔥 B L) w431854 → w591806 𝔥.toSubmodule Y → w591806 B Y → w591806 L Y → w591806 w431854.toSubmodule (f Y) :=
    ⟨_, w679962 w066881 (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), w391106, fun ε 𝔥 B L w431854 Y t w223984 =>
      hf ε 𝔥 B L w431854 q Y _ _ t q0 (w087246.trans w223984) (w136914.mono w223984) (is.mono w223984) (hs.map _)⟩
  have w026888 := w315547 pa
  have pa' := (w399601 g r _ pa).1
  have pb : v879467 (α⁻¹ * v886128 γ.1) := ⟨mul_mem pa'.1 w015134.1, fun j => by rw [← mulVec_mulVec, w015134.2, pa'.2]⟩
  have w292559 := w086033 cn (w066414 w026888 w391106)
  have hu := w315547 pb
  obtain ⟨pb', w550517, -, w911673⟩ := w399601 g r _ pb
  have n1 := ((w911673 _ _ w292559).2.2 T hN.1).1 hN
  have w531508 := w891188 w079641 w258653 w399601 pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at w531508
  have back := fun 𝔩 w431854 (c : w773707 (α⁻¹ * v886128 γ.1) 𝔩 w431854) => ((w399601 g r _ pb').2.2.2 _ _ (w066414 hu c)).2.2 _ n1.1
  rw [w531508] at back
  generalize w913766 (α⁻¹ * v886128 γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := w605206 g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨w570428, w247127, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have w821038 := w342153 m1 u1 false
  have w187560 := ((a3 _ w570428.2.1 w821038).2.2.2 w570428).2.1
  rw [e0, e1, e2, ← w247127] at w187560
  have w582664 := hf false _ _ _ (mk false (v918797 𝔨) (v527400 𝔨) (v638756 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le w087246) w416803 w416803 isSymm_zero (by
    rw [smul_zero, smul_zero, ((w066881 g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → w279396 𝔥 B L → w773707 (α⁻¹ * v886128 γ.1) 𝔩 (mk ε 𝔥 B L) →
      w591806 𝔥.toSubmodule Y → w591806 B Y → w591806 L Y → ∃ w431854, w773707 (v886128 γ.1) 𝔩 w431854 ∧ w591806 w431854.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y w223984 y2 t c a b d => by
      obtain ⟨w431854, c'⟩ := w922011 w026888 (mk ε 𝔥 B L)
      have := w086033 c c'
      rw [mul_nonsing_inv_cancel_left _ _ w026888] at this
      exact ⟨w431854, this, w799569 (key ε _ _ _ w431854 Y t w223984 c' a b d) (w299695.up y2)⟩
  obtain ⟨𝔟, w246440⟩ := w648601 hu (mk false (v918797 𝔨) (v527400 𝔨) (v638756 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) w397505 u1 w246440 (w799569 s0 (by omega)) (w799569 s1 (by omega)) (w799569 s2 (by omega))
  have ub : v482476 g 𝔲 ≤ 𝔟 := (w907795 hu (w550517 𝔲) w246440).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (w746400 m1).2 ((w907795 hu (w550517 𝔲) w292559).1 hu' hA), rfl⟩
  have w419095 := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 w419095
  generalize mk false (v918797 𝔨) (v527400 𝔨) (v638756 𝔨) = w775676 at w570428 w821038 w187560 w582664 w246440 s0 s1 s2 w419095
  have am := (w743280 g r).2.2 _ n1.1
  have w837989 : ∀ A ∈ w775676.normalizer ⊓ 𝔭, w155687 A := fun A h => (hp1 A).1 h.2
  have w564880 : w668408 (w775676.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, w837989, w819045 (le_inf ((am.2.2.2.1 _ w570428.2.1).1 w570428)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have w619114 : v599993 g r ∈ w775676.normalizer ⊓ 𝔭 := ⟨w821038, (hp1 _).2 ((w294847 m1).2 ⟨1, 0, 0, 0, w770359, isSymm_zero, rfl⟩)⟩
  have lb : w775676 ≤ w775676.normalizer ⊓ 𝔭 := le_inf w775676.le_normalizer fun A h => (hp1 A).2 (w570428.2.1 A h)
  have lq : w775676.normalizer ⊓ 𝔭 ≤ w775676.normalizer := inf_le_left
  obtain ⟨w575353, r1, r2⟩ := w657725 m1 w837989 w619114 (hi _ _ (hn _ _ w582664))
  generalize w775676.normalizer ⊓ 𝔭 = w841184 at w837989 w564880 w619114 lb lq w575353 r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, w617143, tr, sl⟩ := w343002 l1 w285968 m1 w894543 w743280 w605206 w475316 w564880 w619114 lb lq ht _ rfl
  rw [show v638756 w841184 ⊓ v638756 w775676 = v638756 w775676 from inf_eq_right.2 fun _ h => (w746400 m1).2 (lb ((w746400 m1).1 h))] at sl
  obtain ⟨w150603, -, eq, -⟩ := a3 w841184 w837989 (w841184.le_normalizer w619114)
  obtain ⟨𝔮, w729349⟩ := w648601 hu w841184
  obtain ⟨w271382, w300016⟩ := w648601 hu (mk true (v918797 w841184 ⊓ 𝔷) (v527400 w841184 ⊓ (v407895 g r ℚ).orthogonal (v527400 w775676)) (v638756 w841184))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (w656176 g M lv).good r _ _ (hB.E 11) (w299695.w718892 11 hg) (w299695.w718892 11 hr) (w299695.w718892 11 hM) w419095
    (w799569 s2 w034423)
  rw [w299695.w579519] at D1 D2
  refine ⟨𝔮, 𝔟, w271382, _, D, γ, (back _ _ w729349).2.1 w564880, ub, by rw [← (back _ _ w246440).2.2.1, w187560, (back _ _ w292559).2.2.1],
    w814389 w079641 w258653 w399601 pb w729349 w246440 w300016 sl, ⟨⟨w299695.w718892 20 w785716.1, w299695.w718892 20 w785716.2⟩, w299695.up D1, fun i => w299695.up (D2 i),
      w799569 s2 (w299695.up w034423)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) w397505 w150603 (eq w619114 ▸ w729349 :) (w799569 w575353 (by omega)) (w799569 r1 (by omega))
      (w799569 r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) w397505 tr w300016 (w799569 (w191347 ((w540013 w575353).v467638 (w882531 it w617143)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (w799569 (w191347 ((w540013 r1).v467638 (w300769 s1 (v407895 g r ℚ) fun x hx => w534772.2 fun i j =>
        (hx.v159054.mul (w863697.mul (w980423 i j))).w033404))) (Nat.le_add_left _ _)) (w799569 r2 (by omega))
end w228282.w556393
