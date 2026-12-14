import P.M17472
import P.M82571
import P.M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436.w946992
open w581521 Matrix w581521.LT w581521.LT.A w581521.L Complex Submodule w581521.w933418.w959494 w581521.w243304.w830886
variable {F G : Sc} {R : ℕ} {D : w063846} {c : w295602 D.n ℝ} {𝔱 U : w508236 D.n}

theorem w102254 (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.w481399 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, w063846.w481399]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [w605519, neg_eq_zero]

theorem v556037 : v083616 (0 : w295602 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem w342685 (x y : w295602 D.n ℚ) : v083616 (x + y) = v083616 x + v083616 y := funext fun _ => Rat.cast_add _ _
theorem v680860 (t : ℚ) (x : w295602 D.n ℚ) : v083616 (t • x) = (t : ℂ) • v083616 x := funext fun _ => Rat.cast_mul _ _
theorem w375442 (h : w496833 R U) : v015092 U ≤ span ℂ {x ∈ v015092 U | w734571 R x} := w121806.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨w783293.2 p.1, fun i => w174985 (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [v556037]; exact zero_mem _
  | add x y _ _ p q => rw [w342685]; exact add_mem p q
  | smul t x _ p => rw [v680860]; exact smul_mem _ _ p

theorem w026055 {V : w508236 D.n} (h : U ≤ V) : v015092 U ≤ v015092 V := w121806.2 fun _ m => w783293.2 (h m)

theorem v532100 (r : w766331 F) (sl : w812906 R D.L) (b : w933418.w524132 D c 𝔱) (w833695 : w496833 R 𝔱) {x : w295602 D.n ℂ} (n : x ∉ v015092 𝔱)
    (e : ∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ w734571 (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (v083616 t)) x ⊤ sl b.1 (w102254 b.2.1) w833695 n fun t m =>
    ⟨hl _ (w783293.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem w926195 (g : w961495 F G) (r : w766331 F) (w833695 : w744042 F) (b : w545581 R D c 𝔱) :
    (∀ U, w933418.w014786 c 𝔱 U → w496833 (G R) U) ∧ {U | w933418.w014786 c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : w812906 R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := w821038 h a
  have y := w021289.2 h.2.2
  have w794211 : ∀ U, w933418.w014786 c 𝔱 U → ∀ y ∈ v015092 U, ∀ j, β.repr y j ≠ 0 → β j ∉ v015092 𝔱 → β j ∈ v015092 U := fun U u y m j d n =>
    v918387 β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => w267521
      (fun r r' w w' => w721392 (L := D.L) r w ▸ w783293.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : w508236 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : w508236 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have w592866 := u.1.1.2.1
    have w654060 := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ v015092 𝔱 → x ∈ v015092 U → B D.L t x ∈ v015092 V :=
      w267521 fun r r' w w' => w721392 (L := D.L) r w ▸ w783293.2 (v0 r r' w w')
    have w022064 : ∀ y ∈ v015092 U, ∀ j, β.repr y j ≠ 0 → β j ∉ v015092 𝔱 → β j ∈ v015092 V := fun y m j d n => by
      by_contra z
      refine n (w871585 a fun t p => ?_)
      have k := v2 (w783293.2 p) (w794211 U u y m j d n)
      have k' := e ⟨_, w783293.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : w496833 (F (F R)) V := (w833695 D _ V V (sl.mono (w389279 g.1 R))).1 (w121806.2 (v1
      { carrier := {x | v083616 x ∈ span ℂ {x ∈ v015092 V | w734571 (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, v556037]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, w342685]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, v680860]; exact smul_mem _ _ p }
      fun t p x q => show v083616 (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ v015092 V | w734571 (F R) x} from v049065 β fun j d => by
        have n : β j ∉ v015092 𝔱 := fun z => d (by
          rw [w721392, co β (e ⟨_, w783293.2 p⟩), (smul_eq_zero.1 ((e ⟨_, w783293.2 p⟩ j).symm.trans
            (w261691 a (w783293.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, w450000, w456038⟩ := v532100 r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ w450000).1 (subset_span ⟨smul_mem _ _ (w022064 _ (w783293.2 (u.2.1 t p x q)) j d n), w456038⟩)))
    have s2 := ((w833695 D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.w107538 V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact w592866 x (w654060 p) x' (w654060 q))
    have w674330 : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.w107538 V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((w783293 (U := V ⊔ 𝔱)).1 (v049065 β fun j d => (em (β j ∈ v015092 𝔱)).elim
        (w026055 le_sup_right ·) fun n => w026055 le_sup_left (w022064 _ (w783293.2 p) j d n)))
      rw [w512220, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (w654060 q)))
    have w399631 : U ≤ V ⊔ D.w107538 V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.w107538 V).comap (ad D.L ℚ x).mulVecLin)
      (w674330 x (sup_le w654060 du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.w107538 V
        rw [v511422, w605519 v]
        exact add_mem (w674330 _ (w592866 x (sup_le w654060 du p) v (w654060 q)) w q') (neg_mem (w674330 _ (w592866 x (sup_le w654060 du p) w (w654060 q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← w769347 h.1 p.2, ← w021289, w442634]
        exact w026055 le_sup_left (v2 y (w021289.2 (w922871 u.1.1.2.2 w p.1)))
    exact w399631.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨w654060 p.1, p.2.mono (g.v858917 R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.v858917 R 3)⟩)))
  · have k : ∀ U U', w933418.w014786 c 𝔱 U → w933418.w014786 c 𝔱 U' → {j | β j ∈ v015092 U} = {j | β j ∈ v015092 U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← w769347 h.1 b.2, ← w021289, w442634]
        refine mem_comap.1 (v049065 β fun j d => mem_comap.2 ((em (β j ∈ v015092 𝔱)).elim (fun z => w261691 a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (w794211 U u _ (w021289.2 (w922871 u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ v015092 U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((w060607.v049081 (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((w578259 (k := 1) g.1 sl.1).trans (g.v858917 R 1)))

theorem w511188 (g : w961495 F G) (r : w766331 F) (w833695 : w744042 F) : w435048 G := by
  refine ⟨fun D c 𝔱 R b => ⟨(w926195 g r w833695 b).1, ENat.toNat_le_of_le_coe (w926195 g r w833695 b).2, ?_⟩,
    fun D c 𝔱 R b => (w926195 g r w833695 b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := w072722 D c 𝔱 b
  obtain ⟨f, f1, f2, w207706⟩ := exists_fun_fin_finrank_span_eq ℂ {z : w295602 D.n ℂ | w734571 (G R) z ∧
    (∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : w427199 D.n ℂ, w954675 D.L g → (∀ h ∈ v015092 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : w295602 D.n ℂ | _} = H at f f1 f2 w207706
  have t : ⊤ ≤ span ℂ H := fun y _ => v049065 β fun j _ => (em (β j ∈ v015092 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.v858917 R 0), fun t m => ⟨0, (w261691 b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (w375442 st z)) fun z => by
    obtain ⟨k, w450000, w456038⟩ := v532100 r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ w450000).1 (subset_span (hG.le ⟨w456038.mono (g.v858917 R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk w207706 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end w399838.w424436.w946992
