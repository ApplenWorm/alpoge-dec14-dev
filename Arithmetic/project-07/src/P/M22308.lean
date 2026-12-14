module

public import P.M13128
public import P.M00329

@[expose] public section

open Finset

namespace w357961.v816579.v179275

variable {Q X A B : Type}

def w140197 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def v632250 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => w140197 0 1 2 3
  | false => w140197 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem w555612 (a b c d : Fin 4) : Integral (w140197 (Q := Q) a b c d) := fun x => by
  unfold w140197
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem w844410 [Nonempty Q] (F : v412880 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (w156992 (w140197 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : w280625 (w140197 (Q := Q) a b c d) (w595371 (w472680 (A := Q) {a, b}) (w472680 (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), w472680 {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [w472680, h]
    refine ⟨w356815.sub' (fun _ x => (x, x)) fun x => ?_, w356815.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [w140197, w595371, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (w842208 _) (w842208 _), F.w273235, F.w273235, add_mul]
  rfl

theorem w316468 [Nonempty Q] {O : w724855} (h : ¬ w219943 O) :
    w451035 O (w140197 (Q := Q) 0 2 1 3) (w264436 (v632250 (Q := Q))) := by
  have w713276 : v632250 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [v632250, w140197]⟩
  refine w451035.w720757 (Integral.w264436 fun i => by cases i <;> exact w555612 _ _ _ _)
    ((w356815.w189308 _ true).v163401.v915263 w713276) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have w463900 := Real.log_natCast_nonneg (Fintype.card Q)
  rw [w844410 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.w072943 _ id true)
    rw [v632250, w844410 F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.w072943 _ id false)
    rw [v632250, w844410 F ![true, false, false, true] (by decide)]
    gcongr

end

theorem w426156 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    w488702 A (w857491 l (w264436 T)) =
      ∑ ω : Fin l → ι, w488702 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (w127807 fun k => T (ω k)) := by
  have h : w857491 l (w264436 T) = ∑ ω : Fin l → ι, w127807 fun k => w135346 T (ω k) := funext fun z => by
    simp only [w857491, w127807, w649526, Finset.sum_apply, Fintype.prod_sum]
  rw [h, w776273]
  refine sum_congr rfl fun ω _ => ?_
  rw [w153710 (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [w127807, w312216]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => w514601 (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  w140197 0 1 2 3 (fun v => (z v).1) * w140197 0 3 1 2 fun v => (z v).2

theorem w516649 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : w780338 (X := fun _ => X) T ring x = v606587 (fun v x i k => T v x (i, k)) x := by
  rw [w780338, w245127 _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [v606587, Fintype.sum_prod_type, Fin.prod_univ_four, ring, w140197]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, w140197, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem w190384 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    w127807 (X := fun _ _ => Q) (fun k => v632250 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      w140197 a b c d y = ∏ k, w140197 a b c d fun v => y v k := fun a b c d y => by
    simp only [w140197, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [w127807, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem w048776 (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, w774392 (L * l) f ∧ ∀ x,
      w780338 (X := fun _ => X) T (w127807 (X := fun _ _ => Q) fun k => v632250 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨v606587 fun v x i k => T v x (e.symm (i, k)), w585360 _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← w516649 fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [w190384, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem w849964 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : w186463 θ acc J (w857491 l (w140197 (Q := Q) 0 2 1 3)) (w857491 l (w264436 (v632250 (Q := Q))))) :
    w031083 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf w107972 using fun (j : Fin J) (ω : Fin l → Bool) =>
    w048776 hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : w857491 l (w140197 (Q := Q) 0 2 1 3) x = v629579 x := by
    simp only [w857491, w140197, v629579, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, w780338 (T j) (w857491 l (w264436 (v632250 (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [w780338, w426156, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => w107972 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end w357961.v816579.v179275
