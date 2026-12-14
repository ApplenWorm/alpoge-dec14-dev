module

public import P.M13128
public import P.M00329

@[expose] public section

open Finset

namespace w357961.v816579.v179275

variable {Q X A B : Type}

def w140197 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def v632250 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => w140197 0 1 2 3
  | false => w140197 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem w555612 (a b c d : Fin 4) : Integral (w140197 (Q := Q) a b c d) := fun x => by
  unfold w140197; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem w844410 [Nonempty Q] (F : v412880 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (w156992 (w140197 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : w280625 (w140197 (Q := Q) a b c d)
      (w595371 (w472680 (A := Q) {a, b}) (w472680 (A := Q) {c, d})) :=
    ⟨w356815.sub' (fun _ x => (x, x)) fun x => by grind [w140197, w595371, w472680],
      w356815.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [w140197, w595371, w472680]⟩
  rw [F.congr hE, F.mul _ _ _ (w842208 _) (w842208 _), F.w273235, F.w273235,
    add_mul]
  rfl

theorem w316468 [Nonempty Q] {O : w724855} (h : ¬ w219943 O) :
    w451035 O (w140197 (Q := Q) 0 2 1 3) (w264436 (v632250 (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : v632250 (Q := Q) true ≠ 0 := fun h => by simpa [v632250, w140197] using congrFun h fun _ => q
  refine w451035.w720757 (Integral.w264436 fun i => by cases i <;> exact w555612 (Q := Q) _ _ _ _)
    ((w356815.w189308 (v632250 (Q := Q)) true).v163401.v915263 hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have w463900 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [w844410 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 w463900).trans
      ((w844410 F ![true, true, false, false] (by decide)).symm.trans_le
        (F.w072943 v632250 id true))
  · exact (mul_le_mul_of_nonneg_right h1 w463900).trans
      ((w844410 F ![true, false, false, true] (by decide)).symm.trans_le
        (F.w072943 v632250 id false))

end

theorem w426156 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    w488702 A (w857491 l (w264436 T)) =
      ∑ ω : Fin l → ι, w488702 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (w127807 fun k => T (ω k)) := by
  have w683248 : w857491 l (w264436 T) =
      ∑ ω : Fin l → ι, w127807 (X := fun _ v => Σ i, W i v) fun k => w135346 T (ω k) := by
    funext z
    simp only [w857491, w127807, w649526, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [w683248, w776273]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [w153710 A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [w127807, w312216]; rfl
  · rw [w127807, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => w514601 (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  w140197 0 1 2 3 (fun v => (z v).1) * w140197 0 3 1 2 fun v => (z v).2

theorem w516649 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    w780338 (X := fun _ => X) T ring x = v606587 (fun v x i k => T v x (i, k)) x := by
  rw [w780338, w245127 _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, w140197, v606587, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, w140197, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem w207523 {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, w140197 a b c d (fun v => z v k) = w140197 (Q := K → Q) a b c d z := by
  simp [w140197, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem w190384 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    w127807 (X := fun _ _ => Q) (fun k => v632250 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [w127807, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← w207523]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, v632250]
  · simp only [Bool.eq_false_iff.2 k.2, v632250]

theorem w048776 (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, w774392 (L * l) f ∧ ∀ x,
      w780338 (X := fun _ => X) T (w127807 (X := fun _ _ => Q) fun k => v632250 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨v606587 fun v x i k => T v x (e.symm (i, k)),
    w585360 _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← w516649 (fun v x w => T v x (e.symm w)) x]
    simp only [w780338, w488702]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, w190384] <;> rfl

theorem w849964 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : w186463 θ acc J (w857491 l (w140197 (Q := Q) 0 2 1 3)) (w857491 l (w264436 (v632250 (Q := Q))))) :
    w031083 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    w048776 (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((w857491 l (w140197 (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (v629579 x : ℝ) := by
    rw [w857491, w207523]
    simp only [w140197, v629579]; split_ifs <;> simp_all
  have hT : ∀ j, w780338 (A j) (w857491 l (w264436 (v632250 (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [w780338, w426156, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end w357961.v816579.v179275
