import P.M36082
import P.M12290
import P.M66671

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height

namespace w439130.w733592.w254250

open w439130.w733592.w726078

section w342707

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem w390056 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : v294081 K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← v854966 z (neg_mem ha) ha, neg_add_cancel, w390056]

def w634539 (π : v294081 F E) (s : v294081 K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [v939105 s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [v511997]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [v854966 s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [w390056]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : v294081 F E) (s : v294081 K F) : v294081 K E where
  A := w634539 π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, v511997]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [v939105 s a.2.1 b.2.1, v939105 π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, w390056]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [v854966 s a.2.1 b.2.1, v854966 π a.2.2 b.2.2] }


theorem w259851 (z : v294081 K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [v294081.val, ha]

theorem w737220 (z : v294081 K F) (n : ℤ) : z.val (n : K) = n := by
  rw [w557432 z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem w585182 {π : v294081 F E} {s : v294081 K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem w939580 (π : v294081 F E) (s : v294081 K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [w557432 (comp π s) (w585182.2 ⟨ha, hb⟩)]
      rfl
    · rw [w259851 (comp π s) (fun h => hb (w585182.1 h).2), w259851 π hb]
  · rw [w259851 (comp π s) (fun h => ha (w585182.1 h).1), w259851 s ha, w390056]

theorem w155984 {π : v294081 F E} (hπ : w399005 π) {s : v294081 K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (w585182.2 ⟨ha, h⟩)
  · right
    have w573381 : s.val a⁻¹ = (s.val a)⁻¹ := v122144 s ha ha'
    exact ⟨w585182.2 ⟨ha', w573381 ▸ h1⟩, by rw [w939580, w573381, h2]⟩

theorem w746864 [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : v294081 F E}
    (hπ : w399005 π) {s : v294081 K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ v621831 s hk (q : k)
  refine w585182.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := w737220 π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem w613453 {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : v294081 K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, w107972⟩ := w597597 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [w107972]
  conv_lhs => rw [hy]
  exact w965082.w306198 hQ _ _

end w342707

end w439130.w733592.w254250
