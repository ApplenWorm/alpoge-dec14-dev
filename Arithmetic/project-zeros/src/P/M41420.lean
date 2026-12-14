module

public import P.M26065
public import P.M86618
public import P.M52190
public import P.M95471

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w206622

open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527
open w357961.w080701.w063112

theorem w567666 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : w786356 (0 : R) Z = Z := by
  funext i
  simp only [w786356, w846005, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem w635798 {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (w070888 : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def w497537 (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => v795985.v121055 r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [v795985.v121055, Pi.add_apply]
    split_ifs <;> ring)

theorem w040893 {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (w062960 : m + k = r) (hrp : r < p) :
    Function.Surjective (w497537 r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [w497537, AddMonoidHom.mk'_apply, v795985.v121055]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (w635798 (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem w749960 {w : w883580.w178017} {n r m k : ℕ} (w062960 : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (w518737 : r < (P : ℕ)) {a : w228079 m} (ha : w192414 n a)
    {y : (w131897 → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : w838105 δ (w883580.Cone.v896483 (w.sys P h7) n a) y) :
    w838105 δ (w142633 (w := w) n (v795985.w687120 r k a) P) fun E => y fun o i => v795985.v121055 r k m (fun l => E o ((), l)) i := by
  unfold w838105 at h ⊢
  intro E E' w711157
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := w250976.1 w711157
  let w352859 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have w944985 : Function.Surjective w352859 := fun x => ⟨(x, 0), by simp [w352859]⟩
  have hsum : w369767 (fun ω => E ω + E' ω) := w369767.comp w711157 (w904530 w352859 w944985)
  let w094317 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), w369767 F →
      w142633 (w := w) n (v795985.w687120 r k a) P F =
        w883580.Cone.v896483 (w.sys P h7) n a (fun o => v795985.v121055 r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : w369767 (fun o (i : Fin (r + 1)) => F o ((), i)) := w523873 hF w094317
    have ht := v795985.w948562 (w.sys P h7) w518737 w062960 ha hF' 0
    simp only [w085783, Int.cast_zero, w567666] at ht
    rw [w142633, dif_pos h7]
    exact ht
  have e1 : w142633 (w := w) n (v795985.w687120 r k a) P (fun ω => E ω + E' ω) =
      w883580.Cone.v896483 (w.sys P h7) n a (fun o => v795985.v121055 r k m (fun l => E o ((), l)) +
        v795985.v121055 r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (w497537 r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have w286148 : w369767 (v908891 (fun o => v795985.v121055 r k m (fun l => E o ((), l)))
      (fun o => v795985.v121055 r k m (fun l => E' o ((), l)))) := by
    have hs := w040893 hP n w062960 w518737
    have := w369767.comp w711157 (w904530 ((w497537 r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (w497537 r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ w286148

end w920300.v359527.w206622
