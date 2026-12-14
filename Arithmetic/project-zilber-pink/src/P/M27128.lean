module
public import P.M45933
public import P.M80765
public import P.M47424
public import P.M48425
public import P.M16604
public import P.M41195
public import P.M34240
public import P.M38231
public import P.M41919
public import P.M59972
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w476990
open w357961 w357961.w080701 w903466 w883580.Field

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun o ho => h o ho)

theorem w159028 {A B C : w131897 → Prop} (h : ∀ o, A o → B o ∨ C o) : v780494 A ≤ v780494 B + v780494 C := by
  unfold v780494
  calc w682678.real {o | A o} ≤ w682678.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ w682678.real {o | B o} + w682678.real {o | C o} := measureReal_union_le _ _

def w601492 {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ} {v : ℤ} {w651553 w479881 : w131897 → ZMod (p ^ n)}
    {I₀ : Finset v642603} {L L' : w131897 → ℤ} {η η' : ℝ} (M : w739071 W n v w651553 w479881 I₀ L L' η) (h : η ≤ η') :
    w739071 W n v w651553 w479881 I₀ L L' η' :=
  { M with w305471 := M.w305471.trans h, w040689 := M.w040689.trans h, w273388 := M.w273388.trans h }

theorem w770088 (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem w285226 (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end w883580.Field.v690086.w476990

namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)


theorem w759001 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (w498202 : Y < (P : ℕ))
    (w768970 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.w809109 ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w.w098394 P n (w692662.w099884 P n N') E (T.V β N')) (hτ : w.w617201 S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S) :
    Nonempty (w739071 (w.core P).W' n (T.v276258 P n (false, u)) (E 0) (T.w311448 P n (E 1)) (w.w451229 Y N')
      (T.v080436 β N' (false, u)) (T.v080436 β N' (true, u + T.u P)) (w.w094184 S P n Y N')) := by
  classical
  have w572634 : P ∈ w.w467740 := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have w332728 : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have w722820 : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have w040297 : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ w332728
  haveI : NeZero c₁ := ⟨w040297.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.v072991 β).index_nonempty
  obtain ⟨ρ', w768789, w951392, iN, w952105, w813456⟩ := w185744.w528022 w β w572634 n c₁
  obtain ⟨w925012, w620509⟩ : ∃ f : w131897 → 𝓞 L, f = T.w174256 β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, w788170⟩ : ∃ f : w131897 → 𝓞 L, f = T.w174256 β N' (true, u + T.u P) := ⟨_, rfl⟩
  have w811227 : ∀ (l : Bool × 𝓞 L) (o : w131897),
      T.w174256 β N' l (v973109 (w.w451229 Y N') (w886509 (w.w451229 Y N') o)) = T.w174256 β N' l o := by
    intro l o
    exact (w041822 L).injective (T.w975264 β hY hN l _ o (w465715 _ _))
  obtain ⟨w457948, w424745⟩ : ∃ f : 𝓞 L → w778835 w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = w909024 (w.v072991 β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.v072991 β).repr z j ∧
      (w.v072991 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → w136914 (w.v072991 β) (w457948 z) = z := by
    intro z hz
    refine (w.v072991 β).ext_elem fun j => ?_
    rw [w883580.Field.w577046, w424745]
    simp only [w909024]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨w254209, w184270⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (w952105.symm (w457948 z)).2 := ⟨_, rfl⟩
  have w195095 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.v072991 β).repr z j ∧
      (w.v072991 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → w952105 (w.w293067 P (n + 1) z, w254209 z) = w457948 z := by
    intro z hz
    have h := w813456 (w952105.symm (w457948 z)).1 (w952105.symm (w457948 z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, w184270]
    exact Equiv.apply_symm_apply w952105 (w457948 z)
  obtain ⟨dec, w047104⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => w041822 L (w136914 (w.v072991 β) (w952105 ar)) := ⟨_, rfl⟩
  have w463378 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.v072991 β).repr z j ∧
      (w.v072991 β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.w293067 P (n + 1) z, w254209 z) = w041822 L z := by
    intro z hz
    rw [w047104]
    simp only
    rw [w195095 z hz, hiv z hz]
  have w554030 : Function.Injective dec := by
    intro a b h
    rw [w047104] at h
    exact w952105.injective (w883580.Field.w289593 (w.v072991 β) ((w041822 L).injective h))
  have w142428 : ∀ o, w.w293067 P (n + 1) (Lt o) = w.w293067 P (n + 1) (w925012 o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.w917920 β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [w476990.w770088, w788170, w620509, T.w164992 β hIn hP hn, T.w164992 β hIn hP hn, T.w669466 hIn hP hn]
    ring
  obtain ⟨good, w926297⟩ : ∃ g : w131897 → Prop, g = fun o => ∀ j,
      (0 ≤ (w.v072991 β).repr (w925012 o) j ∧ (w.v072991 β).repr (w925012 o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.v072991 β).repr (Lt o) j ∧ (w.v072991 β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, w121837⟩ : ∃ f : ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.w293067 P (n + 1) (w925012 (v973109 _ x)),
        (((T.w917920 β N' P n (v973109 _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        w254209 (w925012 (v973109 _ x)), w254209 (Lt (v973109 _ x))) := ⟨_, rfl⟩
  obtain ⟨w161820, w779249⟩ : ∃ G : Set ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))),
      G = {x | good (v973109 _ x)} := ⟨_, rfl⟩
  have w542351 : ∀ x ∈ w161820, ∀ j,
      (0 ≤ (w.v072991 β).repr (w925012 (v973109 _ x)) j ∧
        (w.v072991 β).repr (w925012 (v973109 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.v072991 β).repr (Lt (v973109 _ x)) j ∧
        (w.v072991 β).repr (Lt (v973109 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [w779249, Set.mem_setOf_eq, w926297] at hx
    exact hx
  have hφ : Set.InjOn φ w161820 := by
    intro x hx x' hx' h
    have hx1 := w542351 x hx
    have hx2 := w542351 x' hx'
    rw [w121837] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have w116443 : w925012 (v973109 _ x) = w925012 (v973109 _ x') := by
      apply (w041822 L).injective
      rw [← w463378 _ (fun j => (hx1 j).1), ← w463378 _ (fun j => (hx2 j).1), h1, h3]
    have w521716 : Lt (v973109 _ x) = Lt (v973109 _ x') := by
      apply (w041822 L).injective
      rw [← w463378 _ (fun j => (hx1 j).2), ← w463378 _ (fun j => (hx2 j).2), w142428, w142428, h1, h2, h4]
    rw [w620509] at w116443
    rw [w788170] at w521716
    have := w110426.w682983 T β hY hN hP u w116443 w521716
    rwa [w465715, w465715] at this
  obtain ⟨ℓ, w832117⟩ : ∃ f : ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))) → ℤ,
      f = fun x => w041822 L (w925012 (v973109 _ x)) := ⟨_, rfl⟩
  obtain ⟨w336998, w963384⟩ : ∃ f : ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))) → ℤ,
      f = fun x => w041822 L (Lt (v973109 _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ w161820, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [w832117, w121837]
    exact (w463378 _ fun j => (w542351 x hx j).1).symm
  have w534591 : ∀ x ∈ w161820, w336998 x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [w963384, w121837]
    simp only
    rw [← w142428]
    exact (w463378 _ fun j => (w542351 x hx j).2).symm
  have w855572 := w431956.w403796 w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr w952105
      rw [Fintype.card_prod, ZMod.card, w178017.w024311] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, w855572]
    exact w431956.w685366 hd w722820 w498202 hr hcle
  have w983438 := T.w081788 β hIn hP hn hE
  have w943045 : w369767 (v908891 (E 0) (T.w311448 P n (E 1))) := by
    have := w523873 w983438.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have w057929 : ∀ (i : Fin 2) (o : w131897),
      T.w176595 β N' P n i (v973109 (w.w451229 Y N') (w886509 (w.w451229 Y N') o)) = T.w176595 β N' P n i o :=
    fun i o => w977548 (T.w013864 β hY hN i) o
  have w441161 : v780494 (fun o => (E 0 o, T.w311448 P n (E 1) o) ≠
      ((((φ (w886509 (w.w451229 Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.v276258 P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (w886509 (w.w451229 Y N') o)).2.1,
        (φ (w886509 (w.w451229 Y N') o)).2.1)) ≤ 2 * w692662.w099884 P n N' := by
    have h0 := w983438.2 0
    have h1 := w983438.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ v780494 (fun o => E 0 o ≠ w398963 ((P : ℕ) ^ n) (T.w176595 β N' P n 0) o) +
          v780494 (fun o => T.w311448 P n (E 1) o ≠ w398963 ((P : ℕ) ^ n) (T.w176595 β N' P n 1) o) := by
          apply w476990.w159028
          intro o ho
          by_contra w713276
          push_neg at w713276
          apply ho
          rw [w713276.1, w713276.2, w121837]
          simp only [w398963]
          rw [← w057929 0 o, ← w057929 1 o]
          simp only [w178017.w874671.w176595, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [w620509, T.w164992 β hIn hP hn, w476990.w285226]
      _ ≤ w692662.w099884 P n N' + w692662.w099884 P n N' := add_le_add h0 h1
      _ = 2 * w692662.w099884 P n N' := by ring
  have w300820 : v780494 (fun o => w886509 (w.w451229 Y N') o ∉ w161820) ≤
      2 * Fintype.card w.D * (2 * (4 * w.w809109 ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := w986318.w100395 T β hY hN w332728 hQ (t := 4 * w.w809109 ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => w479548.w324365 T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (w476990.w068157 ?_) hb
    intro o ho hg
    apply ho
    rw [w779249, Set.mem_setOf_eq, w926297, w620509, w788170]
    beta_reduce
    rw [w811227, w811227]
    exact hg
  have w242663 : 0 ≤ w692662.w099884 P n N' := by unfold w692662.w099884; positivity
  have w239805 : 4 * w692662.w099884 P n N' + 2 * v780494 (fun o => w886509 (w.w451229 Y N') o ∉ w161820) ≤ w.w617201 S P n Y N' := by
    unfold w178017.w617201
    push_cast at w300820 ⊢
    nlinarith [w300820]
  have hτ' : 4 * w692662.w099884 P n N' + 2 * v780494 (fun o => w886509 (w.w451229 Y N') o ∉ w161820) ≤ 1 := w239805.trans hτ
  obtain ⟨M⟩ := v893965.w532047 (w.core P).W' w943045 φ hφ hcard ℓ w336998 dec w554030 hℓ w534591 (T.v276258 P n (false, u)) w242663 w441161 hτ'
  have hf1 : (fun o => ℓ (w886509 (w.w451229 Y N') o)) = T.v080436 β N' (false, u) := by
    funext o
    rw [w832117, w620509]
    beta_reduce
    rw [w811227]
    rfl
  have hf2 : (fun o => w336998 (w886509 (w.w451229 Y N') o)) = T.v080436 β N' (true, u + T.u P) := by
    funext o
    rw [w963384, w788170]
    beta_reduce
    rw [w811227]
    rfl
  rw [hf1, hf2] at M
  refine ⟨w476990.w601492 M ?_⟩
  have hM1 : 1 ≤ w.w116540 Y N' := by
    unfold w178017.w116540
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold w178017.w094184
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply w431956.w171290 (by have := w814336 (fun o => w886509 (w.w451229 Y N') o ∉ w161820); positivity) w239805
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.w451229 Y N') → Fin (w855532.size (m : v642603))))
    linarith
  · rw [w855572]
    linarith [w431956.w571668 w722820 hM1]

end w178017.w874671

end w883580.Field.v690086
