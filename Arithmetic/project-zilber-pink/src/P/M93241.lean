module
public import P.M00286
public import P.M08896
public import P.M49943
public import P.M44968
public import P.M90789
public import P.M23836
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w797619 (n : ℕ) : w849085 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem w612694 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

theorem w051669 {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → w131897 → ZMod m} (hE : w369767 fun o α => E α o) :
    w369767 fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (w904530 f hf)

theorem w264627 {m : ℕ} [NeZero m] {E : σ → w131897 → ZMod m} (hE : w369767 fun o α => E α o) (α : σ) :
    w369767 (E α) :=
  (w834876.mp hE).1 α

theorem w659106 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    v040221 (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem w798970 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    v040221 (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [w659106 hjn, map_intCast]

theorem w185481 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 fun o α => E α o) : w369767 fun o α => v040221 (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (w904530 f hf)
  have e : (fun o α => v040221 (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact w659106 hjn _
  rw [e]; exact this

theorem w098394.v040221 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    {V : σ → w131897 → ℤ} (h : w098394 t E V) : w098394 t (fun α o => v040221 (P : ℕ) j (E α o)) V := by
  refine ⟨w185481 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine w612694 fun o hA hB => hA ?_
  simp only [w398963] at hB ⊢
  rw [hB]; exact w798970 hjn _

theorem w178017.w813023 (w : w178017) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, w849085 j (a α)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w.v896483 P n a E = w.v896483 P j a (fun α o => v040221 (P : ℕ) j (E α o)) := by
  unfold w178017.v896483
  congr 1
  funext α
  unfold w178017.v439092
  split_ifs with h
  · exact congrArg _ (Cone.w761562 (w.sys P h) (ha α) hjn (w264627 hE α)).2
  · rfl

end w883580
