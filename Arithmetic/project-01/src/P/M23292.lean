import Mathlib

set_option autoImplicit false
noncomputable section
namespace w419881.w933832
open Function

theorem w042049 : Primrec₂ fun (_ n : ℕ) => n + 1 + n / 2 :=
  Primrec.nat_add.comp (Primrec.succ.comp .snd) (Primrec.nat_div.comp .snd (.const 2))
theorem v180813 {g : ℕ → ℕ} (hg : Primrec g) : Primrec₂ fun (k m : ℕ) => if m = 1 then 2 * g k else m + 1 :=
  Primrec.ite (Primrec.eq.comp .snd (.const 1)) (Primrec.nat_mul.comp (.const 2) (hg.comp .fst)) (Primrec.succ.comp .snd)
theorem v056575 : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp .unpair
theorem w780697 : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp .unpair
theorem w353116 : Primrec fun k : ℕ => k.unpair.1.pair (k.unpair.2 / 2) := Primrec₂.natPair.comp v056575 (Primrec.nat_div.comp w780697 (.const 2))
theorem pp : Primrec fun k : ℕ => k.unpair.1.pair (k.unpair.2 - 1) := Primrec₂.natPair.comp v056575 (Primrec.nat_sub.comp w780697 (.const 1))
theorem w855738 : PrimrecPred fun k : ℕ => k.unpair.2 % 2 = 0 := Primrec.eq.comp (Primrec.nat_mod.comp w780697 (.const 2)) (.const 0)
theorem w044465 : PrimrecPred fun k : ℕ => k.unpair.2 = 0 := Primrec.eq.comp w780697 (.const 0)
theorem w048709 {S T : Type} (f : S → ℕ) (g : T → ℕ) (i : S) : Encodable.encode ((Sum.inl i : S ⊕ T).map f g) = 2 * f i := rfl
theorem w321467 {S T : Type} (f : S → ℕ) (g : T → ℕ) (i : T) : Encodable.encode ((Sum.inr i : S ⊕ T).map f g) = 2 * g i + 1 := rfl
theorem w062060 {S : Type} (f : S → ℕ) (i : S) : Encodable.encode ((some i).map f) = f i + 1 := rfl
theorem w112883 {S : Type} (f : S → ℕ) : Encodable.encode ((none : Option S).map f) = 0 := rfl
theorem w550556 {k c n : ℕ} (e : k = c.pair (2 * n)) : k.unpair.2 % 2 = 0 ∧ k.unpair.1.pair (k.unpair.2 / 2) = c.pair n := by simp [e]
theorem w606975 {k c n : ℕ} (e : k = c.pair (2 * n + 1)) : ¬ k.unpair.2 % 2 = 0 ∧ k.unpair.1.pair (k.unpair.2 / 2) = c.pair n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [e, this]
theorem w248146 {k c n : ℕ} (e : k = c.pair (n + 1)) : ¬ k.unpair.2 = 0 ∧ k.unpair.1.pair (k.unpair.2 - 1) = c.pair n := by simp [e]
theorem w182163 {k c : ℕ} (e : k = c.pair 0) : k.unpair.2 = 0 := by simp [e]
theorem v373408 {p a b c : Prop} (h : p) (e : c ↔ a) : c ↔ (p → a) ∧ (¬ p → b) := by tauto
theorem v668974 {p a b c : Prop} (h : ¬ p) (e : c ↔ b) : c ↔ (p → a) ∧ (¬ p → b) := by tauto
theorem w229764 {p : Prop} [Decidable p] (u a b : ℂ) : (u = if p then a else b) ↔ (p → u = a) ∧ (¬ p → u = b) := by
  by_cases h : p <;> simp [h]
theorem w801377 (u : ℂ) : u = 1 ↔ u = u * u ∧ ¬ u = u + u := by
  refine ⟨fun h => by simp [h], fun h => mul_left_cancel₀ (a := u) (fun e => h.2 (by simp [e])) (by rw [mul_one]; exact h.1.symm)⟩
theorem w236938 (z : ℤ) [Decidable (z = (z.natAbs : ℤ))] : (z : ℂ) = if z = (z.natAbs : ℤ) then (z.natAbs : ℂ) else 0 - (z.natAbs : ℂ) := by
  split_ifs with h
  · rw [← Int.cast_natCast, ← h]
  · rw [← Int.cast_natCast, zero_sub, ← Int.cast_neg, ← (Int.natAbs_eq z).resolve_left h]
theorem w256482 {ι : Type} {f : ι → ℕ} (hf : f.Injective) (x : ι → ℂ) (c u : ℂ) (m : ℕ) :
    u = extend f x (fun _ => c) m ↔ (∀ i, f i = m → u = x i) ∧ ((∀ i, ¬ f i = m) → u = c) := by
  by_cases h : ∃ i, f i = m
  · obtain ⟨i, rfl⟩ := h
    rw [hf.extend_apply]
    exact ⟨fun e => ⟨fun j a => hf a ▸ e, fun a => (a i rfl).elim⟩, fun e => e.1 i rfl⟩
  · rw [extend_apply' _ _ _ h]
    exact ⟨fun e => ⟨fun j a => (h ⟨j, a⟩).elim, fun _ => e⟩, fun e => e.2 fun j a => h ⟨j, a⟩⟩
@[to_additive sum_ext]
theorem prod_ext {ι M : Type} [Fintype ι] [CommMonoid M] {f : ι → ℕ} (hf : f.Injective) (x : ι → M) {b : ℕ} (hb : ∀ i, f i < b) :
    ∏ i, x i = ∏ l ∈ Finset.range b, extend f x (fun _ => 1) l :=
  Finset.prod_of_injOn f hf.injOn (fun i _ => by simpa using hb i)
    (fun l _ h => extend_apply' _ _ _ fun ⟨i, e⟩ => h ⟨i, by simp, e⟩) fun i _ => (hf.extend_apply _ _ _).symm
theorem w517177 {ι : Type} (n : ℕ) (s : ℕ → ι → ℂ) (ψ : ℕ → (ι → ℂ) → ι → ℂ) (hs : ∀ m, s (m + 1) = ψ m (s m)) (u : ℂ) (i : ι) :
    u = s n i ↔ ∀ y : Fin (n + 1) × ι → ℂ, ((∀ l, y (0, l) = s 0 l) ∧
      ∀ w : Fin n × ι, y (w.1.succ, w.2) = ψ w.1 (fun l => y (w.1.castSucc, l)) w.2) → u = y (Fin.last n, i) := by
  refine ⟨fun e y h => ?_, fun h => h (fun w => s w.1 w.2) ⟨fun _ => rfl, fun w => congrFun (hs w.1) w.2⟩⟩
  have : ∀ (m : Fin (n + 1)) l, y (m, l) = s m l := fun m => by
    induction m using Fin.induction with
    | zero => exact h.1
    | succ m ih => intro l; rw [h.2 (m, l), funext ih]; exact (congrFun (hs m) l).symm
  rw [this, e]; rfl
end w419881.w933832
