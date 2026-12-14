import P.M18095
import P.M38006
import P.M76958

set_option autoImplicit false
noncomputable section
namespace w399838.U
open w581521 w581521.v568754 w581521.w234091 w581521.w234091.w544874 w581521.w854751 Matrix

theorem w717296 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    w426023 ((Equiv.sumComm _ _).trans e) y x = w426023 e x y :=
  w781746 e (fun a => (w932835 y x (.inr a)).trans (w932835 x y (.inl a)).symm) fun a => (w932835 y x (.inl a)).trans (w932835 x y (.inr a)).symm
theorem w886911 {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) : w028215 ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := w133794 ((Equiv.sumComm _ _).trans e) z
    rw [w005883, w083674, w150287, w717296, w717296, w717296, w936440 h], fun y x => by rw [w005883, w717296, w719340 h, and_comm],
    (w906657 h).trans (w717296 e _ _).symm⟩
theorem low (v : w579524) : w687506 := fun D E j e C h V p k w m l => by
  have a' := w043570 v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := w542701.w857491 D j
    have s := w886911 (h₀.w938532.2 h)
    have b := w441847 v (w365333 v.lv ((v.w899098 E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → w295602 D.n ℝ, w283160 e q = w426023 ((Equiv.sumComm _ _).trans ((w542701.v015092 e₀).trans e)) (w283160 e₀ (Fin.tail q)) (q 0) :=
      fun q => (w542701.w650165 e₀ e q).trans (w717296 _ _ _).symm
    have z := (h.2.1 p).2 fun i => v805736.w446365.w253824 w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.w958473 z
    obtain ⟨G, g1, g2, w731638⟩ := v233583 s v (w533209 s v) a' b (w877735 f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have w456038 : E.sd _ = _ := (b.w384715 _ _ (L.w115923 f)).2.symm.trans ((congrArg _ g2).trans ((b.w384715 _ _ (L.w115923 g1)).2.trans (w900787 s g1)))
    have w475049 : E₀.sd _ ≤ _ := w914503 (w731507 (w546915 s g1))
    have w303567 := l _ _ (w697107 s g1).1 w731638
    obtain ⟨x1, w838305⟩ := (w719340 s _ _).1 z
    have w824431 := w731507 (U := ((E₀.v804134 (w283160 e₀ (Fin.tail p))).prod ⊤).map (w900012 ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.w958473 x1).2.1 _ u.1 _ u'.1, trivial⟩, (w936440 s _ _ _ _).symm⟩,
      L.w990276.2 fun φ => ⟨(_, _), ⟨L.w990276.1 (L.w958473 x1).2.2 φ, trivial⟩, (w308360 φ).symm⟩⟩
    have w353047 := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (w533209 s v γ).1 i
      obtain ⟨y, y', rfl⟩ := w133794 ((Equiv.sumComm _ _).trans ((w542701.v015092 e₀).trans e)) y
      rw [w055416] at r
      exact ⟨α, i', y, ⟨((w719340 s _ _).1 o.1).1, L.w156905.2 (fun a u => (w079738.1 u).elim fun _ u => (w824431 u).elim fun _ u =>
        ((w584070 _ _ _ _).1 u.2).1 ▸ u.1.1) (w170043.2 ⟨_, (congrArg (· ∈ w398963 _) (w155990 _ _ _ _)).mp o.2⟩)⟩, ((w584070 _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (w353047.trans w475049) w303567).trans w456038.ge)

end w399838.U
