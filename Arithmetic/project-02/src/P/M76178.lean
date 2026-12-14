module

public import P.M39054

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066
open Flat (w844658)

def w438876 (L : Type) [DecidableEq L] : Finset (w651222 L) := {.o, .z}

theorem w100075 {L : Type} [DecidableEq L] : w651222.o ∈ w438876 L := by simp [w438876]

theorem w501933.w897484 (H : w501933) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ w844658 fun v : w438876 H.L => H.v485645 h s v :=
  (w325771 hh).ge.trans (w995084 (fun v : w438876 H.L => H.v485645 h s v) ⟨.o, w100075⟩ ⟨.z, by simp [w438876]⟩)

theorem w501933.w558196 (H : w501933) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    w844658 (H.v485645 h s) ≤ s + Real.pi * R := by
  refine w454010 _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace w943200
variable {H : w501933} {K : Type} [Fintype K] {A B C : w943200 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : w943200 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.w895386 h s).ex F G

theorem v949032.w222813 (hr : A.v949032 B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.w373349 h s).w222813 F hG

open Classical in
@[reducible] def v036057 (A : w943200 H K) (p : A.O → A.Z → Prop) : w943200 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem w311164 (A : w943200 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.v036057 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.w895386 h s).X v → ℕ := w651222.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.w895386 h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [w651222.sum_eq]
    simp [g]
  have := (w902593 (A.w895386 h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).w222813 F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.w895386 h s).w488279 T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def w501155 (A B : w943200 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).w895386 h s).X v → Bool :=
  w651222.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem w433274 (A B : w943200 H K) (h s : ℝ) : ((A ⊞ B).w895386 h s).w602114 (w438876 H.L) (w501155 A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := w651222.w739677 x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v w573381
  simp only [w438876, mem_insert, mem_singleton] at hu w573381
  rcases hu with rfl | rfl <;> rcases w573381 with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem w537854 (A B : w943200 H K) : A.v949032 ((A ⊞ B).v036057 fun a _ => a.isLeft = true) :=
  .w237201 .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem w402377 (A B : w943200 H K) : B.v949032 ((A ⊞ B).v036057 fun a _ => a.isLeft = false) :=
  .w237201 .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem w395582 (A B : w943200 H K) : ((A ⊞ B).v036057 fun a _ => a.isLeft = true).v949032 A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem w254319 (A B : w943200 H K) : ((A ⊞ B).v036057 fun a _ => a.isLeft = false).v949032 B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem w591072 (A B : w943200 H K) (hG : 0 < G) (hV : w844658 (H.v485645 h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).w895386 h s).X v) → ℚ := fun c =>
    (((A ⊞ B).v036057 fun a _ => a.isLeft = c).w895386 h s).T
  have hT : ∑ c, T c = ((A ⊞ B).w895386 h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := w930260.w375358 F ((A ⊞ B).w895386 h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((w395582 A B).w222813 F hG) ((w254319 A B).w222813 F hG))

theorem w210275 (A B : w943200 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := w930260.w827031 F ((A ⊞ B).w895386 h s) (w438876 H.L) (w501155 A B h s) (w433274 A B h s) w100075 hG
    (hh.trans (H.w897484 (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((w537854 A B).w222813 F hG) ((w402377 A B).w222813 F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : w943200 H K) : Prop := ∀ Z : w943200 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem v949032.le (hr : A.v949032 B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.v815015 Z).w222813 F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.w576345 (h₁ : Le F h s G c A B) (h₂ : B.v949032 C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem v949032.v256655 (h₁ : A.v949032 B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.v815015 (h₁ : Le F h s G c A B) (C : w943200 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((w568314 A C Z).w222813 F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((w892268 B C Z).w222813 F hG) hc))

theorem Le.v083188 (h₁ : Le F h s G c A B) (C : w943200 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (w835248 C A).v256655 ((h₁.v815015 C hc hG).w576345 (w835248 B C) hc hG) hG

end w943200
end w357961.v174784.w142066
