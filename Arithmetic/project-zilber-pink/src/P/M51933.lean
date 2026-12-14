module

public import P.M41265

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v879065
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def w678714 (e : v879065 A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, w344779 (x = n ω p) * c ω p

theorem w678714.self (e : v879065 A) : e.w678714 (fun _ y => y) e.T := fun ω x => (w902014 x (e.T ω)).symm

def v769418 (e : v879065 A) (f : v879065 B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem w107814 (e : v879065 A) (f : v879065 B) (x y) : (e.mul f).v764731 (v769418 e f x y) = e.v764731 x + f.v764731 y := w974871 ..

theorem w678714.mul {e : v879065 A} {f : v879065 B} {n c n' c'} (h : e.w678714 (P := P) n c) (h' : f.w678714 (P := P') n' c') :
    (e.mul f).w678714 (P := fun ω => P ω.1 × P' ω.2) (fun ω p => v769418 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (w171781 _ _).symm.trans (congrArg w344779 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem w678714.w683382 [Fintype ι] {a : ι → v879065 A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).w678714 (P := P i) (n i) (c i)) :
    (w683382 a).w678714 (P := fun ω => P ω.1 ω.2) (fun ω p => v602423 a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [w147781, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (w344779 (x = v602423 a ω.1 _)), w013819]

theorem w678714.v807956 {e e' : v879065 A} {m n c} (h : e.w678714 (P := P) m c) (h' : e'.w678714 n c)
    (w557112 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.v764731 (m ω p) ≤ e'.v764731 (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (w557112 l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.v309051 n c h' (w801482 e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (w154526.1 hx)
    exact hw ω p

end w357961.v174784.v879065
