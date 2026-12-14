module

public import P.M41265

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v879065
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def w678714 (e : v879065 A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, w344779 (x = n ω p) * c ω p

theorem w678714.self (e : v879065 A) : e.w678714 (fun _ y => y) e.T :=
  fun ω x => (w902014 x (e.T ω)).symm

def v769418 (e : v879065 A) (f : v879065 B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem w107814 (e : v879065 A) (f : v879065 B) (x y) :
    (e.mul f).v764731 (v769418 e f x y) = e.v764731 x + f.v764731 y :=
  w974871 e f _

theorem w678714.mul {e : v879065 A} {f : v879065 B} {n c n' c'} (h : e.w678714 (P := P) n c)
    (h' : f.w678714 (P := P') n' c') :
    (e.mul f).w678714 (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => v769418 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← w171781]
  exact congrArg (· * _) (congrArg w344779 (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem w678714.w683382 [Fintype ι] {a : ι → v879065 A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).w678714 (P := P i) (n i) (c i)) :
    (w683382 a).w678714 (P := fun ω => P ω.1 ω.2) (fun ω p => v602423 a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (w147781 a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (w013819 _ _)

theorem w678714.v807956 {e e' : v879065 A} {m n c} (h : e.w678714 (P := P) m c) (h' : e'.w678714 n c)
    (w557112 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.v764731 (m ω p) ≤ e'.v764731 (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (w557112 l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, w509897 e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.v309051 n c h' (w801482 e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (w154526.1 hK) ▸ hw ω p

end w357961.v174784.v879065
