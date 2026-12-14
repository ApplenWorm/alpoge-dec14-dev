import P.M59887
import P.M66036

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open MvPolynomial Set
open w810138 (w478944)
open w810138.F (v827334 w357546 w255389 v343061 v246913 w348426 w810372)

theorem v892529 : w713486 := by
  intro w456038 w475049 w595371 A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 w942810 M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := w228768 M M' o h
  have w961203 : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, w617143⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, w020316⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (w961203 _ _ w617143)))
  obtain ⟨p, e, -⟩ := ((w475049 _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, w617143, w020316⟩
  have w209388 : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ w617143, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne w020316)⟩
  rw [(w595371 _ _ Y η 𝒮 N).2 W _ w ⟨_, w617143, w020316⟩, (w595371 _ _ X θ 𝒯 M).2 Z a z w209388]
  have w022064 : ∀ x y, v343061 η (a, b) (j x y) = fun p => v343061 θ a x p.1 * v343061 θ' b y p.2 := fun x y => funext fun p => by
    simp only [v343061, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ w255389 η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => v343061 θ a x p.1 * v343061 θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => w022064 x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact w022064 x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize w255389 η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → v343061 θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → v343061 θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, w109557, c1, c2, w915672, w905775⟩ := w972899 w456038 p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := w475112 D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => v343061 θ a x p.1 * v343061 θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← w022064, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (w961203 _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => w109557 ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((w456038 _ _ (((w475049 _ _ X θ 𝒯 M).2 a).1 Z z w209388).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', w087246, w105579, w358612⟩ := w915672 _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at w105579 w358612
    obtain ⟨f1, f2, w207706⟩ := w842271 w475049 w595371 M' p' (w961203 x y u.1).2 t.2 (fun Q v => by
      rw [← (w509233 Q a (r1 x t.1)).1]
      refine w358612 _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(w509233 Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(w961203 x' y' v').2, t'.2⟩, rfl⟩) w105579
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(w961203 x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, w087246.trans w207706.ge⟩
    rw [funext (h x τ).2]
    exact (w573453 g' (θ x) t.1).2 _ (v.2 _ (w358612 G g) _ (w573453 g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine w905775 m0 S (fun y p => v343061 θ a x p.1 * v343061 θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (w416847 (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end w581521.v405338.w664428
