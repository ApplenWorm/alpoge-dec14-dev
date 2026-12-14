import P.M93851
import P.M77125
import P.M24257

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w472507
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open v805736.w446365 (w844588)
open w581521.w964983 (v930430)
open w581521.L (w656176 w533388)

theorem w374313 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : w810138.F.w937705 X 𝓕) (h : w810138.F.v556251 X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem w060584 (v : w579524) {E : w063846} {Δ} (a : v724242 E.L E.y₀ Δ) {R} (c : w810138.F.v556251 E.X E.w414667 R) (i : w059429 (E.w499190 3) R = R)
    {S : Set (w473129 E.n)} (s : S ⊆ Δ) : w810138.F.v556251 E.X (w296653 E Δ) (w059429 Δ {z ∈ R | ∀ g ∈ S, v089970 g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, w207706, nm⟩ := (v.w899098 E).2 Δ a
  obtain ⟨T, t1, t2⟩ := v302180 (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := w844588.1 c
  refine ((w441847 v a).cl _).2 ⟨w844588.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ w893910 v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    w341202.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, v568754.w963817]⟩⟩
  choose! f g1 g2 w731638 using fun t (w : t ∈ T) => show ∃ f ∈ w457948 E, f (v089970 t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, v089970 g z ∈ R) → f z = 0 by
    have m := w893910 v.lv (le (t1 t w)) u
    by_cases o : v089970 t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, v089970 g (v089970 t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (v568754.w303234 t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (w893910 v.lv (le (s p)) m) q
      exact ⟨_, w112835 v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (v089970 t z), w755863 (R := w457948 E) fun t w => w112835 v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← v568754.w963817, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine w731638 t p _ (w341202.1 i _ (w207706.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← v568754.w963817, ← inv_mul_cancel_right (g' * l⁻¹) g', v568754.w963817]
  exact w341202.1 i _ (w207706.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem w498266 : w834971 := fun v w845117 D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := v954721 (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | v593690 θ N (Fin.cons p y : Fin (r + 1) → _)} →
      w350593 D.L D.y₀ Γ C (w059429 Γ (Z ∩ ⋂ q ∈ s, v089970 (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := w857491 v D r
  obtain ⟨E, e, h⟩ := v592540 P D
  have a3 := fun D => w365333 v.lv ((v.w899098 D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := w255969 h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, w810138.F.v556251 E.X E.w414667 R ∧ w059429 (E.w499190 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      w426023 e x p ∈ R ↔ p ∈ D.X ∧ v593690 θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((w441847 v (a3 E)).cl _).1 (w069277 (δ := N) v B (w441847 v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (v675756 v h).2 fun l => (p1 l).comp (v675756 v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((w719340 h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (v593690 θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [w878830 (e := e) x p, congrArg (π _) (w243096 (e := e) x p)]
  obtain ⟨T, t1, t2, w823203⟩ := w374313 (w441847 v a).n (w060584 v a c i (S := (fun q => v908891 e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k w456038 using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, w747348, w583709, w462446⟩ := w845117 D
  have w586492 : w964983.v376252 P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have w630743 : P.w825404 (w656176 ℂ 1) x = 1 := by
    have := (w692588 v.fr (v905798 v.lv (one_mem (P.w499190 1))) w).2 (w964983.w595371 P x)
    rw [v568754.v834731, show w964983.w595371 P x * v930430 P 1 = _ from (congrArg _ w533388).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 w586492)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (w462446 Γ (w441847 v ar).g1 (k f)).2 (fun p => f (w426023 e x p))
    (w340454 h v.ch ((v.w603763 E Δ (w441847 v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (w456038 f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((w719340 h x p).2 ⟨w, q⟩)
      rwa [w055416, v568754.v834731, v930430, w957479, w649772 h v.ch w q, w630743, one_mul] at this) ((w456038 f u).2.2.elim fun C o => ⟨C / w964983.v376252 P x ^ k f, fun p q => by
      have := o _ ((w719340 h x p).2 ⟨w, q⟩)
      rw [w964983.v376252, w964983.w595371, w378067 h v.ch w q, show -star (w426023 e _ _) = _ from w626122 _ _ fun t : ℂ => -star t, w205718 h, w649772 h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' w586492) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ w426023 e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 w823203 (w426023 e x p)).trans
    ((and_congr_left' ((w719340 h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (w747348 p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, w426023 e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [w055416, v568754.v834731, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [w055416, v568754.v834731, v568754.w303234, ← m]
    obtain ⟨α, w802905, β, w538570, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := w133794 e z'
    rw [w055416, w584070] at r
    have n : ∀ t, w426023 e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [w055416, v568754.v834731, ← r.1] using w341202.1 i _ ((w533209 h v _).2 ⟨α, w802905, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, w538570, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [w055416, v568754.v834731] using q.2 _ ⟨j, l, rfl⟩),
      v568754.w303234 (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := w583709 p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end w581521.v405338.w472507
