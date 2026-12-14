import P.M27461
import P.M88452

set_option autoImplicit false
noncomputable section
namespace w837530.B
open w581521 hiding w059429
open w175273 w175273.w892357 w837530.w589179 Function
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : w481439) (y : w037870) (fx : w299695.w409063)
include a y fx

theorem w157160 : w803394 := fun t l1 w601501 w731930 g r j B B' e w855738 M M' κ κ' _ _ θ θ' w269440 L L' => by
  obtain ⟨w747348, w583709, ⟨k, w462446⟩, w810668, w623347⟩ := w601501 g r j B B' e w855738
  obtain ⟨T1, w074002⟩ := w731930 g r j B B' e w855738 M M' κ κ' θ θ' w269440 L L'
  obtain ⟨𝒯, w097175⟩ := L.mod
  obtain ⟨w942810, w524794⟩ := L'.mod
  obtain ⟨w873730, w353001⟩ := w898034 w097175 j
  have w486683 := (a.G.f.w602140 _ _ _ _ _ w524794).1
  have w887069 := (a.G.f.w602140 _ _ _ _ _ w353001).1
  have N := a.G.f.w398042 _ _ _ (a.G.f.w602140 _ _ _ _ _ w097175).1
  have N' := a.G.f.w398042 _ _ _ w486683
  have w441143 := a.G.f.w398042 _ _ _ w887069
  have d0 : ∀ {W p}, w283160 e p ∈ B'.X _ → w283160 e p ∈ W → p ∈ w807418 (r := r) e M W := fun m h => ⟨_, fun i => ⟨(w583709 _).1 m i, w884074 rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → w807418 (r := r) e M W ⊆ w807418 e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have w034423 : w283160 e '' w043532 j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (w583709 p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ w283160 e '' w043532 j (B.X r) → w807418 e M (w059429 M' W) = w807418 e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := w568053 a (s.trans w034423) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := w671524 a l1 L' (w034423 ⟨_, m, rfl⟩)
    obtain ⟨w915672, w905775⟩ := w074002 _ (w253176 (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : w807418 e M (w059429 M' {w283160 e p₀}) ⊆ Set.univ.pi fun i => w059429 M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((w441143.2.2.2.2 _ (w537607 w097175 fun i => (w671524 a l1 L (m i trivial)).1)).2 _ w915672
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, w884074 rfl⟩, h⟩).trans_eq (w905775.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => w884074)
  have w821038 : ∀ {l p}, w668408 l (w283160 e p) → v460018 l (w283160 e p) ⊆ Set.range (w283160 e) → v460018 l (w283160 e p) ⊆ w283160 e '' w043532 j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (w583709 q).1 ((w262043 l1 o).2.2.1 u) i, rfl⟩
  have w743629 : ∀ {l p}, w668408 l (w283160 e p) → v460018 l (w283160 e p) ⊆ Set.range (w283160 e) →
      w810138.F.w989219 (w043532 j (B.X r)) (w357546 (w857491 (w228768 (w228282.co M) θ))) (w807418 e M (v460018 l (w283160 e p))) ∧
      w810138.F.dim (w043532 j (B.X r)) (w357546 (w857491 (w228768 (w228282.co M) θ))) (w807418 e M (v460018 l (w283160 e p))) = w457948 l (w283160 e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (w262043 l1 o).1
    rw [← c2, ← d2 (w821038 o s)]
    exact w074002 _ (w253176 (w821038 o s)) c1
  have wr : ∀ {p}, w283160 e p ∈ B'.X _ → v460018 (w240665 ⊥ (w283160 e p)) (w283160 e p) ⊆ Set.range (w283160 (r := r) e) := fun m z u =>
    have o := (w462446 _).2 ⟨m, _, rfl⟩
    ((w462446 z).1 ((w262043 l1 o).2.2.2.le (w292500 a l1 o u))).2
  have w222901 : ∀ {p}, w283160 e p ∈ B'.X _ → IsLeast {Z | w803383 (r := r) e M Z ∧ p ∈ Z} (w188694 e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, w216981 l1 m, wr m, rfl⟩, d0 m (w262043 l1 (w216981 l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ w731638 w969539 using fun i => (u i).2
    obtain rfl : _ = p₁ := funext w731638
    obtain rfl := funext w969539
    obtain ⟨γ', c1, c2⟩ := w409305 a j γ fun i => w228282.w822929 a.l (g1 i)
    obtain ⟨δ', w915672, w905775⟩ := w974012 y.lv _ j _ e w855738 δ fun i => w912113 y.lv _ L.w499190.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → v481252 γ' δ' (w283160 e x) = w283160 e fun i => v481252 (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (w905775 fun i => (x i).2)
    obtain ⟨-, -, w686601, eA⟩ := w262043 l1 o
    have w383179 := (w031880 t l1 w419095 c1 w915672 (w686601 v)).2.1
    rw [c _ fun i => (u i).1] at w383179
    obtain ⟨w, w247127, w187560⟩ := w383179.ge v'
    have w850106 := eA.ge ((w262043 l1 (eA.le v)).2.2.2.le (w292500 a l1 (eA.le v) w247127))
    obtain ⟨x, hx, rfl⟩ := w821038 o s w850106
    obtain rfl := w747348 ((c x fun i => hx i trivial).symm.trans w187560)
    exact ⟨x, fun i => ⟨hx i trivial, w935268 a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, w850106⟩
  have d3 : ∀ {Z}, w810138.F.v556251 (w043532 j (B.X r)) (w357546 (w857491 (w228768 (w228282.co M) θ))) Z → w807418 e M (w059429 M' (w283160 e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (w228282.v542856.w042137 c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := w747348 w
    have m := fun i => w333558 a l1 L (u i).1 (u i).2
    exact w324742 c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (w246441 a (u i).1 (u i).2)
  have w309973 : ∀ {W}, W ⊆ w059429 M' (w283160 e '' w043532 j (B.X r)) → w810138.F.w989219 (B'.X _) (w357546 (w228768 (w228282.co M') θ')) W →
      w810138.F.w316019 (w043532 j (B.X r)) (w357546 (w857491 (w228768 (w228282.co M) θ))) (w803383 e M) (w807418 e M W) =
        w810138.F.w316019 (B'.X _) (w357546 (w228768 (w228282.co M') θ')) (w060384 M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := w700070 a l1 L' (P := w283160 e '' w043532 j (B.X r) ∩ W) c (Set.inter_subset_left.trans w034423) fun w h => by
      obtain ⟨z, u, v, v'⟩ := w568053 a w034423 (s h)
      exact w253176 (Set.singleton_subset_iff.2 (Set.mem_inter u (v609327 a l1 L' c.1 h v))) v'
    have m := w034423 ⟨p, m, rfl⟩
    have o := w216981 l1 m
    have q := w287841 a y t l1 L' m
    rw [w523262 a.G.f.w398042 w486683 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, w523262 a.G.f.w398042 w887069 (Z := w188694 e M p)
      ⟨⟨(w222901 m).1.1, (d1 v).trans (d2 (w821038 o (wr m))).le⟩, fun Z h => (w222901 m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((w743629 o (wr m)).2.trans (L'.alg _ _ (w262043 l1 o).1).2.symm) (w074002 W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => w222901 (w034423 ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨w247127, w187560, w850106⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (w743629 o s).1
  · have := w978569 (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => w807418 e M {z | w668408 l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (w262043 l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, w686601, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, w617143, w020316⟩ := w700070 a l1 L c1 w686601 subset_rfl
    choose q w087246 w105579 w358612 using fun i => w568053 a w686601 (h i).2.1
    have m := (w583709 q).2 fun i => w686601 (w087246 i)
    have w398810 := fun z h => (L.alg _ z (w262043 l1 (w216981 l1 h)).1).2
    refine ⟨q, fun i => ⟨w686601 (w087246 i), (L.sep _ (w228282.v542856.w042137 c1.1 (h i).2.1) _ (w686601 (w087246 i))).2 (w105579 i)⟩,
      (Nat.cast_le.2 ((w743629 (w216981 l1 m) (wr m)).2.le.trans (w623347 l x q n w087246))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (w087246 i)
    have w694113 := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge w617143)).2.2.2 ⊥ (v463399 _)
    have w033666 := (N.2.2.2.1 _ _ (lt.2 ⟨(w287841 a y t l1 L (w686601 w617143)).1.1, w020316⟩)).trans (w398810 z (w686601 w617143)).le
    have w574061 := (w398810 _ (w686601 (w087246 i))).ge.trans (N.2.2.2.1 _ _ ((w287841 a y t l1 L (w686601 (w087246 i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact v609327 a l1 L (e ▸ (L.alg _ _ (w262043 l1 o).1).1.1) u (w105579 i)⟩))
    omega
  · intro V Y p c lt h s
    have w454046 : ∀ Y, w930344 M ⊥ Y → w810138.F.w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have w362432 := w228282.v542856.w042137 (w454046 Y lt.1.1).1
    obtain ⟨n, -, w686601, -⟩ := w262043 l1 (w216981 l1 ((w583709 p).2 fun i => w362432 (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ w188694 e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | w283160 e (update x i z) ∈ v460018 (w240665 ⊥ (w283160 e p)) (w283160 e p)}
        have w665339 : ∀ x, (F x).Nonempty → w930344 M ⊥ (w059429 M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, w456038, w475049⟩ := w810668 _ _ i n'
          refine ⟨k, _, w456038, v463399 _, congrArg _ ?_⟩
          simp only [w475049, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, w838305⟩, rfl⟩, c'⟩ := v286093.w660881 a.G.f.w508321 w097175 c (((Set.countable_univ_pi fun k => w040917 (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => w059429 M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (w454046 _ (w665339 x h.2)).1) fun z m => by
            obtain ⟨x, x1, w838305⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have w862646 : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using w838305
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ w059429 M {q k}).2 ⟨w884074 rfl, fun k h => ?_⟩ k,
              _, w862646⟩, rfl⟩, w253176 (Set.singleton_subset_iff.2 w862646) (update_self i z q ▸ (x1 i).2)⟩
            exact w246441 a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨w665339 x w838305, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(w583709 _).1 (w686601 m) k, (forall_update_iff x fun k z => q k ∈ w059429 M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => w246441 a (w362432 (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (w422771 w097175 fx _ (fun _ => Y) (fun _ => w454046 Y lt.1.1) (by simp)).trans (w441143.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W w247127.1)
    have w531197 := w253176 (M := M') (Set.image_mono (f := w283160 e) (w228282.v542856.w042137 c))
    have w065667 := w253176 (M := M') (Set.image_mono (f := w283160 e) w187560)
    obtain ⟨_, ⟨W', ⟨⟨u1, w780697⟩, -⟩, rfl⟩, w991243⟩ := (w441143.2.2.1 _ (f1.image (w807418 e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (w074002 W' (u.1.2.trans (w065667.trans w531197)) u.1.1).1.1)).2 W w247127 fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (w884074 ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (w228282.v542856.w042137 u.1.1.1 v) v⟩
    obtain rfl := w991243.antisymm ((d1 w780697).trans (d3 w247127.1))
    refine ⟨W', ⟨u1, w780697.trans w065667, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨w490815, w269817⟩ := w074002 W'' (v3.trans w531197) v1
    rw [← w309973 (v3.trans w531197) v1, ← w309973 (w780697.trans (w065667.trans w531197)) u1]
    refine w850106 _ w490815 ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (w269817.ge.trans ((w441143.2.2.2.1 _ _ h).trans (w074002 W' (w780697.trans (w065667.trans w531197)) u1).2.le)))
end w837530.B
